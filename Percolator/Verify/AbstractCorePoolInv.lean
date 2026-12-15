/-
  Percolator.Verify.AbstractCorePoolInv
  Pure Layer-2 vault backing & pool conservation invariant (`AbstractVaultBackingInv`)
  and generic map-sum preservation helpers (ZERO `SvmState`, ZERO `ByteArray`, ZERO pointers).
-/
import Percolator.Verify.AbstractWorld
import Percolator.Verify.AbstractCoreKernelBridge

namespace Percolator.Verify.AbstractCorePoolInv

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCoreKernelBridge

/-! ## 1. Pure Layer-2 Vault Backing & Pool Conservation Invariant -/

/-- Sum of `g` across a list of tracked keys in a functional map `Pubkey → Option α`. -/
def sumMap {α : Type} (f : Pubkey → Option α) (g : α → Nat) (ks : List Pubkey) : Nat :=
  (ks.map fun k => (f k).elim 0 g).sum

/-- Total tracked portfolio credit (`capital + totalLockedMm`). -/
def portfolioCapitalSum (w : AbstractWorld) (ks : List Pubkey) : Nat :=
  sumMap w.portfolios (fun p => p.hdr.capital.toNat + p.hdr.totalLockedMm.toNat) ks

/-- Total tracked market insurance balance. -/
def marketInsuranceSum (w : AbstractWorld) (ks : List Pubkey) : Nat :=
  sumMap w.markets (fun m => m.insurance.toNat) ks

/-- Total tracked market buffer balance. -/
def marketBufferSum (w : AbstractWorld) (ks : List Pubkey) : Nat :=
  sumMap w.markets (fun m => m.buffer.toNat) ks

/-- Pure Layer-2 vault backing & pool conservation invariant across a DEX, its tracked
    portfolios, and its tracked markets. -/
structure AbstractVaultBackingInv (dexKey : Pubkey) (pflKeys mktKeys : List Pubkey)
    (w : AbstractWorld) : Prop where
  singleDex : ∀ k d, w.dex k = some d → k = dexKey
  nodupPfls : pflKeys.Nodup
  nodupMkts : mktKeys.Nodup
  trackedPfls : ∀ k p, w.portfolios k = some p → p.hdr.dex = dexKey → k ∈ pflKeys
  trackedMkts : ∀ k m, w.markets k = some m → m.dex = dexKey → k ∈ mktKeys
  dexBacked : ∃ d vBal,
    w.dex dexKey = some d ∧ DexBucketsConserved d ∧
    w.splBalances d.vaultPda = some vBal ∧ d.vaultBalance.toNat ≤ vBal ∧
    portfolioCapitalSum w pflKeys = d.totalCapital.toNat ∧
    marketInsuranceSum w mktKeys = d.totalInsurance.toNat ∧
    marketBufferSum w mktKeys = d.totalBuffer.toNat

/-! ## 2. Pure Map-Sum & Preservation Helpers -/

theorem sumMap_upd {α : Type} {f : Pubkey → Option α} {g : α → Nat}
    {ks : List Pubkey} {k : Pubkey} {v v' : α}
    (hNd : ks.Nodup) (hMem : k ∈ ks) (hOld : f k = some v) :
    sumMap (mapUpdate f k v') g ks + g v = sumMap f g ks + g v' := by
  unfold sumMap
  induction ks with
  | nil => cases hMem
  | cons hd tl ih =>
    obtain ⟨hNotMem, hNdTl⟩ := List.nodup_cons.mp hNd
    simp only [List.map_cons, List.sum_cons]
    by_cases hEq : hd = k
    · subst hEq
      have hRest : (tl.map fun x => (mapUpdate f hd v' x).elim 0 g) = (tl.map fun x => (f x).elim 0 g) :=
        List.map_congr_left fun x hx => by
          have hne : x ≠ hd := fun eq => hNotMem (eq ▸ hx)
          rw [mapUpdate_ne _ _ hne]
      rw [mapUpdate_self, hOld, hRest]
      dsimp only [Option.elim]
      omega
    · rw [mapUpdate_ne _ _ hEq]
      have := ih hNdTl ((List.mem_cons.mp hMem).resolve_left (Ne.symm hEq))
      omega

theorem val_le_sumMap {α : Type} {f : Pubkey → Option α} {g : α → Nat}
    {ks : List Pubkey} {k : Pubkey} {v : α} (hMem : k ∈ ks) (hLk : f k = some v) :
    g v ≤ sumMap f g ks := by
  unfold sumMap
  induction ks with
  | nil => cases hMem
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hMem with rfl | hTl
    · rw [hLk]
      exact Nat.le_add_right _ _
    · have := ih hTl
      omega

theorem singleDex_upd {dexKey : Pubkey} {w : AbstractWorld} {d' : Dex}
    (hS : ∀ k d, w.dex k = some d → k = dexKey) :
    ∀ k d, mapUpdate w.dex dexKey d' k = some d → k = dexKey := fun k d hk => by
  by_cases hEq : k = dexKey
  · exact hEq
  · rw [mapUpdate_ne _ _ hEq] at hk
    exact hS k d hk

theorem tracked_upd {α : Type} {dexKey : Pubkey} {ks : List Pubkey}
    {f : Pubkey → Option α} {dexOfA : α → Pubkey} {k0 : Pubkey} {v v' : α}
    (hTr : ∀ k x, f k = some x → dexOfA x = dexKey → k ∈ ks)
    (hOld : f k0 = some v) (hDexEq : dexOfA v' = dexOfA v) :
    ∀ k x, mapUpdate f k0 v' k = some x → dexOfA x = dexKey → k ∈ ks := fun k x hx hxD => by
  by_cases hk : k = k0
  · subst hk
    rw [mapUpdate_self] at hx
    cases hx
    exact hTr k v hOld (hDexEq ▸ hxD)
  · rw [mapUpdate_ne _ _ hk] at hx
    exact hTr k x hx hxD

theorem u64_add_nat {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

theorem u64_sub_nat {a b : UInt64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h)

theorem inv_of_pfl_step {dexKey kP : Pubkey} {pflKeys mktKeys : List Pubkey}
    {w : AbstractWorld} {d d' : Dex} {p p' : PortfolioState} {vBal' : Nat} {spl' : Pubkey → Option Nat}
    (hI : AbstractVaultBackingInv dexKey pflKeys mktKeys w) (hD : w.dex dexKey = some d)
    (hP : w.portfolios kP = some p) (hPD : p.hdr.dex = dexKey) (hPD' : p'.hdr.dex = p.hdr.dex)
    (hCon' : DexBucketsConserved d') (hSpl' : spl' d'.vaultPda = some vBal')
    (hVLe' : d'.vaultBalance.toNat ≤ vBal')
    (hCapE : p'.hdr.capital.toNat + p'.hdr.totalLockedMm.toNat + d.totalCapital.toNat =
      p.hdr.capital.toNat + p.hdr.totalLockedMm.toNat + d'.totalCapital.toNat)
    (hInsE : d'.totalInsurance = d.totalInsurance) (hBufE : d'.totalBuffer = d.totalBuffer) :
    AbstractVaultBackingInv dexKey pflKeys mktKeys
      { w with dex := mapUpdate w.dex dexKey d', portfolios := mapUpdate w.portfolios kP p', splBalances := spl' } := by
  obtain ⟨d0, _, hD0, _, _, _, hCap0, hIns0, hBuf0⟩ := hI.dexBacked
  obtain rfl := Option.some.inj (hD.symm.trans hD0)
  have hSC := sumMap_upd (g := fun q : PortfolioState => q.hdr.capital.toNat + q.hdr.totalLockedMm.toNat)
    (v' := p') hI.nodupPfls (hI.trackedPfls kP p hP hPD) hP
  exact ⟨singleDex_upd hI.singleDex, hI.nodupPfls, hI.nodupMkts,
    tracked_upd hI.trackedPfls hP hPD', hI.trackedMkts,
    ⟨d', vBal', mapUpdate_self .., hCon', hSpl', hVLe',
      by change sumMap (mapUpdate w.portfolios kP p') _ pflKeys = _
         unfold portfolioCapitalSum at hCap0
         omega, hInsE ▸ hIns0, hBufE ▸ hBuf0⟩⟩

theorem inv_of_mkt_step {dexKey kM : Pubkey} {pflKeys mktKeys : List Pubkey}
    {w : AbstractWorld} {d d' : Dex} {m m' : Market} {vBal' : Nat} {spl' : Pubkey → Option Nat}
    (hI : AbstractVaultBackingInv dexKey pflKeys mktKeys w) (hD : w.dex dexKey = some d)
    (hM : w.markets kM = some m) (hMD : m.dex = dexKey) (hMD' : m'.dex = m.dex)
    (hCon' : DexBucketsConserved d') (hSpl' : spl' d'.vaultPda = some vBal')
    (hVLe' : d'.vaultBalance.toNat ≤ vBal') (hCap' : portfolioCapitalSum w pflKeys = d'.totalCapital.toNat)
    (hInsE : m'.insurance.toNat + d.totalInsurance.toNat = m.insurance.toNat + d'.totalInsurance.toNat)
    (hBufE : m'.buffer.toNat + d.totalBuffer.toNat = m.buffer.toNat + d'.totalBuffer.toNat) :
    AbstractVaultBackingInv dexKey pflKeys mktKeys
      { w with dex := mapUpdate w.dex dexKey d', markets := mapUpdate w.markets kM m', splBalances := spl' } := by
  obtain ⟨d0, _, hD0, _, _, _, _, hIns0, hBuf0⟩ := hI.dexBacked
  obtain rfl := Option.some.inj (hD.symm.trans hD0)
  have hSI := sumMap_upd (g := fun x : Market => x.insurance.toNat) (v' := m')
    hI.nodupMkts (hI.trackedMkts kM m hM hMD) hM
  have hSB := sumMap_upd (g := fun x : Market => x.buffer.toNat) (v' := m')
    hI.nodupMkts (hI.trackedMkts kM m hM hMD) hM
  exact ⟨singleDex_upd hI.singleDex, hI.nodupPfls, hI.nodupMkts, hI.trackedPfls,
    tracked_upd hI.trackedMkts hM hMD',
    ⟨d', vBal', mapUpdate_self .., hCon', hSpl', hVLe', hCap',
      by change sumMap (mapUpdate w.markets kM m') _ mktKeys = _
         unfold marketInsuranceSum at hIns0
         omega,
      by change sumMap (mapUpdate w.markets kM m') _ mktKeys = _
         unfold marketBufferSum at hBuf0
         omega⟩⟩

theorem inv_of_claim_step {dexKey kM kP : Pubkey} {pflKeys mktKeys : List Pubkey}
    {w : AbstractWorld} {d d' : Dex} {m m' : Market} {p p' : PortfolioState}
    {idx : Fin 8} {pay : UInt64}
    (hI : AbstractVaultBackingInv dexKey pflKeys mktKeys w) (hD : w.dex dexKey = some d)
    (hM : w.markets kM = some m) (hP : w.portfolios kP = some p)
    (hMD : m.dex = dexKey) (hPD : p.hdr.dex = dexKey)
    (hLeR : pay.toNat ≤ d.totalResidual.toNat)
    (hCapNW : p.hdr.capital.toNat + pay.toNat < 2 ^ 64)
    (hTotNW : d.totalCapital.toNat + pay.toNat < 2 ^ 64)
    (hHdr' : p'.hdr = { p.hdr with capital := p.hdr.capital + pay })
    (hDust : DustSwept
      { d with totalResidual := d.totalResidual - pay, totalCapital := d.totalCapital + pay } d'
      { m with realizedPool := m.realizedPool - pay, totalPosPnl := m.totalPosPnl - (p.legs idx).posPnl } m') :
    AbstractVaultBackingInv dexKey pflKeys mktKeys
      { w with
        dex := mapUpdate w.dex dexKey d'
        markets := mapUpdate w.markets kM m'
        portfolios := mapUpdate w.portfolios kP p' } := by
  obtain ⟨d0, vBal0, hD0, hCon0, hV0, hVLe0, hCap0, hIns0, hBuf0⟩ := hI.dexBacked
  obtain rfl := Option.some.inj (hD.symm.trans hD0)
  obtain ⟨_, _, hVP, hVB, hTC, hConD, _, hMD', _, _, _, _, _, _, _, hInsE, hBufE, _, _, _⟩ := hDust
  have h1 := u64_add_nat hCapNW
  have h2 := u64_add_nat hTotNW
  have h3 := u64_sub_nat hLeR
  have hCM : DexBucketsConserved
      { d with totalResidual := d.totalResidual - pay, totalCapital := d.totalCapital + pay } := by
    unfold DexBucketsConserved at hCon0 ⊢
    dsimp only
    omega
  have hSC := sumMap_upd (g := fun q : PortfolioState => q.hdr.capital.toNat + q.hdr.totalLockedMm.toNat)
    (v' := p') hI.nodupPfls (hI.trackedPfls kP p hP hPD) hP
  have hSI := sumMap_upd (g := fun x : Market => x.insurance.toNat) (v' := m')
    hI.nodupMkts (hI.trackedMkts kM m hM hMD) hM
  have hSB := sumMap_upd (g := fun x : Market => x.buffer.toNat) (v' := m')
    hI.nodupMkts (hI.trackedMkts kM m hM hMD) hM
  dsimp only at hTC hInsE hBufE
  unfold portfolioCapitalSum at hCap0
  unfold marketInsuranceSum at hIns0
  unfold marketBufferSum at hBuf0
  exact ⟨singleDex_upd hI.singleDex, hI.nodupPfls, hI.nodupMkts,
    tracked_upd hI.trackedPfls hP (by rw [hHdr']), tracked_upd hI.trackedMkts hM hMD',
    ⟨d', vBal0, mapUpdate_self .., hConD hCM, hVP ▸ hV0, hVB ▸ hVLe0,
      by change sumMap (mapUpdate w.portfolios kP p') _ pflKeys = _
         rw [hTC, h2]
         rw [hHdr'] at hSC
         dsimp only at hSC
         omega,
      by change sumMap (mapUpdate w.markets kM m') _ mktKeys = _
         omega,
      by change sumMap (mapUpdate w.markets kM m') _ mktKeys = _
         omega⟩⟩

theorem inv_of_windDown {dexKey kM : Pubkey} {pflKeys mktKeys : List Pubkey}
    {w : AbstractWorld} {m : Market}
    (hI : AbstractVaultBackingInv dexKey pflKeys mktKeys w) (hM : w.markets kM = some m) :
    AbstractVaultBackingInv dexKey pflKeys mktKeys
      { w with markets := mapUpdate w.markets kM { m with status := STATUS_WINDDOWN } } := by
  obtain ⟨d0, vBal0, hD0, hCon0, hV0, hVLe0, hCap0, hIns0, hBuf0⟩ := hI.dexBacked
  have hEq {g : Market → Nat} (hg : g { m with status := STATUS_WINDDOWN } = g m) :
      sumMap (mapUpdate w.markets kM { m with status := STATUS_WINDDOWN }) g mktKeys = sumMap w.markets g mktKeys := by
    by_cases hMem : kM ∈ mktKeys
    · have := sumMap_upd (g := g) (v' := { m with status := STATUS_WINDDOWN }) hI.nodupMkts hMem hM
      omega
    · unfold sumMap
      exact congrArg List.sum (List.map_congr_left fun x hx => by
        have hne : x ≠ kM := fun h => hMem (h ▸ hx)
        rw [mapUpdate_ne _ _ hne])
  exact ⟨hI.singleDex, hI.nodupPfls, hI.nodupMkts, hI.trackedPfls, tracked_upd hI.trackedMkts hM rfl,
    ⟨d0, vBal0, hD0, hCon0, hV0, hVLe0, hCap0, (hEq rfl).trans hIns0, (hEq rfl).trans hBuf0⟩⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCorePoolInv."

end Percolator.Verify.AbstractCorePoolInv
