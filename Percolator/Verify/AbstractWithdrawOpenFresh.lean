/-
  Percolator.Verify.AbstractWithdrawOpenFresh -- Issues #110, #171:
  a serialized Op 7 transaction with live trailing markets satisfies Core's `OpenPortfolioFresh`,
  and Op 7's writes keep every leg slot.
-/
import Percolator.Verify.AbstractVaultOpenCore

namespace Percolator.Verify.AbstractWithdrawOpenMultiLeg

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify ConstructiveChainAuto Percolator.Verify.TypedOutageExit Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractVaultWithdrawFull Percolator.Verify.AbstractVaultOpenFresh
open LeanSVM.Verify.ConstructiveAuto

/-- The trailing slots of a serialized transaction form a positional cursor chain. -/
private theorem trailCursors_range {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} (b : TxSlotBundle c metas sg ix pid n) :
    ∀ (m k0 : Nat), k0 + m ≤ metas.length →
      TrailCursors (b.slotPtr k0) ((List.range' k0 m).map b.slotPtr) b.sPre
  | 0, _, _ => trivial
  | 1, _, _ => rfl
  | m + 2, k0, h => ⟨rfl, b.nextCursor_at (by omega), trailCursors_range b (m + 1) (k0 + 1) (by omega)⟩

/-- Byte-level live-leg premises of a serialized Op 7 transaction give Core's freshness bundle. -/
theorem openFresh_serialized {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {trailKeys : List Pubkey}
    (b : TxSlotBundle c metas sg ix pid (7 + trailKeys.length)) (mktAcct : Nat → ChainAcct)
    (hLenM : metas.length = 7 + trailKeys.length)
    (nd : ∀ i : Fin (7 + trailKeys.length), b.nonDup i = true)
    (fs : (b.acct ⟨1, by omega⟩).data.size = portfolioLayout.totalSize.toNat)
    (hAcctM : ∀ r (hr : r < trailKeys.length), b.acct ⟨7 + r, by omega⟩ = mktAcct r)
    (hKeyM : ∀ r (hr : r < trailKeys.length), b.key ⟨7 + r, by omega⟩ = trailKeys[r])
    (trailNd : trailKeys.Nodup) (hk1 : 1 ≤ trailKeys.length)
    (mktOwn : ∀ r, r < trailKeys.length → (mktAcct r).owner = pid)
    (mktSz : ∀ r, r < trailKeys.length → (mktAcct r).data.size = Market.size.toNat)
    (mktMagic : ∀ r, r < trailKeys.length → (Market.readBytes (mktAcct r).data).magic = MAGIC_MARKET)
    (openLegs : ∀ i : Fin 8,
      let l := portfolioLayout.readSlotBytes (b.acct ⟨1, by omega⟩).data i.val
      l.active = 0 ∨ l.side = SIDE_FLAT ∨ ∃ r : Fin trailKeys.length,
      let M := Market.readBytes (mktAcct r.val).data
      l.active ≠ 0 ∧ l.side ≠ SIDE_FLAT ∧ l.market = trailKeys[r.val] ∧ l.lastRefreshSlot = b.sPre.slot ∧
      l.bankruptMark = 0 ∧ l.cachedMm.toNat ≤ l.lockedMm.toNat ∧ l.cachedMm.toNat = newMarginNat l M M.mmBps ∧
      l.cachedIm.toNat = newMarginNat l M M.imBps ∧ l.entryK = (if l.side = SIDE_LONG then M.kLong else M.kShort) ∧
      (M.lastOracleSlot ≠ b.sPre.slot ∨ l.postOracle = 1) ∧ 0 < l.rawBasis.toNat ∧
      LiveMarginFits l M ∧
      (if b.sPre.slot ≥ M.lastOracleSlot then b.sPre.slot - M.lastOracleSlot else 0) ≤ M.maxStaleness ∧
      M.status = STATUS_ACTIVE) :
    OpenPortfolioFresh (b.dataPtr 1) b.progIdPtr (b.slotPtr 7) (UInt64.ofNat trailKeys.length) b.sPre.slot
      ((List.range' 7 trailKeys.length).map b.slotPtr) b.sPre := by
  have fF (i : Fin (7 + trailKeys.length)) := slotFacts b i.isLt (nd i)
  have h64 : 7 + trailKeys.length < 2 ^ 64 :=
    (by simpa only [TxSlotBundle.specs, txAccSpecs_length] using hLenM : b.specs.length = _) ▸ b.validInput.lenLt64
  have cnt : (UInt64.ofNat trailKeys.length).toNat = trailKeys.length := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have slotOf {m : AccountView} (hm : m ∈ (List.range' 7 trailKeys.length).map b.slotPtr) :
      ∃ r, ∃ hr : r < trailKeys.length, m = b.slotPtr (7 + r) := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
    have := List.mem_range'_1.mp hi
    exact ⟨i - 7, by omega, by rw [show 7 + (i - 7) = i by omega]⟩
  have gM (r : Nat) (hr : r < trailKeys.length) : Market.size.toNat ≤ (b.acct ⟨7 + r, by omega⟩).data.size :=
    Nat.le_of_eq ((congrArg (·.data.size) (hAcctM r hr)).trans (mktSz r hr)).symm
  have fSpan : SpanValid (b.dataPtr 1) portfolioLayout.totalSize := by
    have v := (b.slot_spanValid (nd ⟨1, by omega⟩)).1
    rwa [fs] at v
  obtain ⟨_, preL, _⟩ := portfolioLayout.readBytes_pre b (nd ⟨1, by omega⟩) (Nat.le_of_eq fs.symm)
  refine ⟨UInt64.lt_iff_toNat_lt.mpr (cnt.symm ▸ hk1), by simpa using cnt, trailCursors_range b _ 7 (by omega),
    fun m hm => ?_, fun m hm => ?_,
    fun j hj => portfolioLayout.slot_spanValid (portfolioLayout.frame_of_spanValid fSpan) hj,
    ⟨Nat.le_trans (fF ⟨0, by omega⟩).above (by
      have := (b.disj_progId (nd ⟨0, by omega⟩)).1
      omega), (b.disj_progId (nd ⟨0, by omega⟩)).2⟩, fun m hm => ?_, fun x hx y hy e => ?_, fun j hj => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := slotOf hm
    have fit : (b.slotPtr (7 + r)).toNat + 88 + _ + _ < 2 ^ 64 := (fF ⟨7 + r, by omega⟩).fits
    exact ⟨(fF ⟨7 + r, by omega⟩).above, by omega⟩
  · obtain ⟨r, hr, rfl⟩ := slotOf hm
    exact (fF ⟨7 + r, by omega⟩).spanValid (gM r hr)
  · obtain ⟨r, hr, rfl⟩ := slotOf hm
    exact (fF ⟨7 + r, by omega⟩).marker
  · obtain ⟨r, hr, rfl⟩ := slotOf hx
    obtain ⟨q, hq, rfl⟩ := slotOf hy
    have e' := ((fF ⟨7 + r, by omega⟩).key.symm.trans e).trans (fF ⟨7 + q, by omega⟩).key
    rw [hKeyM r hr, hKeyM q hq] at e'
    rw [(List.Nodup.getElem_inj trailNd).mp e']
  · dsimp only
    have hL : Leg.read b.sPre (Core.Kernels.legPtrAt (b.dataPtr 1) j) =
        portfolioLayout.readSlotBytes (b.acct ⟨1, by omega⟩).data j.toNat :=
      (by simpa only [UInt64.ofNat_toNat] using (preL j.toNat hj).symm :
        portfolioLayout.readSlot b.sPre (b.dataPtr 1) j = _)
    rw [hL]
    rcases openLegs ⟨j.toNat, hj⟩ with flat | flat | ⟨r, hOpen⟩
    · exact Or.inl flat
    · exact Or.inr (Or.inl flat)
    · have fr := fF ⟨7 + r.val, by omega⟩
      have preM : Market.read b.sPre (AccountView.dataPtr (b.slotPtr (7 + r.val))) =
          Market.readBytes (mktAcct r.val).data :=
        (hAcctM r.val r.isLt ▸ Market.readBytes_eq_read_pre b (nd ⟨7 + r.val, by omega⟩) (gM r.val r.isLt)).symm
      refine Or.inr (Or.inr ⟨b.slotPtr (7 + r.val), List.mem_map.mpr ⟨7 + r.val, List.mem_range'_1.mpr
        ⟨by omega, by omega⟩, rfl⟩, fun e => absurd (e ▸ fr.above) (by decide),
        fr.key.trans ((hKeyM r.val r.isLt).trans hOpen.2.2.1.symm),
        fr.owner.trans ((congrArg ChainAcct.owner (hAcctM r.val r.isLt)).trans
          ((mktOwn r.val r.isLt).trans b.lift_progId.symm)),
        fr.dataLen.trans (congrArg UInt64.ofNat ((congrArg (·.data.size) (hAcctM r.val r.isLt)).trans
          (mktSz r.val r.isLt))), ?_⟩)
      rw [preM]
      exact ⟨mktMagic r.val r.isLt, hOpen.1, hOpen.2.1, hOpen.2.2.2⟩

/-- The five words written by Op 7 avoid every leg slot of the serialized portfolio. -/
theorem legs_kept_serialized {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} (b : TxSlotBundle c metas sg ix pid n) (h6 : 5 < n)
    (nd : ∀ i : Fin n, b.nonDup i = true) {t : SvmState}
    (g0 : 136 ≤ (b.acct ⟨0, by omega⟩).data.size) (g1 : 976 ≤ (b.acct ⟨1, by omega⟩).data.size)
    (g3 : 165 ≤ (b.acct ⟨3, by omega⟩).data.size) (g5 : 165 ≤ (b.acct ⟨5, by omega⟩).data.size)
    (frame : MemStackOr b.sPre t (fun x => inSpan (AccountView.dataPtr (b.slotPtr 1) + PflOff.capital) 8 x ∨
      inSpan (AccountView.dataPtr (b.slotPtr 0) + DexOff.totalCapital) 8 x ∨
      inSpan (AccountView.dataPtr (b.slotPtr 0) + DexOff.vaultBalance) 8 x ∨
      transferBalanceWrites (b.slotPtr 5) (b.slotPtr 3) x)) {j : UInt64} (hj : j.toNat < 8) :
    Leg.read t (portfolioLayout.slotPtr (AccountView.dataPtr (b.slotPtr 1)) j) =
      Leg.read b.sPre (portfolioLayout.slotPtr (AccountView.dataPtr (b.slotPtr 1)) j) := by
  have fF (i : Fin n) := slotFacts b i.isLt (nd i)
  have top (i : Nat) (hi : i < n) : (AccountView.dataPtr (b.slotPtr i)).toNat = (b.slotPtr i).toNat + 88 := by
    have fit : (b.slotPtr i).toNat + 88 + _ + _ < 2 ^ 64 := (fF ⟨i, hi⟩).fits
    exact dataPtr_toNat_of_lt (by omega)
  have fld (i : Nat) (hi : i < n) (off : UInt64) (fit : off.toNat + 8 ≤ (b.acct ⟨i, hi⟩).data.size) :
      (AccountView.dataPtr (b.slotPtr i) + off).toNat = (b.slotPtr i).toNat + 88 + off.toNat :=
    ((fF ⟨i, hi⟩).field fit).1.trans (congrArg (· + off.toNat) (top i hi))
  have dis (k : Nat) (hk : k < n) (hne : 1 ≠ k) (v : UInt64) (hv : v.toNat ≤ (b.acct ⟨k, hk⟩).data.size) :=
    slot_disj88 b (i := ⟨1, by omega⟩) (fun e => hne (congrArg Fin.val e)) (nd _) (nd _) (szi := 976) g1 hv
  have hf : portfolioLayout.frame (AccountView.dataPtr (b.slotPtr 1)) :=
    portfolioLayout.frame_of_spanValid ((fF ⟨1, by omega⟩).spanValid (w := portfolioLayout.totalSize) g1)
  refine Leg.read_eq_of_memStackOr (portfolioLayout.slot_spanValid hf hj) frame fun x hx h => ?_
  have lp : (portfolioLayout.slotPtr (AccountView.dataPtr (b.slotPtr 1)) j).toNat =
      (AccountView.dataPtr (b.slotPtr 1)).toNat + 144 + j.toNat * 104 := hf.slotPtr_toNat hj
  have p1 := top 1 (by omega)
  have c1 := fld 1 (by omega) PflOff.capital (Nat.le_trans (by decide) g1)
  have c2 := fld 0 (by omega) DexOff.totalCapital (Nat.le_trans (by decide) g0)
  have c3 := fld 0 (by omega) DexOff.vaultBalance (Nat.le_trans (by decide) g0)
  have c4 := fld 5 (by omega) 64 (Nat.le_trans (by decide) g5)
  have c5 := fld 3 (by omega) 64 (Nat.le_trans (by decide) g3)
  have d0 := dis 0 (by omega) (by decide) 136 g0
  have d5 := dis 5 (by omega) (by decide) 165 g5
  have d3 := dis 3 (by omega) (by decide) 165 g3
  have ⟨o1, o2, o3⟩ : PflOff.capital.toNat = 88 ∧ DexOff.totalCapital.toNat = 96 ∧ DexOff.vaultBalance.toNat = 88 :=
    ⟨rfl, rfl, rfl⟩
  simp only [inSpan, spansDisjoint, transferBalanceWrites, UInt64.reduceToNat, UInt64.reduceAdd] at h d0 d5 d3 c4 c5
  change _ ≤ _ ∧ _ < _ + 104 at hx
  omega

end Percolator.Verify.AbstractWithdrawOpenMultiLeg

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWithdrawOpenMultiLeg."
