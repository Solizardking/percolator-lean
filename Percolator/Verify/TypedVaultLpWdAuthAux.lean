import Percolator.Verify.TypedVaultLpWithdrawPreProof
import Percolator.Verify.TypedVaultLpVaultLink
import Percolator.Verify.TypedVaultQueueCpiTransfer
import Percolator.Verify.TypedVaultQueueCpiWdStage
import Percolator.Verify.TypedVaultQueueCpiDepFrame
import Percolator.Verify.TypedVaultQueueCpiCommitAux
import LeanSVM.Verify.Hygiene

/-!
Helper lemmas for authentic linked-CPI `WithdrawVault` refinement (Issue #150, Astra 6.3 P1 #1):
restricted slot layout, `hwCpi` positive-payout split with `pvRequireExitGate`, trail-path transfer,
slot-0 liveness commit, and authentic Core Op 7 slot-5/slot-0 postcondition.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpWdAuthAux

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.Core Percolator.PercolatorVault
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerVaultOps Percolator.Verify.TypedShareLedgerVaultTakeover
open Percolator.Verify.TypedShareLedgerVaultWithdraw Percolator.Verify.TypedShareLedgerVaultTakeoverCommit
open Percolator.Verify.TypedVaultLpNavMath Percolator.Verify.TypedVaultLpReceiptNi
open Percolator.Verify.TypedVaultLpDelta Percolator.Verify.TypedVaultLpWithdrawPre
open Percolator.Verify.TypedVaultLpWithdrawPreAux Percolator.Verify.TypedVaultLpWithdrawPreProof
open Percolator.Verify.TypedVaultLpVaultLink Percolator.Verify.TypedVaultQueueNiSteps
open Percolator.Verify.TypedVaultQueueNiReadback Percolator.Verify.TypedVaultQueueCpiTransfer
open Percolator.Verify.TypedVaultQueueCpiWdStage Percolator.Verify.TypedVaultQueueCpiDepFrame
open Percolator.Verify.TypedVaultQueueCpiCommitAux

def restrictLayout {ι : Type} (L : OriginalSlotLayout ι) (P : ι → Prop) :
    OriginalSlotLayout { i : ι // P i } where
  slotPtr := fun i => L.slotPtr i.val
  origLen := fun i => L.origLen i.val
  above := fun i => L.above i.val
  fits := fun i => L.fits i.val
  disjoint := fun i j hne => L.disjoint i.val j.val (fun h => hne (Subtype.ext h))

theorem accPtr_le_of_le {s : SvmState} {input : Ptr} {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input accs ixLen) {i j : Nat} (hij : i ≤ j) (hj : j < accs.length) :
    (accPtr input accs i).toNat ≤ (accPtr input accs j).toNat := by
  rw [hv.accPtr_toNat (Nat.le_of_lt (Nat.lt_of_le_of_lt hij hj)), hv.accPtr_toNat (Nat.le_of_lt hj)]
  have := accOffsetNat_mono (accs := accs) hij (Nat.le_of_lt hj)
  omega

theorem hwCpi_pos_split {a : AbstractVaultWithdrawExists.Accs} {payout mk nm : UInt64}
    {s t : SvmState} (hPos : payout > 0)
    (hRoom : 56 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRun : AbstractVaultWithdrawExists.hwCpi a payout mk nm s = .ok () t) :
    ∃ (accs : Ptr) (bump : UInt8) (u : SvmState),
      MemStackOr s u (fun _ => False) ∧ MathSpecs.StackStep s u 56 ∧
      ([0, 8, 16, 24, 32, 40, 48] : List UInt64).map (fun k => u.readU64 (accs + k)) =
        [a.dex, a.vaultPfl, a.vaultAuthPda, a.destTok, a.mint, a.dexVault, a.tokProg] ∧
      u.cpiHandler = s.cpiHandler ∧
      cpiVaultTransfer7 a.percProg accs IxOp.withdrawCollateral payout a.vault.keyPtr bump 1 mk nm u =
        .ok () t ∧
      pvRequireExitGate (AccountView.dataPtr a.vaultPfl) payout t = .ok () t := by
  unfold AbstractVaultWithdrawExists.hwCpi at hRun
  simp only [hPos, ite_true] at hRun
  svm_symexec hRun
  obtain ⟨_, after, transfer, gate⟩ := (bind_ok_iff ..).mp hRun
  obtain rfl := vault_withdraw_exit_gate_state gate
  unfold AbstractVaultWithdrawExists.hwGate at gate
  refine ⟨_, _, _, ?_, hstack, ?_, ?_, transfer, gate⟩
  · svm_frame_close
  · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals svm_pres_close
  · simp only [hs₈, hs₇, hs₆, hs₅, hs₄, hs₃, hs₂, hs₁, SymExec.withStackSp, writeU64_cpiHandler]

theorem pvRequireExitGate_pos_spec {fData payout : UInt64} {s : SvmState}
    (hPos : payout > 0) (hGate : pvRequireExitGate fData payout s = .ok () s) :
    (s.readU64 (fData + PflOff.capital)).toNat +
      (s.readU64 (fData + PflOff.totalLockedMm)).toNat < 2 ^ 64 ∧
    (s.readU64 (fData + PflOff.totalIm) = 0 ∨
      (s.readU64 (fData + PflOff.totalIm)).toNat ≤
        ((s.readU64 (fData + PflOff.capital)).toNat +
          (s.readU64 (fData + PflOff.totalLockedMm)).toNat) / 5) := by
  unfold pvRequireExitGate at hGate
  svm_symexec hGate
  have hPNe : payout ≠ 0 := fun h0 => by
    subst h0
    exact absurd hPos (by decide)
  refine ⟨hadd, ?_⟩
  rcases hreq with (h0 | hIm0) | hLe
  · exact False.elim (hPNe h0)
  · exact Or.inl hIm0
  · right
    have hNat := UInt64.le_iff_toNat_le.mp hLe
    rw [UInt64.toNat_div, MathAuto.toNat_add_eq hadd] at hNat
    exact hNat

theorem trailPath_of_suffix {s0 s1 : SvmState} {lo : Nat} {cur : AccountView}
    {ts : List AccountView} (hP : TakeoverTrailPath s0 cur ts)
    (hAg : ∀ x : Ptr, lo ≤ x.toNat → s1.mem x = s0.mem x)
    (hBnd : ∀ v ∈ ts, lo ≤ v.toNat ∧ v.toNat + 88 < 2 ^ 64) :
    TakeoverTrailPath s1 cur ts := by
  induction hP with
  | nil c0 => exact .nil c0
  | last c0 hW => exact .last c0 hW
  | @step cur0 nxt0 rest0 hW hCur _ ih =>
    have h0 := hBnd cur0 List.mem_cons_self
    have h8 : s1.readU8 cur0 = s0.readU8 cur0 := hAg cur0 h0.1
    have h80 : (cur0 + ABI.accDataLenOffset).toNat = cur0.toNat + 80 :=
      u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
    have h64 : s1.readU64 (cur0 + ABI.accDataLenOffset) = s0.readU64 (cur0 + ABI.accDataLenOffset) :=
      readU64_eq_of_memEqRange (by omega) (fun x hx => by
        unfold inSpan at hx
        rw [h80] at hx
        exact hAg x (by omega))
    have hCur1 : AccountView.nextCursor cur0 s1 = .ok nxt0 s1 := by
      unfold AccountView.nextCursor rawLoadU8 rawLoadU64 at hCur ⊢
      obtain ⟨_, _, h1, hCur⟩ := (bind_ok_iff ..).mp hCur
      cases h1
      rw [bind_ok_iff]
      refine ⟨s0.readU8 cur0, s1, by rw [h8], ?_⟩
      by_cases hD : (s0.readU8 cur0 == ABI.nonDupMarker) = true
      · simp only [hD, ↓reduceIte] at hCur ⊢
        obtain ⟨_, _, h2, hCur⟩ := (bind_ok_iff ..).mp hCur
        cases h2
        rw [bind_ok_iff]
        refine ⟨s0.readU64 (cur0 + ABI.accDataLenOffset), s1, by rw [h64], ?_⟩
        cases hCur
        rfl
      · rw [ite_eq_right hD] at hCur ⊢
        cases hCur
        rfl
    exact .step hW hCur1 (ih (fun v hv => hBnd v (List.mem_cons_of_mem _ hv)))

theorem commit_slot0_live {vaultProgId vaultKey : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {uB2 post : SvmState}
    {burn : UInt64} (b : TxSlotBundle c metas sg ix vaultProgId 11)
    (hNd0 : b.nonDup 0 = true) (hWr0 : WritableSlot b 0) (hK0 : b.key 0 = vaultKey)
    (hLive : VaultLiveAt vaultProgId vaultKey c)
    (hBurnLe : burn.toNat ≤ vaultTotalShares c vaultKey)
    (hDead : DEAD_PV_SHARES.toNat ≤ vaultTotalShares c vaultKey - burn.toNat)
    (hHdr0 : AccMemUnchanged b.sPre uB2 (b.slotPtr 0) 92)
    (hSh2 : uB2.readU64 (b.dataPtr 0 + PvOff.totalShares) =
      b.sPre.readU64 (b.dataPtr 0 + PvOff.totalShares) - burn)
    (hPost0 : ∀ x : Ptr, (b.slotPtr 0).toNat ≤ x.toNat →
      x.toNat < (b.slotPtr 0).toNat + 88 + (b.acct 0).data.size + 10240 →
      post.mem x = uB2.mem x) :
    let c' := commitTx c metas sg post
    VaultLiveAt vaultProgId vaultKey c' ∧
    vaultTotalShares c' vaultKey = vaultTotalShares c vaultKey - burn.toNat := by
  obtain ⟨⟨va, hva, vOwn, vSz, vMag⟩, _⟩ := hLive
  have hA0 : b.acct 0 = va := by
    simp only [TxSlotBundle.acct, hK0, AgaveAuto.acctOrEmpty_eq_of_lookup hva]
  have h0Lt : 0 < metas.length := Nat.lt_of_lt_of_le (by decide) b.hLen
  have hHi0 : (b.slotPtr 0).toNat + 88 + (b.acct 0).data.size + 10240 < 2 ^ 64 :=
    (b.slot_info hNd0).2.1
  have hHdrPost : AccMemUnchanged b.sPre post (b.slotPtr 0) 92 := fun x hx =>
    (hHdr0 x hx).trans (hPost0 x hx.1 (by have hLt92 : x.toNat < (b.slotPtr 0).toNat + 92 := hx.2
                                          rw [hA0, vSz]
                                          have : PvOff.size.toNat = 304 := rfl
                                          omega)).symm
  have hRb := slot_readback_and_magic_of_unchanged92 (b := b) (i := 0) hWr0 hK0
    ⟨va, hva, vOwn, vSz, vMag⟩ hHdrPost
  have hLk' : (commitTx c metas sg post).accts vaultKey =
      some ((commitTx c metas sg post).acctOrEmpty (b.key 0)) := hK0 ▸ hRb.1.lookup
  have hSz' : ((commitTx c metas sg post).acctOrEmpty (b.key 0)).data.size = PvOff.size.toNat :=
    hRb.1.data_size_eq.trans (hA0.symm ▸ vSz)
  have hOwn' : ((commitTx c metas sg post).acctOrEmpty (b.key 0)).owner = vaultProgId :=
    hRb.1.owner_eq.trans (hA0.symm ▸ vOwn)
  have hDP0 : (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88 :=
    dataPtr_toNat_of_lt (a := b.slotPtr 0) (by omega)
  have hMag' : byteArrayReadU32 ((commitTx c metas sg post).acctOrEmpty (b.key 0)).data 0 =
      MAGIC_PVAULT := by
    have hRd32 := commitTx_slot_readU32 c metas sg post (j := 0) h0Lt hK0 (b.hNonDup 0 hNd0)
      (hK0 ▸ hWr0.2) hLk' 0 (by rw [hSz']
                                decide) (by change (b.dataPtr 0).toNat + _ < 2 ^ 64
                                            rw [hSz', hDP0]
                                            rw [hA0, vSz] at hHi0
                                            omega)
    have hD0 : AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) + UInt64.ofNat 0 =
        b.dataPtr 0 := by
      rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0]
      rfl
    rw [hRd32, hD0]
    exact hRb.2
  have hShPost : post.readU64 (b.dataPtr 0 + PvOff.totalShares) =
      uB2.readU64 (b.dataPtr 0 + PvOff.totalShares) := by
    have hShB : PvOff.totalShares.toNat + 8 ≤ PvOff.size.toNat := by decide
    have hOff : (b.dataPtr 0 + PvOff.totalShares).toNat =
        (b.dataPtr 0).toNat + PvOff.totalShares.toNat :=
      u64_add_toNat_noWrap (by rw [hA0, vSz] at hHi0
                               omega)
    exact readU64_eq_of_memEqRange (by rw [hA0, vSz] at hHi0
                                       omega) (fun x hx => by
      unfold inSpan at hx
      rw [hOff] at hx
      have h8 : (8 : UInt64).toNat = 8 := rfl
      exact hPost0 x (by omega) (by rw [hA0, vSz]
                                    omega))
  have hTotRd := commitTx_slot_readU64 c metas sg post (j := 0) h0Lt hK0 (b.hNonDup 0 hNd0)
    (hK0 ▸ hWr0.2) hLk' PvOff.totalShares.toNat (by rw [hSz']
                                                    decide) (by
      change (b.dataPtr 0).toNat + PvOff.totalShares.toNat + 8 ≤ 2 ^ 64
      rw [hDP0]
      rw [hA0, vSz] at hHi0
      have : PvOff.totalShares.toNat + 8 ≤ PvOff.size.toNat := by decide
      omega)
  have hTotPre : (b.sPre.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat =
      vaultTotalShares c vaultKey :=
    bundle_pre_vaultTotalShares b 0 hNd0 hK0 ⟨va, hva, vOwn, vSz, vMag⟩
  have hTot' : vaultTotalShares (commitTx c metas sg post) vaultKey =
      vaultTotalShares c vaultKey - burn.toNat := by
    have hDSh : AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) +
        UInt64.ofNat PvOff.totalShares.toNat = b.dataPtr 0 + PvOff.totalShares := by
      rw [UInt64.ofNat_toNat]
      rfl
    unfold vaultTotalShares Chain.acctOrEmpty
    rw [hLk']
    dsimp only
    rw [hTotRd, hDSh, hShPost, hSh2, u64_sub_toNat_noWrap (hTotPre.symm ▸ hBurnLe), hTotPre]
    rfl
  refine ⟨⟨⟨_, hLk', hOwn', hSz', hMag'⟩, ?_⟩, hTot'⟩
  rw [hTot']
  have : 0 < DEAD_PV_SHARES.toNat := by decide
  omega

theorem nodup_map_inj {α β : Type} {f : α → β} {l : List α} (hl : l.Nodup)
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hMem => ?_, ih hl.2 (fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y
      (List.mem_cons_of_mem a hy))⟩
    obtain ⟨b, hb, hEq⟩ := List.mem_map.mp hMem
    exact hl.1 ((hinj b (List.mem_cons_of_mem a hb) a List.mem_cons_self hEq) ▸ hb)

theorem range11_mem {n j : Nat} (h : j ∈ List.range' 11 n) : 11 ≤ j ∧ j < 11 + n := by
  have h1 := List.mem_range'.mp h
  omega

theorem wd_restricted_lens {vaultProgId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {uB2 staged : SvmState}
    (b : TxSlotBundle c metas sg ix vaultProgId 11)
    (hHdr0 : AccMemUnchanged b.sPre uB2 (b.slotPtr 0) 92)
    (hStAbove : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → staged.mem x = uB2.mem x)
    (hStSuf : ∀ x : Ptr, (b.slotPtr 3).toNat ≤ x.toNat → staged.mem x = b.sPre.mem x) :
    let L0 := txSlotLayout c metas sg ix vaultProgId hCpi b.hB
    let L := restrictLayout L0 (fun i => i.val.val ≠ 1 ∧ i.val.val ≠ 2)
    ∀ i, (staged.readU64 (L.lamportsPtr i + 8)).toNat = L.origLen i := by
  intro L0 L ⟨i, h1, h2⟩
  have hAb := L0.above i
  have hFitI := L0.fits i
  have hL8 : (L0.lamportsPtr i + 8).toNat = (L0.slotPtr i).toNat + 80 := by
    have h72 := L0.lamportsPtr_toNat i
    rw [u64_add_toNat_noWrap (by change (L0.lamportsPtr i).toNat + 8 < 2 ^ 64
                                 omega), h72]
    rfl
  have hPreLen : (b.sPre.readU64 (L0.lamportsPtr i + 8)).toNat = L0.origLen i := by
    have hV := b.validInput.slotsValid i.val.val i.val.isLt
    have hF : (b.specs[i.val.val]'i.val.isLt).isDup = false := i.property
    unfold ValidAccSlot at hV
    rw [hF] at hV
    simp only [Bool.false_eq_true, ↓reduceIte] at hV
    have hEq : L0.lamportsPtr i + 8 = accPtr ACC_MEM_LO b.specs i.val.val + ABI.accDataLenOffset := by
      unfold OriginalSlotLayout.lamportsPtr
      rw [u64_add_assoc]
      rfl
    rw [hEq, hV.2.2.2.2.2.2.2.1]
    rfl
  have hEqSt : staged.readU64 (L0.lamportsPtr i + 8) = b.sPre.readU64 (L0.lamportsPtr i + 8) := by
    apply readU64_eq_of_memEqRange (by omega)
    intro x hx
    unfold inSpan at hx
    rw [hL8] at hx
    by_cases hGe3 : 3 ≤ i.val.val
    · have hOrd : (b.slotPtr 3).toNat ≤ (L0.slotPtr i).toNat :=
        accPtr_le_of_le b.validInput hGe3 i.val.isLt
      exact hStSuf x (by omega)
    · have h0 : i.val.val = 0 := by omega
      have hEq0 : L0.slotPtr i = b.slotPtr 0 := by
        change accPtr ACC_MEM_LO b.specs i.val.val = accPtr ACC_MEM_LO b.specs 0
        rw [h0]
      rw [hEq0] at hx hAb
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have h92 : (92 : UInt64).toNat = 92 := rfl
      exact (hStAbove x (by omega)).trans (hHdr0 x ⟨by omega, by omega⟩).symm
  change (staged.readU64 (L0.lamportsPtr i + 8)).toNat = L0.origLen i
  rw [hEqSt]
  exact hPreLen

#print axioms commit_slot0_live
#print axioms wd_restricted_lens

end Percolator.Verify.TypedVaultLpWdAuthAux

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpWdAuthAux."
