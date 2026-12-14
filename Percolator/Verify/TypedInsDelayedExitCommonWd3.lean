import Percolator.Verify.TypedInsDelayedExitCommonSlots
import LeanSVM.Verify.Hygiene

/-!
# Shared Withdraw Hypotheses Part 3: Memory Bounds & Disjointness (Issue #148)

Proves `inAccMem`, `mktPoolDisj`, `recOut`, `poolOut`, `vaultOut`, and `percOut` algebraically
from `FixtureWdInputs` (zero `decide +kernel` on `serializeMem`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsDelayedExitCommonWd3

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
  LeanSVM.Verify.ChainLiveness
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)
open Percolator Percolator.Core Percolator.InsuranceModule
  Percolator.Verify.TypedInsDelayedExitFixture Percolator.Verify.TypedInsDelayedExitTxGeom
  Percolator.Verify.TypedInsDelayedExitCommonBytes
  Percolator.Verify.TypedInsDelayedExitCommonSlots

theorem common_wd_part3 {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {recKey ownerKey destKey : Pubkey} {recData : ByteArray}
    {insCash totSh dexIns dexVlt destBal vltSplBal burn payout : UInt64} {s : SvmState}
    (I : FixtureWdInputs c metas sg ix recKey ownerKey destKey recData
      insCash totSh dexIns dexVlt destBal vltSplBal burn payout)
    (hMem : s.mem = (serializeTx c metas sg ix fModProg).mem) :
    let specs := txAccSpecs c metas sg
    let v := accPtr ACC_MEM_LO specs
    (inAccMem (AccountView.dataPtr (v 1)) 136 ∧ inAccMem (v 0) 88 ∧
      inAccMem (AccountView.dataPtr (v 0)) 168 ∧ inAccMem (v 4) 88 ∧
      inAccMem (AccountView.dataPtr (v 4)) MktOff.size.toNat ∧
      spansDisjoint (v 4) (88 + MktOff.size) (v 0) (88 + InsPoolOff.size) ∧
      inAccMem (v 9) 88) ∧
    ((∀ a ∈ [v 3, v 4, v 0, v 5, v 6, v 7, v 8],
        (AccountView.dataPtr (v 1)).toNat + 136 ≤ a.toNat ∨
        (AccountView.dataPtr a).toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
          MAX_PERMITTED_DATA_INCREASE.toNat ≤ (AccountView.dataPtr (v 1)).toNat) ∧
      (∀ a ∈ [v 3, v 4, v 5, v 6, v 7, v 8],
        (v 0).toNat + 256 ≤ a.toNat ∨
        (AccountView.dataPtr a).toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
          MAX_PERMITTED_DATA_INCREASE.toNat ≤ (v 0).toNat) ∧
      (∀ a ∈ [v 3, v 4, v 0, v 5, v 6, v 8],
        (AccountView.dataPtr (v 7)).toNat + 165 ≤ a.toNat ∨
        (AccountView.dataPtr a).toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
          MAX_PERMITTED_DATA_INCREASE.toNat ≤ (AccountView.dataPtr (v 7)).toNat) ∧
      (((AccountView.dataPtr (v 1)).toNat + 136 ≤ (v 9).toNat ∨
          (v 9).toNat + 88 ≤ (AccountView.dataPtr (v 1)).toNat) ∧
        ((AccountView.dataPtr (v 0) + InsPoolOff.totalShares).toNat + 8 ≤ (v 9).toNat ∨
          (v 9).toNat + 88 ≤ (AccountView.dataPtr (v 0) + InsPoolOff.totalShares).toNat))) := by
  have hMLen := wd_metasLen I
  have hPF := fPoolData_fields I.totShOk
  have hMF := fMktData_fields I.insCashOk
  have hVltF := fTokData_fields (Or.inl rfl) I.vltSplOk
  have hA0 : c.accts (metas[0]'(by omega)).key =
      some (wAcct fInsPool fModProg (fPoolData 0 1 totSh)) := by
    simp only [I.metasEq]
    exact I.a0
  have hA1 : c.accts (metas[1]'(by omega)).key = some (wAcct recKey fModProg recData) := by
    simp only [I.metasEq]
    exact I.a1
  have hA4 : c.accts (metas[4]'(by omega)).key =
      some (wAcct fMktKey fCoreProg (fMktData insCash)) := by
    simp only [I.metasEq]
    exact I.a4
  have hA7 : c.accts (metas[7]'(by omega)).key =
      some (wAcct fVaultKey splTokenProgId (fTokData fVaultKey vltSplBal)) := by
    simp only [I.metasEq]
    exact I.a7
  have hL0 : s.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0 + ABI.accDataLenOffset) =
      168 := by
    rw [wd_slotLen I hMem 0 (by decide), wd_acctOrEmpty hA0]
    change UInt64.ofNat (fPoolData 0 1 totSh).size = 168
    rw [hPF.1]
    rfl
  have hL1 : s.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1 + ABI.accDataLenOffset) =
      136 := by
    rw [wd_slotLen I hMem 1 (by decide), wd_acctOrEmpty hA1]
    change UInt64.ofNat recData.size = 136
    rw [I.recSz]
    rfl
  have hL4 : s.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4 + ABI.accDataLenOffset) =
      MktOff.size := by
    rw [wd_slotLen I hMem 4 (by decide), wd_acctOrEmpty hA4]
    change UInt64.ofNat (fMktData insCash).size = 464
    rw [hMF.1]
    rfl
  have hL7 : s.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 7 + ABI.accDataLenOffset) =
      165 := by
    rw [wd_slotLen I hMem 7 (by decide), wd_acctOrEmpty hA7]
    change UInt64.ofNat (fTokData fVaultKey vltSplBal).size = 165
    rw [hVltF.1]
    rfl
  have hMP : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have hD0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0)
    (wd_slotInL I hMem 0 (by decide)).1.2
  have hD1 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1)
    (wd_slotInL I hMem 1 (by decide)).1.2
  have hD4 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4)
    (wd_slotInL I hMem 4 (by decide)).1.2
  have hD7 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) 7)
    (wd_slotInL I hMem 7 (by decide)).1.2
  have hD9 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) 9)
    (wd_slotInL I hMem 9 (by decide)).1.2
  have hInData : ∀ (k : Nat) (hk : k < 10) (sz : Nat),
      s.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k + ABI.accDataLenOffset) =
        UInt64.ofNat sz →
      sz < 2 ^ 64 →
      inAccMem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k)) sz :=
    fun k hk sz hEq hLt => by
      have h := wd_slotInL I hMem k hk
      have hD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) k) h.1.2
      have hU64 : UInt64.size = 2 ^ 64 := rfl
      have hN : (s.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k +
          ABI.accDataLenOffset)).toNat = sz := by
        rw [hEq]
        exact UInt64.toNat_ofNat_of_lt (by omega)
      refine ⟨?_, ?_⟩
      · have := h.1.1
        omega
      · have := h.2.1
        omega
  have hNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) +
      InsPoolOff.totalShares).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0).toNat + 104 := by
    have hL0' := (wd_slotInL I hMem 0 (by decide)).2.1
    rw [hL0] at hL0'
    have h16 : InsPoolOff.totalShares.toNat = 16 := rfl
    rw [u64_add_toNat_noWrap (by omega), hD0, h16]
  refine ⟨⟨hInData 1 (by decide) 136 hL1 (by decide), (wd_slotInL I hMem 0 (by decide)).1,
      hInData 0 (by decide) 168 hL0 (by decide), (wd_slotInL I hMem 4 (by decide)).1,
      hInData 4 (by decide) MktOff.size.toNat hL4 (by decide),
      by
        have h := wd_slotDisj I hMem 4 0 (by decide) (by decide) (by decide)
        rw [hL4, hL0] at h
        unfold spansDisjoint
        have : (88 + MktOff.size).toNat = 88 + MktOff.size.toNat := rfl
        have : (88 + InsPoolOff.size).toNat = 88 + 168 := rfl
        have : (168 : UInt64).toNat = 168 := rfl
        exact h.imp (fun hl => by omega) (fun hr => by omega),
      (wd_slotInL I hMem 9 (by decide)).1⟩,
    ⟨fun a ha => by
      have hR : ∀ (k : Nat) (hk : k < 10), 1 ≠ k →
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1)).toNat + 136 ≤
            (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k).toNat ∨
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k)).toNat +
            (s.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k + ABI.accDataLenOffset)).toNat +
            MAX_PERMITTED_DATA_INCREASE.toNat ≤
            (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1)).toNat :=
        fun k hk hne => (wd_slotDisj I hMem 1 k (by decide) hk hne).imp
          (fun hl => by
            rw [hL1] at hl
            have : (136 : UInt64).toNat = 136 := rfl
            omega)
          (fun hr => by omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hR 3 (by decide) (by decide)
      · exact hR 4 (by decide) (by decide)
      · exact hR 0 (by decide) (by decide)
      · exact hR 5 (by decide) (by decide)
      · exact hR 6 (by decide) (by decide)
      · exact hR 7 (by decide) (by decide)
      · exact hR 8 (by decide) (by decide),
      fun a ha => by
        have hP : ∀ (k : Nat) (hk : k < 10), 0 ≠ k →
            (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0).toNat + 256 ≤
              (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k).toNat ∨
            (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k)).toNat +
              (s.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k +
                ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat ≤
              (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0).toNat :=
          fun k hk hne => (wd_slotDisj I hMem 0 k (by decide) hk hne).imp (fun hl => by
            rw [hL0] at hl
            have : (168 : UInt64).toNat = 168 := rfl
            omega) id
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hP 3 (by decide) (by decide)
        · exact hP 4 (by decide) (by decide)
        · exact hP 5 (by decide) (by decide)
        · exact hP 6 (by decide) (by decide)
        · exact hP 7 (by decide) (by decide)
        · exact hP 8 (by decide) (by decide),
      fun a ha => by
        have hV : ∀ (k : Nat) (hk : k < 10), 7 ≠ k →
            (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 7)).toNat + 165 ≤
              (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k).toNat ∨
            (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k)).toNat +
              (s.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k +
                ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat ≤
              (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 7)).toNat :=
          fun k hk hne => (wd_slotDisj I hMem 7 k (by decide) hk hne).imp
            (fun hl => by
              rw [hL7] at hl
              have : (165 : UInt64).toNat = 165 := rfl
              omega)
            (fun hr => by omega)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hV 3 (by decide) (by decide)
        · exact hV 4 (by decide) (by decide)
        · exact hV 0 (by decide) (by decide)
        · exact hV 5 (by decide) (by decide)
        · exact hV 6 (by decide) (by decide)
        · exact hV 8 (by decide) (by decide),
      ⟨(wd_slotDisj I hMem 1 9 (by decide) (by decide) (by decide)).imp
          (fun hl => by
            rw [hL1] at hl
            have : (136 : UInt64).toNat = 136 := rfl
            omega)
          (fun hr => by omega),
        (wd_slotDisj I hMem 0 9 (by decide) (by decide) (by decide)).imp
          (fun hl => by
            rw [hL0] at hl
            have : (168 : UInt64).toNat = 168 := rfl
            omega)
          (fun hr => by omega)⟩⟩⟩

#print axioms common_wd_part3

end Percolator.Verify.TypedInsDelayedExitCommonWd3

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsDelayedExitCommonWd3."
