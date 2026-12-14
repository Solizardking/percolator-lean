import Percolator.Verify.TypedDepositStep
import Percolator.Verify.TypedOutageExit
import LeanSVM.Verify.Hygiene

/-!
Non-amount SPL token account byte preservation (`off < 165`, `off < 64 ∨ 72 ≤ off`) across
Op 6 (`DepositCollateral`) so downstream Op 7 (`WithdrawCollateral`) retains all SPL token
account invariants (mint, owner, state, is_native, delegate) on both `vault` and `src`.
-/

namespace Percolator.Verify.TypedDepositByteFrame

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Input
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveAuto
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedDepositStep Percolator.Verify.TypedOutageExit

/-- Any byte outside `[64, 72)` of committed slot `3` (`src`) or `5` (`vault`) is bit-for-bit
preserved across Op 6 (`DepositCollateral`). -/
theorem deposit_nonAmt_byte_eq {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sCpi s2 t : SvmState}
    (b : TxSlotBundle c metas signers ix pid 7) (nd : ∀ i : Fin 7, b.nonDup i = true)
    (g0 : Dex.size.toNat ≤ (b.acct 0).data.size)
    (g1 : portfolioLayout.totalSize.toNat ≤ (b.acct 1).data.size)
    (g3 : (165 : UInt64).toNat ≤ (b.acct 3).data.size)
    (g5 : (165 : UInt64).toNat ≤ (b.acct 5).data.size)
    (hXferMem : MemStackOr b.sPre sCpi (transferBalanceWrites (b.slotPtr 3) (b.slotPtr 5)))
    (hW12 : MemStackOr sCpi s2 (inSpan (b.dataPtr 0) Dex.size))
    (hW23 : MemStackOr s2 t (inSpan (b.dataPtr 1 + PortfolioHeader.capitalOff) 8))
    {k : Fin 7} (hk : k = 3 ∨ k = 5) (hRb : SlotReadback b t k)
    {off : Nat} (hoff : off < 165) (hOut : off < 64 ∨ 72 ≤ off) :
    byteArrayRead ((commitTx c metas signers t).acctOrEmpty (b.key k)).data off =
      byteArrayRead (b.acct k).data off := by
  have gk : (165 : UInt64).toNat ≤ (b.acct k).data.size := by
    rcases hk with rfl | rfl
    · exact g3
    · exact g5
  have hSub : byteArrayRead ((commitTx c metas signers t).acctOrEmpty (b.key k)).data off =
      t.mem (b.dataPtr k.val + UInt64.ofNat off) := by
    rw [hRb.data_eq]
    exact byteArrayRead_readByteArray t (b.dataPtr k.val) (b.acct k).data.size off
      (Nat.lt_of_lt_of_le hoff gk)
  have hPre : b.sPre.mem (b.dataPtr k.val + UInt64.ofNat off) = byteArrayRead (b.acct k).data off :=
    (b.slot_info (nd k)).2.2.2.2.2.2.2.2.2 off (Nat.lt_of_lt_of_le hoff gk)
  have hSpK := slot_dataSpan b (nd k) gk
  have h165 : (165 : UInt64).toNat = 165 := rfl
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hP : (b.dataPtr k.val + UInt64.ofNat off).toNat = (b.dataPtr k.val).toNat + off := by
    have := hSpK.2
    exact u64_add_ofNat_toNat_noWrap (by omega)
  have hInK : inSpan (b.dataPtr k.val) 165 (b.dataPtr k.val + UInt64.ofNat off) := by
    unfold inSpan
    rw [hP]
    omega
  have hNotStk : ¬ (b.dataPtr k.val + UInt64.ofNat off).toNat < STACK_MEM_HI.toNat := by
    have := hSpK.1
    omega
  have hNotSelf (h : inSpan (b.dataPtr k.val + 64) 8 (b.dataPtr k.val + UInt64.ofNat off)) : False := by
    unfold inSpan at h
    have := hSpK.2
    rw [hP, u64_add_toNat_noWrap (by omega)] at h
    omega
  have hNotX : ¬ (inSpan (b.dataPtr 3 + 64) 8 (b.dataPtr k.val + UInt64.ofNat off) ∨
      inSpan (b.dataPtr 5 + 64) 8 (b.dataPtr k.val + UInt64.ofNat off)) := by
    rcases hk with rfl | rfl
    · rintro (h3 | h5)
      · exact hNotSelf h3
      · exact not_inSpan_of_spansDisjoint (slot_dataDisj b (by decide : (3 : Fin 7) ≠ 5) (nd 3) (nd 5) g3 g5)
          ((slot_dataSpan b (nd 5) g5).inSpan_sub (by decide) h5) hInK
    · rintro (h3 | h5)
      · exact not_inSpan_of_spansDisjoint (slot_dataDisj b (by decide : (3 : Fin 7) ≠ 5) (nd 3) (nd 5) g3 g5)
          hInK ((slot_dataSpan b (nd 3) g3).inSpan_sub (by decide) h3)
      · exact hNotSelf h5
  have hNot0 : ¬ inSpan (b.dataPtr 0) Dex.size (b.dataPtr k.val + UInt64.ofNat off) := fun h0 => by
    have hne : (0 : Fin 7) ≠ k := by
      rcases hk with rfl | rfl
      · decide
      · decide
    exact not_inSpan_of_spansDisjoint (slot_dataDisj b hne (nd 0) (nd k) g0 gk) hInK h0
  have hNot1 : ¬ inSpan (b.dataPtr 1 + PortfolioHeader.capitalOff) 8
      (b.dataPtr k.val + UInt64.ofNat off) := fun h1 => by
    have hne : (1 : Fin 7) ≠ k := by
      rcases hk with rfl | rfl
      · decide
      · decide
    have hIn1 : inSpan (b.dataPtr 1) portfolioLayout.totalSize (b.dataPtr k.val + UInt64.ofNat off) :=
      (slot_dataSpan b (nd 1) g1).inSpan_sub (by decide) h1
    exact not_inSpan_of_spansDisjoint (slot_dataDisj b hne (nd 1) (nd k) g1 gk) hInK hIn1
  have hE1 : sCpi.mem (b.dataPtr k.val + UInt64.ofNat off) = b.sPre.mem (b.dataPtr k.val + UInt64.ofNat off) :=
    hXferMem (b.dataPtr k.val + UInt64.ofNat off) (not_or.mpr ⟨hNotStk, hNotX⟩)
  have hE2 : s2.mem (b.dataPtr k.val + UInt64.ofNat off) = sCpi.mem (b.dataPtr k.val + UInt64.ofNat off) :=
    hW12 (b.dataPtr k.val + UInt64.ofNat off) (not_or.mpr ⟨hNotStk, hNot0⟩)
  have hE3 : t.mem (b.dataPtr k.val + UInt64.ofNat off) = s2.mem (b.dataPtr k.val + UInt64.ofNat off) :=
    hW23 (b.dataPtr k.val + UInt64.ofNat off) (not_or.mpr ⟨hNotStk, hNot1⟩)
  exact hSub.trans ((hE3.trans (hE2.trans hE1)).trans hPre)

#print axioms deposit_nonAmt_byte_eq

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedDepositByteFrame."

end Percolator.Verify.TypedDepositByteFrame
