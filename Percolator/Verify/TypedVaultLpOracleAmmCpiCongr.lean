import Percolator.Verify.TypedVaultLpOracleAmmStep1

/-!
Memory-congruence and CPI-guard transport helpers between `sM.mem` and `ammSMFastMem` for Phase 2
(`TypedVaultLpOracleAmmStep2`) of the closed `VaultLpStep.coreOracleAmmFill` witness.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpOracleAmmCpiCongr

open LeanSVM LeanSVM.Verify Percolator Percolator.OracleAdapter Percolator.OracleAmmMatcher
open Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedVaultLpOracleAmmFront Percolator.Verify.TypedVaultLpOracleAmmHandler
open Percolator.Verify.TypedVaultLpWitnessFixture Percolator.Verify.TypedVaultLpOracleAmmFixture
open Percolator.Verify.TypedVaultLpOracleAmmFast Percolator.Verify.TypedVaultLpOracleAmmFastMem
open Percolator.Verify.TypedVaultLpOracleAmmStep1

def ammGoodAddr (x : Ptr) : Prop :=
  STACK_MEM_HI.toNat ≤ x.toNat ∨ inSpanNat 12884901096 48 x ∨ inSpanNat 12884901368 80 x

def ammSlot0 : Ptr := accPtr ACC_MEM_LO ammSpecs 0
def ammDp0 : Ptr := AccountView.dataPtr ammSlot0

theorem memReadU32_congr {m1 m2 : Ptr → UInt8} {p : Ptr}
    (h : ∀ j < 4, m1 (p + UInt64.ofNat j) = m2 (p + UInt64.ofNat j)) :
    memReadU32 m1 p = memReadU32 m2 p := by
  have h0 := h 0 (by decide)
  rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at h0
  unfold memReadU32
  rw [h0, show (1 : UInt64) = UInt64.ofNat 1 from rfl, h 1 (by decide),
    show (2 : UInt64) = UInt64.ofNat 2 from rfl, h 2 (by decide),
    show (3 : UInt64) = UInt64.ofNat 3 from rfl, h 3 (by decide)]

theorem memReadU64_congr {m1 m2 : Ptr → UInt8} {p : Ptr}
    (h : ∀ j < 8, m1 (p + UInt64.ofNat j) = m2 (p + UInt64.ofNat j)) :
    memReadU64 m1 p = memReadU64 m2 p := by
  have hLo : memReadU32 m1 p = memReadU32 m2 p := memReadU32_congr fun j hj => h j (by omega)
  have hHi : memReadU32 m1 (p + 4) = memReadU32 m2 (p + 4) :=
    memReadU32_congr fun j hj => by
      rw [show (4 : UInt64) = UInt64.ofNat 4 from rfl, u64_add_assoc, ← UInt64.ofNat_add]
      exact h (4 + j) (by omega)
  unfold memReadU64
  rw [hLo, hHi]

theorem memReadPubkey_congr {m1 m2 : Ptr → UInt8} {p : Ptr}
    (h : ∀ j < 32, m1 (p + UInt64.ofNat j) = m2 (p + UInt64.ofNat j)) :
    memReadPubkey m1 p = memReadPubkey m2 p := by
  have hW (off : Nat) (ho : off + 8 ≤ 32) :
      memReadU64 m1 (p + UInt64.ofNat off) = memReadU64 m2 (p + UInt64.ofNat off) :=
    memReadU64_congr fun j hj => by
      rw [u64_add_assoc, ← UInt64.ofNat_add]
      exact h (off + j) (by omega)
  unfold memReadPubkey
  have h0 := hW 0 (by decide)
  rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at h0
  rw [h0, show (8 : UInt64) = UInt64.ofNat 8 from rfl, hW 8 (by decide),
    show (16 : UInt64) = UInt64.ofNat 16 from rfl, hW 16 (by decide),
    show (24 : UInt64) = UInt64.ofNat 24 from rfl, hW 24 (by decide)]

theorem memEq32_congr {m1 m2 : Ptr → UInt8} {p q : Ptr}
    (hp : ∀ j < 32, m1 (p + UInt64.ofNat j) = m2 (p + UInt64.ofNat j))
    (hq : ∀ j < 32, m1 (q + UInt64.ofNat j) = m2 (q + UInt64.ofNat j)) :
    memEq32 m1 p q = memEq32 m2 p q := by
  have hW (r : Ptr) (hr : ∀ j < 32, m1 (r + UInt64.ofNat j) = m2 (r + UInt64.ofNat j))
      (off : Nat) (ho : off + 8 ≤ 32) :
      memReadU64 m1 (r + UInt64.ofNat off) = memReadU64 m2 (r + UInt64.ofNat off) :=
    memReadU64_congr fun j hj => by
      rw [u64_add_assoc, ← UInt64.ofNat_add]
      exact hr (off + j) (by omega)
  have p0 := hW p hp 0 (by decide)
  have q0 := hW q hq 0 (by decide)
  rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at p0 q0
  unfold memEq32
  rw [p0, q0, show (8 : UInt64) = UInt64.ofNat 8 from rfl, hW p hp 8 (by decide),
    hW q hq 8 (by decide), show (16 : UInt64) = UInt64.ofNat 16 from rfl,
    hW p hp 16 (by decide), hW q hq 16 (by decide),
    show (24 : UInt64) = UInt64.ofNat 24 from rfl, hW p hp 24 (by decide), hW q hq 24 (by decide)]

theorem hi_good (p : Ptr) (pNat len : Nat) (hE : p.toNat = pNat)
    (hLo : STACK_MEM_HI.toNat ≤ pNat) (hHi : pNat + len < 2 ^ 64) :
    ∀ j < len, ammGoodAddr (p + UInt64.ofNat j) := by
  intro j hj
  left
  rw [UInt64.toNat_add, hE, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem span_good (base : Ptr) (bNat len : Nat) (hE : base.toNat = bNat)
    (hHi : bNat + len < 2 ^ 64) :
    ∀ j < len, inSpanNat base len (base + UInt64.ofNat j) := by
  intro j hj
  unfold inSpanNat
  rw [UInt64.toNat_add, hE, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem decodeCpiMetas_eq {m1 m2 : Ptr → UInt8}
    (h : ∀ x, ammGoodAddr x → m1 x = m2 x) :
    decodeCpiMetas m1 12884901096 3 = decodeCpiMetas m2 12884901096 3 := by
  have hM (off : Nat) (ho : off < 48) :
      m1 (12884901096 + UInt64.ofNat off) = m2 (12884901096 + UInt64.ofNat off) :=
    h _ (Or.inr (Or.inl (span_good 12884901096 12884901096 48 (by decide) (by decide) off ho)))
  have hW (off : Nat) (ho : off + 8 ≤ 48) :
      memReadU64 m1 (12884901096 + UInt64.ofNat off) =
      memReadU64 m2 (12884901096 + UInt64.ofNat off) :=
    memReadU64_congr fun j hj => by
      rw [u64_add_assoc, ← UInt64.ofNat_add]
      exact hM (off + j) (by omega)
  have h0 := hW 0 (by decide)
  rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at h0
  simp only [decodeCpiMetas, u64_add_assoc,
    show (16 : UInt64) + 8 = 24 from rfl, show (16 : UInt64) + 9 = 25 from rfl,
    show (16 : UInt64) + 16 = 32 from rfl, show (32 : UInt64) + 8 = 40 from rfl,
    show (32 : UInt64) + 9 = 41 from rfl]
  rw [h0, show (8 : UInt64) = UInt64.ofNat 8 from rfl, hM 8 (by decide),
    show (9 : UInt64) = UInt64.ofNat 9 from rfl, hM 9 (by decide),
    show (16 : UInt64) = UInt64.ofNat 16 from rfl, hW 16 (by decide),
    show (24 : UInt64) = UInt64.ofNat 24 from rfl, hM 24 (by decide),
    show (25 : UInt64) = UInt64.ofNat 25 from rfl, hM 25 (by decide),
    show (32 : UInt64) = UInt64.ofNat 32 from rfl, hW 32 (by decide),
    show (40 : UInt64) = UInt64.ofNat 40 from rfl, hM 40 (by decide),
    show (41 : UInt64) = UInt64.ofNat 41 from rfl, hM 41 (by decide)]

private theorem cpiSlotByte_congr {m1 m2 : Ptr → UInt8} (spec : SerializedAccSpec)
    (info : CpiAccountInfo) (off : Nat)
    (h : ∀ k < info.dataLen.toNat, m1 (info.dataPtr + UInt64.ofNat k) = m2 (info.dataPtr + UInt64.ofNat k)) :
    cpiSlotByte m1 spec info off = cpiSlotByte m2 spec info off := by
  unfold cpiSlotByte
  refine ite_congr rfl (fun _ => rfl) fun _ =>
    ite_congr rfl (fun _ => rfl) fun _ => ite_congr rfl (fun _ => rfl) fun _ =>
    ite_congr rfl (fun _ => rfl) fun _ => ite_congr rfl (fun _ => rfl) fun _ =>
    ite_congr rfl (fun _ => rfl) fun _ => ite_congr rfl (fun _ => rfl) fun _ =>
    ite_congr rfl (fun _ => rfl) fun _ => ite_congr rfl (fun _ => rfl) fun _ =>
    ite_congr rfl (fun _ => rfl) fun h88 =>
    ite_congr rfl (fun hIn => h (off - 88) (by omega)) fun _ => rfl

theorem readCpiAccsMem_congr {m1 m2 : Ptr → UInt8}
    (h : ∀ x, ammGoodAddr x → m1 x = m2 x) (r : Nat) :
    readCpiAccsMem m1 r (ammResolved.zip ammSpecs) =
    readCpiAccsMem m2 r (ammResolved.zip ammSpecs) := by
  unfold ammResolved ammSpecs
  simp only [List.zip_cons_cons, List.zip_nil_right, readCpiAccsMem]
  split
  · exact cpiSlotByte_congr _ ammInfo0 _ fun k hk =>
      h _ (hi_good ammInfo0.dataPtr 17179923048 1856 (by decide) (by decide) (by decide) k hk)
  · split
    · exact cpiSlotByte_congr _ ammInfo1 _ fun k hk =>
        h _ (hi_good ammInfo1.dataPtr 17179946040 136 (by decide) (by decide) (by decide) k hk)
    · split
      · exact cpiSlotByte_congr _ ammInfo2 _ fun k hk =>
          h _ (hi_good ammInfo2.dataPtr 17179901400 976 (by decide) (by decide) (by decide) k hk)
      · rfl

theorem ammCalleeState_congr {sM : SvmState} (hF : FrontFacts sM)
    (hMem : ∀ x, ammGoodAddr x → sM.mem x = ammSMFastMem x) :
    ammCalleeState sM.mem (smInv sM) = ammCalleeState ammSMFastMem ammInv := by
  obtain ⟨_, _, hTx, _, _, _, _, _, _, _, _, hDp, hDl, _, _, _, _, _⟩ := hF
  have hTxI : (smInv sM).txDataAllocated = 0 := hTx
  have hTot : totalAccsBytes ammSpecs = 33976 := by decide
  have hCal : fastCalleeMem sampleMatcherProgId sM.mem (smInv sM).dataPtr (smInv sM).dataLen
      (ammResolved.zip ammSpecs) ammSpecs.length (totalAccsBytes ammSpecs) (smInv sM).dataLen.toNat =
      fastCalleeMem sampleMatcherProgId ammSMFastMem ammInv.dataPtr ammInv.dataLen
      (ammResolved.zip ammSpecs) ammSpecs.length (totalAccsBytes ammSpecs) ammInv.dataLen.toNat := by
    funext addr
    unfold fastCalleeMem
    rw [hDp, hDl, show ammInv.dataPtr = 12884901368 from rfl,
      show ammInv.dataLen = 80 from rfl, show (80 : UInt64).toNat = 80 from rfl, hTot]
    refine ite_congr rfl (fun _ => rfl) fun _ => ?_
    dsimp only
    generalize addr.toNat - ACC_MEM_LO.toNat = r
    refine ite_congr rfl (fun _ => rfl) fun _ =>
      ite_congr rfl (fun _ => readCpiAccsMem_congr hMem _) fun _ =>
      ite_congr rfl (fun _ => rfl) fun hGe =>
      ite_congr rfl (fun hLt => hMem _ (Or.inr (Or.inr
        (span_good 12884901368 12884901368 80 (by decide) (by decide) _ (by omega)))))
        fun _ => rfl
  unfold ammCalleeState
  rw [hCal, hTxI]
  rfl

theorem cpiCalleeAccSpec_congr {m1 m2 : Ptr → UInt8} {inv1 inv2 : CpiInvocation}
    {info : CpiAccountInfo}
    (hM : ∀ x, ammGoodAddr x → m1 x = m2 x)
    (hSg : cpiMetaAllowsSign m1 inv1 info = cpiMetaAllowsSign m2 inv2 info)
    (hWr : cpiMetaAllowsWrite m1 inv1 info = cpiMetaAllowsWrite m2 inv2 info)
    (hK : ∀ j < 32, ammGoodAddr (info.keyPtr + UInt64.ofNat j))
    (hO : ∀ j < 32, ammGoodAddr (info.ownerPtr + UInt64.ofNat j))
    (hL : ∀ j < 8, ammGoodAddr (info.lamportsPtr + UInt64.ofNat j))
    (hS0 : ammGoodAddr (info.keyPtr - ABI.accKeyOffset))
    (hSe : ammGoodAddr (info.keyPtr - ABI.accKeyOffset + ABI.accIsExecutableOffset)) :
    cpiCalleeAccSpec m1 inv1 info = cpiCalleeAccSpec m2 inv2 info := by
  unfold cpiCalleeAccSpec
  dsimp only
  rw [hSg, hWr, hM _ hS0, hM _ hSe,
    memReadPubkey_congr (fun j hj => hM _ (hK j hj)),
    memReadPubkey_congr (fun j hj => hM _ (hO j hj)),
    memReadU64_congr (fun j hj => hM _ (hL j hj))]

theorem prop_data_read {tQMem curMem : Ptr → UInt8} (off : Nat) (hOff : off < 32) :
    let propMem := fun x =>
      if decide (inSpanNat ammInfo0.dataPtr
          (ammInfo0.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) x) then
        fastCommitOneAccount 1000000 tQMem ammSlot0 ammInfo0 curMem x
      else curMem x
    (if ammWin0.contains (ammF.mcData + UInt64.ofNat off) then
      propMem (ammF.mcData + UInt64.ofNat off) else curMem (ammF.mcData + UInt64.ofNat off)) =
    tQMem (ammDp0 + UInt64.ofNat off) := by
  dsimp only
  have hXEq : (ammF.mcData + UInt64.ofNat off).toNat = 17179923048 + off := by
    rw [UInt64.toNat_add, show ammF.mcData.toNat = 17179923048 from rfl, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 17179923048 + off < 2 ^ 64 by omega)]
  have hLe : (17179923048 : UInt64) ≤ ammF.mcData + UInt64.ofNat off :=
    UInt64.le_iff_toNat_le.mpr (by
      rw [hXEq]
      change 17179923048 ≤ 17179923048 + off
      omega)
  have hWin : ammWin0.contains (ammF.mcData + UInt64.ofNat off) = true := by
    unfold CpiWriteWindow.contains ammWin0
    have hOffToNat : (UInt64.ofNat off).toNat = off := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hSub : ammF.mcData + UInt64.ofNat off - 17179923048 = UInt64.ofNat off :=
      UInt64.toNat_inj.mp (by
        rw [UInt64.toNat_sub_of_le (ammF.mcData + UInt64.ofNat off) 17179923048 hLe, hXEq,
          show (17179923048 : UInt64).toNat = 17179923048 from rfl, hOffToNat]
        omega)
    have hLt : decide (UInt64.ofNat off < (1856 : UInt64)) = true :=
      decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (by
        rw [hOffToNat, show (1856 : UInt64).toNat = 1856 from rfl]
        omega))
    simp only [hSub, hLt, Bool.or_true, Bool.true_and]
  have hIn : inSpanNat ammInfo0.dataPtr (ammInfo0.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat)
      (ammF.mcData + UInt64.ofNat off) := by
    unfold inSpanNat
    rw [hXEq]
    change 17179923048 ≤ 17179923048 + off ∧ 17179923048 + off < 17179923048 + (1856 + 10240)
    omega
  simp only [hWin, decide_eq_true hIn, ↓reduceIte]
  unfold fastCommitOneAccount
  have hLamOk : decide (ammInfo0.lamportsPtr.toNat + 8 ≤ 2 ^ 64) = true := by decide
  simp only [hLamOk, ↓reduceIte]
  have hDisj : ¬ inSpan ammInfo0.lamportsPtr 8 (ammF.mcData + UInt64.ofNat off) := by
    unfold inSpan
    rw [hXEq]
    change ¬ (17179923032 ≤ 17179923048 + off ∧ 17179923048 + off < 17179923032 + 8)
    omega
  rw [memWriteU64_outside _ _ _ _ (by decide) hDisj]
  unfold memPatchRange
  have hInD : ammInfo0.dataPtr.toNat ≤ (ammF.mcData + UInt64.ofNat off).toNat ∧
      (ammF.mcData + UInt64.ofNat off).toNat < ammInfo0.dataPtr.toNat + ammInfo0.dataLen.toNat := by
    rw [hXEq]
    change 17179923048 ≤ 17179923048 + off ∧ 17179923048 + off < 17179923048 + 1856
    omega
  simp only [hInD]
  have hSubNat : (ammF.mcData + UInt64.ofNat off).toNat - ammInfo0.dataPtr.toNat = off := by
    rw [hXEq]
    change 17179923048 + off - 17179923048 = off
    omega
  rw [hSubNat]
  rfl

theorem ammMetas_dec :
    decodeCpiMetas ammSMFastMem 12884901096 3 =
      [{ pubkeyPtr := 17179922968, isWritable := true, isSigner := false },
       { pubkeyPtr := 17179945960, isWritable := false, isSigner := false },
       { pubkeyPtr := 17179901320, isWritable := false, isSigner := false }] := by
  have h : (decodeCpiMetas ammSMFastMem 12884901096 3).map
      (fun m => (m.pubkeyPtr, m.isWritable, m.isSigner)) =
      [(17179922968, true, false), (17179945960, false, false), (17179901320, false, false)] := by
    decide +kernel
  simp only [decodeCpiMetas, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq,
    and_true] at h ⊢
  rcases h with ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, ⟨h7, h8, h9⟩⟩
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]
  exact ⟨rfl, rfl, rfl⟩

theorem out_ctx_data (p : Ptr) (pNat : Nat) (hE : p.toNat = pNat)
    (hOut : pNat + 8 ≤ 17179923048) (j : Nat) (hj : j < 8) :
    ¬ inSpanNat ammInfo0.dataPtr (ammInfo0.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat)
      (p + UInt64.ofNat j) := by
  unfold inSpanNat ammInfo0
  rw [UInt64.toNat_add, hE, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  change ¬ (17179923048 ≤ pNat + j ∧ pNat + j < 17179923048 + (1856 + 10240))
  omega

#print axioms ammCalleeState_congr
#print axioms prop_data_read

end Percolator.Verify.TypedVaultLpOracleAmmCpiCongr

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpOracleAmmCpiCongr."
