import Percolator.Core.Dispatch
import Percolator.Verify.AbstractAuthenticCorePoolFrame
import Percolator.Verify.AbstractRewardDbCpiInv
import LeanSVM.Verify.SplTokenSpecs
import LeanSVM.Verify.PeelFrameAuto
import Percolator.Verify.AbstractRewardOpenKeySafe

/-!
Helper lemmas for compiled Core `handleClaimReward` (`IxOp.claimReward = 21`) and
`CalleeLink` marshaled readbacks (`marshal_slot_fields`, `marshal_owner_byte`, `marshal_dataLen_byte`).
-/
namespace Percolator.Verify.AbstractRewardOpenCoreHelpers

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.CPI
open LeanSVM.Verify.DoStep LeanSVM.Verify.SymExec LeanSVM.Verify.PeelFrameAuto
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.Core Percolator.Core.VaultOps
open Percolator.Verify.AbstractAuthenticCorePoolFrame
open Percolator.Verify.AbstractRewardOpenCpiEq
open Percolator.Verify.AbstractRewardOpenKeySafe

theorem dispatch_claimReward {cs cs' : SvmState} {specs : List SerializedAccSpec}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs 9)
    (hOp : cs.mem (afterAccsPtr ACC_MEM_LO specs + 8) = IxOp.claimReward)
    (hRun : Core.dispatch ACC_MEM_LO cs = .ok () cs') :
    handleClaimReward ACC_MEM_LO cs = .ok () cs' := by
  unfold Core.dispatch at hRun
  svm_symexec hRun
  cases hv.parseIxOnly_valid.symm.trans hparse
  simp only [u64_add_0] at hRun
  have hEq : cs.readU8 (afterAccsPtr ACC_MEM_LO specs + 8) = 21 := hOp
  rw [hEq] at hRun
  simpa [IxOp.initDex, IxOp.createMarket, IxOp.updateOracle, IxOp.initPortfolio,
    IxOp.depositCollateral, IxOp.withdrawCollateral, IxOp.depositInsurance, IxOp.withdrawInsurance,
    IxOp.refreshLeg, IxOp.trade, IxOp.liquidate, IxOp.clearDeadLeg, IxOp.startWindDown,
    IxOp.resolveMarket, IxOp.claimResolved, IxOp.closeAccount, IxOp.claimReward] using hRun

theorem unpack_rewardTransfer {cs s' : SvmState} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) {r}
    (h : RewardTransferAccs.unpack ACC_MEM_LO cs = .ok r s') :
    s' = cs ∧ ∃ _ : 7 ≤ specs.length,
      r = (accPtr ACC_MEM_LO specs 0, accPtr ACC_MEM_LO specs 1, accPtr ACC_MEM_LO specs 2,
        accPtr ACC_MEM_LO specs 3, accPtr ACC_MEM_LO specs 4, accPtr ACC_MEM_LO specs 5,
        accPtr ACC_MEM_LO specs 6, ⟨afterAccsPtr ACC_MEM_LO specs + 8, ixLen⟩,
        afterAccsPtr ACC_MEM_LO specs + 8 + ixLen) ∧
      ∀ k : Fin 7, (specs[k.val]'(by omega)).isDup = false := by
  unfold RewardTransferAccs.unpack unpack7 at h
  obtain ⟨⟨a0, a1, a2, a3, a4, a5, a6, ix, pid⟩, s1, hp, hrest⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, hLen, h0, h1, h2, h3, h4, h5, h6, hix, hpid, hNd⟩ := hv.parseStrict7_ok hp
  obtain ⟨hEq, rfl⟩ := (pure_ok_iff ..).mp hrest
  refine ⟨rfl, hLen, ?_, fun k => by
    match k with
    | ⟨0, _⟩ => exact hNd.1
    | ⟨1, _⟩ => exact hNd.2.1
    | ⟨2, _⟩ => exact hNd.2.2.1
    | ⟨3, _⟩ => exact hNd.2.2.2.1
    | ⟨4, _⟩ => exact hNd.2.2.2.2.1
    | ⟨5, _⟩ => exact hNd.2.2.2.2.2.1
    | ⟨6, _⟩ => exact hNd.2.2.2.2.2.2⟩
  subst hEq h0 h1 h2 h3 h4 h5 h6 hix hpid
  rfl

theorem w64_out {s : SvmState} {p v x : UInt64} (hNW : p.toNat + 8 ≤ 2 ^ 64)
    (hOut : x.toNat < p.toNat ∨ p.toNat + 8 ≤ x.toNat) : (s.writeU64 p v).mem x = s.mem x :=
  mem_writeU64_outside_span s p x v hNW fun hIn => by
    unfold inSpan at hIn
    simp only [UInt64.reduceToNat] at hIn
    omega

theorem w64_out_data {s : SvmState} {p : AccountView} {off v x : UInt64} {sz : Nat}
    (hNW : p.toNat + 88 + sz < 2 ^ 64) (hOff : off.toNat + 8 ≤ sz)
    (hOut : ¬ (p.toNat + 88 ≤ x.toNat ∧ x.toNat < p.toNat + 88 + sz)) :
    (s.writeU64 (AccountView.dataPtr p + off) v).mem x = s.mem x := by
  have hD : (AccountView.dataPtr p).toNat = p.toNat + 88 := add_nat_of 88 (by omega)
  have h1 : (AccountView.dataPtr p).toNat + off.toNat < 2 ^ 64 := by omega
  have hP : (AccountView.dataPtr p + off).toNat = p.toNat + 88 + off.toNat := by
    rw [u64_add_toNat_noWrap h1, hD]
  exact w64_out (by omega) (by omega)

theorem slot_in_bounds {cs : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) {k : Nat} (hk : k < specs.length)
    (hnd : (specs[k]'hk).isDup = false) :
    let p := accPtr ACC_MEM_LO specs k
    ACC_MEM_LO.toNat ≤ p.toNat ∧
    p.toNat + 88 + (specs[k]'hk).dataLen.toNat + 10240 < 2 ^ 64 ∧
    cs.readU64 (p + ABI.accDataLenOffset) = (specs[k]'hk).dataLen ∧
    WireAuto.CpiBufAuto.inAccMem p 88 := by
  have hb := nonDup_slot_bounds hv (k := k) hk hnd
  dsimp only at hb
  have hEq := hb.2.2.1
  rw [hEq] at hb
  have h10240 : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  refine ⟨hb.2.1, by omega, hEq, ⟨by omega, by omega⟩⟩

theorem slot_disj_nat {cs : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) {i j : Nat}
    (hi : i < specs.length) (hj : j < specs.length) (hne : i ≠ j)
    (hni : (specs[i]'hi).isDup = false) (hnj : (specs[j]'hj).isDup = false) :
    (accPtr ACC_MEM_LO specs i).toNat + 88 + (specs[i]'hi).dataLen.toNat + 10240 ≤
      (accPtr ACC_MEM_LO specs j).toNat ∨
    (accPtr ACC_MEM_LO specs j).toNat + 88 + (specs[j]'hj).dataLen.toNat + 10240 ≤
      (accPtr ACC_MEM_LO specs i).toNat := by
  have hbi := nonDup_slot_bounds hv hi hni
  have hbj := nonDup_slot_bounds hv hj hnj
  dsimp only at hbi hbj
  rw [hbi.2.2.1] at hbi
  rw [hbj.2.2.1] at hbj
  have hd := slot_disj_other hv hi hj hne
  have h10240 : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  omega

private theorem not_spl_bounds (src dst : AccountView) (hs : src.toNat + 253 < 2 ^ 64)
    (hd : dst.toNat + 253 < 2 ^ 64) :
    (AccountView.dataPtr src + 64).toNat = src.toNat + 152 ∧
    (AccountView.dataPtr dst + 64).toNat = dst.toNat + 152 ∧
    (src + ABI.accLamportsOffset).toNat = src.toNat + 72 ∧
    (dst + ABI.accLamportsOffset).toNat = dst.toNat + 72 := by
  have hDs : (AccountView.dataPtr src).toNat = src.toNat + 88 := add_nat_of 88 (by omega)
  have hDd : (AccountView.dataPtr dst).toNat = dst.toNat + 88 := add_nat_of 88 (by omega)
  have h1 : (AccountView.dataPtr src).toNat + (64 : UInt64).toNat < 2 ^ 64 := by
    simp only [UInt64.reduceToNat]
    omega
  have h2 : (AccountView.dataPtr dst).toNat + (64 : UInt64).toNat < 2 ^ 64 := by
    simp only [UInt64.reduceToNat]
    omega
  refine ⟨?_, ?_, add_nat_of 72 (by omega), add_nat_of 72 (by omega)⟩
  · rw [u64_add_toNat_noWrap h1, hDs]
    simp only [UInt64.reduceToNat]
  · rw [u64_add_toNat_noWrap h2, hDd]
    simp only [UInt64.reduceToNat]

theorem not_spl_gen {src dst : AccountView} {x : UInt64} (hs : src.toNat + 253 < 2 ^ 64)
    (hd : dst.toNat + 253 < 2 ^ 64)
    (h1 : ¬ (src.toNat + 72 ≤ x.toNat ∧ x.toNat < src.toNat + 80))
    (h2 : ¬ (src.toNat + 152 ≤ x.toNat ∧ x.toNat < src.toNat + 217))
    (h3 : ¬ (dst.toNat + 72 ≤ x.toNat ∧ x.toNat < dst.toNat + 80))
    (h4 : ¬ (dst.toNat + 152 ≤ x.toNat ∧ x.toNat < dst.toNat + 160)) :
    ¬ SplTransferFootprintGen src dst x := by
  have hb := not_spl_bounds src dst hs hd
  rintro (a | b | c | d)
  all_goals
    unfold inSpan at *
    simp only [UInt64.reduceToNat] at *
    omega

theorem not_spl_tight {src dst : AccountView} {x : UInt64} (hs : src.toNat + 253 < 2 ^ 64)
    (hd : dst.toNat + 253 < 2 ^ 64)
    (h1 : ¬ (src.toNat + 72 ≤ x.toNat ∧ x.toNat < src.toNat + 80))
    (h2 : ¬ (src.toNat + 152 ≤ x.toNat ∧ x.toNat < src.toNat + 160))
    (h3 : ¬ (dst.toNat + 72 ≤ x.toNat ∧ x.toNat < dst.toNat + 80))
    (h4 : ¬ (dst.toNat + 152 ≤ x.toNat ∧ x.toNat < dst.toNat + 160)) :
    ¬ SplTransferFootprintTight src dst x := by
  have hb := not_spl_bounds src dst hs hd
  rintro (a | b | c | d)
  all_goals
    unfold inSpan at *
    simp only [UInt64.reduceToNat] at *
    omega

theorem expectedInfos_congr (s1 s2 : SvmState) (p : Ptr) (vs : List AccountView)
    (hMem : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s1.mem x = s2.mem x)
    (hMems : ∀ a ∈ vs, WireAuto.CpiBufAuto.inAccMem a 88) :
    expectedCpiInfosList s1 p vs = expectedCpiInfosList s2 p vs := by
  induction vs generalizing p with
  | nil => rfl
  | cons a rest ih =>
    have ⟨ha1, ha2⟩ := hMems a List.mem_cons_self
    have h1 : (a + ABI.accIsSignerOffset).toNat = a.toNat + 1 := add_nat_of 1 (by omega)
    have h2 : (a + ABI.accIsWritableOffset).toNat = a.toNat + 2 := add_nat_of 2 (by omega)
    have h80 : (a + ABI.accDataLenOffset).toNat = a.toNat + 80 := add_nat_of 80 (by omega)
    have hDl : s1.readU64 (a + ABI.accDataLenOffset) = s2.readU64 (a + ABI.accDataLenOffset) :=
      readU64_eq_of_mem_agree (by omega) fun x hx =>
        hMem x (by
          unfold inSpanNat at hx
          omega)
    have hSig : s1.mem (a + ABI.accIsSignerOffset) = s2.mem (a + ABI.accIsSignerOffset) :=
      hMem _ (by omega)
    have hWrt : s1.mem (a + ABI.accIsWritableOffset) = s2.mem (a + ABI.accIsWritableOffset) :=
      hMem _ (by omega)
    simp only [expectedCpiInfosList, expectedCpiInfo, hDl, hSig, hWrt]
    congr 1
    exact ih (p + 56) fun b hb => hMems b (List.mem_cons_of_mem a hb)

private theorem u64Byte_memReadU64 (m : UInt64 → UInt8) (p : Ptr) (j : Nat) (hj : j < 8) :
    u64Byte (memReadU64 m p) j = m (p + UInt64.ofNat j) := by
  have hMod : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hMod with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold u64Byte memReadU64 memReadU32
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_or,
        UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64, UInt32.toBitVec_or,
        UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32, BitVec.getLsbD_setWidth,
        show UInt64.ofNat 0 = 0 from rfl, show UInt64.ofNat 1 = 1 from rfl,
        show UInt64.ofNat 2 = 2 from rfl, show UInt64.ofNat 3 = 3 from rfl,
        show UInt64.ofNat 4 = 4 from rfl, show UInt64.ofNat 5 = 5 from rfl,
        show UInt64.ofNat 6 = 6 from rfl, show UInt64.ofNat 7 = 7 from rfl,
        u64_add_0, u64_add_assoc, UInt64.reduceAdd]
      simp

private theorem mem_eq_of_memReadU64_eq {m1 m2 : UInt64 → UInt8} {p1 p2 : Ptr}
    (hEq : memReadU64 m1 p1 = memReadU64 m2 p2) {j : Nat} (hj : j < 8) :
    m1 (p1 + UInt64.ofNat j) = m2 (p2 + UInt64.ofNat j) := by
  rw [← u64Byte_memReadU64 m1 p1 j hj, ← u64Byte_memReadU64 m2 p2 j hj, hEq]

private theorem mem_eq_of_memReadPubkey_eq {m1 m2 : UInt64 → UInt8} {p1 p2 : Ptr}
    (hEq : memReadPubkey m1 p1 = memReadPubkey m2 p2) {j : Nat} (hj : j < 32) :
    m1 (p1 + UInt64.ofNat j) = m2 (p2 + UInt64.ofNat j) := by
  have hStep (c : Nat) (hW : memReadU64 m1 (p1 + UInt64.ofNat c) = memReadU64 m2 (p2 + UInt64.ofNat c))
      (hLe : c ≤ j) (hLt : j < c + 8) : m1 (p1 + UInt64.ofNat j) = m2 (p2 + UInt64.ofNat j) := by
    have h := mem_eq_of_memReadU64_eq hW (j := j - c) (by omega)
    rw [u64_add_assoc, ← UInt64.ofNat_add, u64_add_assoc, ← UInt64.ofNat_add,
      show c + (j - c) = j by omega] at h
    exact h
  by_cases h8 : j < 8
  · exact mem_eq_of_memReadU64_eq (congrArg Pubkey.w0 hEq) h8
  · by_cases h16 : j < 16
    · exact hStep 8 (congrArg Pubkey.w1 hEq) (by omega) h16
    · by_cases h24 : j < 24
      · exact hStep 16 (congrArg Pubkey.w2 hEq) (by omega) h24
      · exact hStep 24 (congrArg Pubkey.w3 hEq) (by omega) hj

theorem marshal_slot_fields {coreProgId : Pubkey} {mem : UInt64 → UInt8}
    {inv : CpiInvocation} {cs : SvmState} {resolved : List CpiAccountInfo}
    (hM : marshalCpiCalleeState coreProgId mem inv = some cs)
    (hRes : resolveCpiInfos mem inv = some resolved)
    {k : Nat} (hk : k < resolved.length)
    (hNd : ((cpiCalleeAccSpecs mem inv)[k]'(by rw [cpiCalleeAccSpecs_length hRes]
                                               exact hk)).isDup = false) :
    accOwner cs (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k) =
      memReadPubkey mem (resolved[k]'hk).ownerPtr ∧
    accKey cs (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k) =
      memReadPubkey mem (resolved[k]'hk).keyPtr ∧
    cs.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k + 80) = (resolved[k]'hk).dataLen := by
  have hv := marshalCpiCalleeState_valid_input hM
  have hk' : k < (cpiCalleeAccSpecs mem inv).length := by
    rw [cpiCalleeAccSpecs_length hRes]
    exact hk
  have hSl := hv.slotsValid k hk'
  simp only [ValidAccSlot, hNd, Bool.false_eq_true, ↓reduceIte] at hSl
  have hSpecOf : cpiCalleeAccSpecs mem inv = cpiCalleeAccSpecsOf mem inv resolved := by
    simp [cpiCalleeAccSpecs, hRes]
  have hSpecEq : (cpiCalleeAccSpecs mem inv)[k]'hk' = cpiCalleeAccSpec mem inv (resolved[k]'hk) := by
    simp only [hSpecOf] at hNd ⊢
    exact cpiCalleeAccSpecsOf_nonDup_eq mem inv resolved hk hNd
  refine ⟨?_, ?_, ?_⟩
  · have hOwn := hSl.2.2.2.2.2.1
    rw [hSpecEq] at hOwn
    exact hOwn
  · have hKey := hSl.2.2.2.2.1
    rw [hSpecEq] at hKey
    exact hKey
  · have hDl := hSl.2.2.2.2.2.2.2.1
    rw [hSpecEq] at hDl
    exact hDl

theorem marshal_owner_byte {coreProgId : Pubkey} {mem : UInt64 → UInt8}
    {inv : CpiInvocation} {cs : SvmState} {resolved : List CpiAccountInfo}
    (hM : marshalCpiCalleeState coreProgId mem inv = some cs)
    (hRes : resolveCpiInfos mem inv = some resolved)
    {k : Nat} (hk : k < resolved.length)
    (hNd : ((cpiCalleeAccSpecs mem inv)[k]'(by rw [cpiCalleeAccSpecs_length hRes]
                                               exact hk)).isDup = false)
    {j : Nat} (hj : j < 32) :
    cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k + 40 + UInt64.ofNat j) =
      mem ((resolved[k]'hk).ownerPtr + UInt64.ofNat j) :=
  mem_eq_of_memReadPubkey_eq (marshal_slot_fields hM hRes hk hNd).1 hj

theorem marshal_dataLen_byte {coreProgId : Pubkey} {mem : UInt64 → UInt8}
    {inv : CpiInvocation} {cs : SvmState} {resolved : List CpiAccountInfo}
    (hM : marshalCpiCalleeState coreProgId mem inv = some cs)
    (hRes : resolveCpiInfos mem inv = some resolved)
    {k : Nat} (hk : k < resolved.length)
    (hNd : ((cpiCalleeAccSpecs mem inv)[k]'(by rw [cpiCalleeAccSpecs_length hRes]
                                               exact hk)).isDup = false)
    (hDl : (resolved[k]'hk).dataLen = memReadU64 mem ((resolved[k]'hk).lamportsPtr + 8))
    {j : Nat} (hj : j < 8) :
    cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k + 80 + UInt64.ofNat j) =
      mem ((resolved[k]'hk).lamportsPtr + 8 + UInt64.ofNat j) :=
  mem_eq_of_memReadU64_eq ((marshal_slot_fields hM hRes hk hNd).2.2.trans hDl) hj

end Percolator.Verify.AbstractRewardOpenCoreHelpers

#print axioms Percolator.Verify.AbstractRewardOpenCoreHelpers.dispatch_claimReward
#print axioms Percolator.Verify.AbstractRewardOpenCoreHelpers.marshal_slot_fields
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardOpenCoreHelpers."
