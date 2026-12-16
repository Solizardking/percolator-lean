import Percolator.Verify.TypedDepositChain
import LeanSVM.Verify.Hygiene

/-!
# Helpers for Constructive Op 8 (`DepositInsurance`) (Issue #158)

Provides `depInsIxOf`, `depIns_exec_abstract`, and `depIns_cpi_and_post`.
-/

namespace Percolator.Verify.AbstractResolveDebtWitnessDepInsA

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.ChainLiveness
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractWindDownAndLiveness Percolator.Verify.TypedOutageExit
open Percolator.Verify.TypedDepositStep Percolator.Verify.TypedDepositByteFrame

def depInsIxOf (amount : UInt64) : ByteArray :=
  ⟨([IxOp.depositInsurance] ++ u64ToLeBytes amount).toArray⟩

@[simp] theorem depInsIxOf_size (amount : UInt64) : (depInsIxOf amount).size = 9 := rfl

@[simp] theorem depInsIxOf_op (amount : UInt64) :
    byteArrayRead (depInsIxOf amount) 0 = IxOp.depositInsurance := rfl

@[simp] theorem depInsIxOf_amount (amount : UInt64) :
    byteArrayReadU64 (depInsIxOf amount) 1 = amount :=
  withdrawIx_amount amount

theorem depIns_exec_abstract {input : Ptr} {s sCpi s1 s2 t : SvmState}
    {dex mkt dep src mint vlt tok prog : Ptr} {ix : LeanSVM.ByteSlice}
    {st : UInt8} {amount : UInt64} {dec : UInt8} {r1 r2 r3 : UInt64}
    (hUnp : Core.VaultOps.VaultTransferAccs.unpack input s =
      .ok (dex, mkt, dep, src, mint, vlt, tok, ix, prog) s)
    (hLen : ix.len ≥ 9)
    (hSig : AccountView.requireSigner dep Err.missingRequiredSignature s = .ok () s)
    (hW0 : AccountView.requireWritable dex Err.invalidAccountData s = .ok () s)
    (hW1 : AccountView.requireWritable mkt Err.invalidAccountData s = .ok () s)
    (hW3 : AccountView.requireWritable src Err.invalidAccountData s = .ok () s)
    (hW5 : AccountView.requireWritable vlt Err.invalidAccountData s = .ok () s)
    (hOm0 : checkOwnedMagic dex prog Dex.size MAGIC_DEX PErr.invalidMagic s = .ok () s)
    (hOm1 : checkOwnedMagic mkt prog Market.size MAGIC_MARKET PErr.invalidMagic s = .ok () s)
    (hDex : requireKeyEq (AccountView.keyPtr dex) (Market.ptr_dex (AccountView.dataPtr mkt))
      PErr.dexMismatch s = .ok () s)
    (hVlt : checkDexVaultAndMint (AccountView.dataPtr dex) mint vlt tok s = .ok () s)
    (hNe : requireKeyNe (AccountView.keyPtr src) (AccountView.keyPtr vlt) PErr.aliasedAccounts s = .ok () s)
    (hSt : Market.get_status (AccountView.dataPtr mkt) s = .ok st s)
    (hStOk : (st == STATUS_ACTIVE || st == STATUS_WINDDOWN) = true)
    (hAmt : loadU64 ix.ptr 1 s = .ok amount s)
    (hPos : amount > 0)
    (hDec : Dex.get_decimals (AccountView.dataPtr dex) s = .ok dec s)
    (hXfer : CPI.tokenTransferChecked tok src mint vlt dep amount dec s = .ok () sCpi)
    (h1 : Market.add_insurance (AccountView.dataPtr mkt) amount Err.arithmeticOverflow sCpi = .ok r1 s1)
    (h2 : Dex.add_totalInsurance (AccountView.dataPtr dex) amount Err.arithmeticOverflow s1 = .ok r2 s2)
    (h3 : Dex.add_vaultBalance (AccountView.dataPtr dex) amount Err.arithmeticOverflow s2 = .ok r3 t) :
    Core.VaultOps.handleDepositInsurance input s = .ok () t := by
  have hReqLen : SolanaM.require (ix.len >= 9) Err.invalidInstructionData s = .ok () s :=
    (require_ok_iff ..).mpr ⟨decide_eq_true hLen, rfl⟩
  have hReqSt : SolanaM.require (st == STATUS_ACTIVE || st == STATUS_WINDDOWN) PErr.invalidStatus s = .ok () s :=
    (require_ok_iff ..).mpr ⟨hStOk, rfl⟩
  have hReqPos : SolanaM.require (amount > 0) PErr.invalidParams s = .ok () s :=
    (require_ok_iff ..).mpr ⟨decide_eq_true hPos, rfl⟩
  unfold Core.VaultOps.handleDepositInsurance
  simp only [Bind.bind, SolanaM.bind, hUnp, hReqLen, hSig, hW0, hW1, hW3, hW5, hOm0, hOm1,
    hDex, hVlt, hNe, hSt, hReqSt, hAmt, hReqPos, hDec, hXfer, h1, h2, h3]
  rfl

theorem depIns_post_cpi {s : SvmState} {dData mData : Ptr} {amount : UInt64}
    {D : Dex} {M : Market} (dSpan : SpanValid dData Dex.size) (mSpan : SpanValid mData Market.size)
    (hDisj : spansDisjoint dData Dex.size mData Market.size)
    (hD : Dex.read s dData = D) (hM : Market.read s mData = M)
    (insFit : M.insurance.toNat + amount.toNat < 2 ^ 64)
    (tiFit : D.totalInsurance.toNat + amount.toNat < 2 ^ 64)
    (vbFit : D.vaultBalance.toNat + amount.toNat < 2 ^ 64) :
    ∃ s1 s2 t,
      Market.add_insurance mData amount Err.arithmeticOverflow s = .ok (M.insurance + amount) s1 ∧
      Dex.add_totalInsurance dData amount Err.arithmeticOverflow s1 = .ok (D.totalInsurance + amount) s2 ∧
      Dex.add_vaultBalance dData amount Err.arithmeticOverflow s2 = .ok (D.vaultBalance + amount) t ∧
      MemStackOr s s1 (inSpan (mData + Market.insuranceOff) 8) ∧
      MemStackOr s1 t (inSpan dData Dex.size) ∧
      Market.read t mData = { M with insurance := M.insurance + amount } ∧
      Dex.read t dData = { D with
        totalInsurance := D.totalInsurance + amount, vaultBalance := D.vaultBalance + amount } := by
  obtain ⟨_, s1, h1⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := mData)
    (off := Market.insuranceOff) (delta := amount) (s := s) (by
      rw [show s.readU64 (mData + Market.insuranceOff) = (Market.read s mData).insurance from rfl, hM]
      exact insFit)
  obtain ⟨rd1, -, -, -, w1⟩ := Market.read_after_add_insurance _ _ _ _ _ mSpan h1
  have hW1m : MemStackOr s s1 (inSpan (mData + Market.insuranceOff) 8) :=
    MemStackOr.weaken (fun _ ⟨_, hg, hx⟩ => by
      cases List.mem_singleton.mp hg
      exact hx) w1
  have hD1 : Dex.read s1 dData = D :=
    (Dex.read_eq_of_memStackOr dSpan hW1m fun x hx hin =>
      not_inSpan_of_spansDisjoint hDisj
        (mSpan.inSpan_sub (off := Market.insuranceOff) (w := 8) (by decide) hin) hx).trans hD
  obtain ⟨_, s2, h2⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := dData)
    (off := Dex.totalInsuranceOff) (delta := amount) (s := s1) (by
      rw [show s1.readU64 (dData + Dex.totalInsuranceOff) = (Dex.read s1 dData).totalInsurance from rfl, hD1]
      exact tiFit)
  obtain ⟨rd2, -, -, -, w2⟩ := Dex.read_after_add_totalInsurance _ _ _ _ _ dSpan h2
  have dSf {sa sb : SvmState} {off wd : UInt64} (fit : off.toNat + wd.toNat ≤ Dex.size.toNat)
      (hw' : StructMemWrites dData [⟨off, wd⟩] sa sb) : MemStackOr sa sb (inSpan dData Dex.size) :=
    MemStackOr.weaken (fun _ ⟨_, hg, hx⟩ => by
      cases List.mem_singleton.mp hg
      exact dSpan.inSpan_sub fit hx) hw'
  have hVb2 : (Dex.read s2 dData).vaultBalance = D.vaultBalance := by rw [rd2, hD1]
  obtain ⟨_, t, h3⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := dData)
    (off := Dex.vaultBalanceOff) (delta := amount) (s := s2) (by
      rw [show s2.readU64 (dData + Dex.vaultBalanceOff) = (Dex.read s2 dData).vaultBalance from rfl, hVb2]
      exact vbFit)
  obtain ⟨rd3, -, -, -, w3⟩ := Dex.read_after_add_vaultBalance _ _ _ _ _ dSpan h3
  have hW1t : MemStackOr s1 t (inSpan dData Dex.size) := (dSf (by decide) w2).trans_same (dSf (by decide) w3)
  have hMt : Market.read t mData = { M with insurance := M.insurance + amount } := by
    rw [Market.read_eq_of_memStackOr mSpan hW1t fun x hx hin =>
      not_inSpan_of_spansDisjoint hDisj hx hin, rd1, hM]
  have hDt' : Dex.read t dData = { D with
      totalInsurance := D.totalInsurance + amount, vaultBalance := D.vaultBalance + amount } := by
    rw [rd3, rd2, hD1]
  have h1' : Market.add_insurance mData amount Err.arithmeticOverflow s = .ok (M.insurance + amount) s1 := by
    have hv := ((addU64AtErr_ok_iff ..).mp h1).2.1
    rw [show s.readU64 (mData + Market.insuranceOff) = M.insurance from congrArg Market.insurance hM] at hv
    exact hv ▸ h1
  have h2' : Dex.add_totalInsurance dData amount Err.arithmeticOverflow s1 = .ok (D.totalInsurance + amount) s2 := by
    have hv := ((addU64AtErr_ok_iff ..).mp h2).2.1
    rw [show s1.readU64 (dData + Dex.totalInsuranceOff) = D.totalInsurance from congrArg Dex.totalInsurance hD1] at hv
    exact hv ▸ h2
  have h3' : Dex.add_vaultBalance dData amount Err.arithmeticOverflow s2 = .ok (D.vaultBalance + amount) t := by
    have hv := ((addU64AtErr_ok_iff ..).mp h3).2.1
    rw [show s2.readU64 (dData + Dex.vaultBalanceOff) = D.vaultBalance from hVb2] at hv
    exact hv ▸ h3
  exact ⟨s1, s2, t, h1', h2', h3', hW1m, hW1t, hMt, hDt'⟩

theorem depIns_cpi_and_post {s : SvmState} {p0 p1 p2 p3 p4 p5 p6 : Ptr}
    {amount : UInt64} {D : Dex} {M : Market}
    (dSpan : SpanValid (AccountView.dataPtr p0) Dex.size)
    (mSpan : SpanValid (AccountView.dataPtr p1) Market.size)
    (s3Span : SpanValid (AccountView.dataPtr p3) 165)
    (s5Span : SpanValid (AccountView.dataPtr p5) 165)
    (hDisj01 : spansDisjoint (AccountView.dataPtr p0) Dex.size (AccountView.dataPtr p1) Market.size)
    (hDisj03 : spansDisjoint (AccountView.dataPtr p0) Dex.size (AccountView.dataPtr p3) 165)
    (hDisj05 : spansDisjoint (AccountView.dataPtr p0) Dex.size (AccountView.dataPtr p5) 165)
    (hDisj13 : spansDisjoint (AccountView.dataPtr p1) Market.size (AccountView.dataPtr p3) 165)
    (hDisj15 : spansDisjoint (AccountView.dataPtr p1) Market.size (AccountView.dataPtr p5) 165)
    (hD0 : Dex.read s (AccountView.dataPtr p0) = D) (hM0 : Market.read s (AccountView.dataPtr p1) = M)
    (hSp : s.stackSp = 0x300000000) (hCallerSig : SplTokenSpecs.accCallerSigner s p2 = true)
    (hXfer : TransferInputs s p6 p3 p4 p5 p2 amount D.decimals)
    (insFit : M.insurance.toNat + amount.toNat < 2 ^ 64)
    (tiFit : D.totalInsurance.toNat + amount.toNat < 2 ^ 64)
    (vbFit : D.vaultBalance.toNat + amount.toNat < 2 ^ 64) :
    ∃ sCpi s1 s2 t,
      CPI.tokenTransferChecked p6 p3 p4 p5 p2 amount D.decimals s = .ok () sCpi ∧
      Market.add_insurance (AccountView.dataPtr p1) amount Err.arithmeticOverflow sCpi =
        .ok (M.insurance + amount) s1 ∧
      Dex.add_totalInsurance (AccountView.dataPtr p0) amount Err.arithmeticOverflow s1 =
        .ok (D.totalInsurance + amount) s2 ∧
      Dex.add_vaultBalance (AccountView.dataPtr p0) amount Err.arithmeticOverflow s2 =
        .ok (D.vaultBalance + amount) t ∧
      MemStackOr s sCpi (transferBalanceWrites p3 p5) ∧
      MemStackOr sCpi s1 (inSpan (AccountView.dataPtr p1 + Market.insuranceOff) 8) ∧
      MemStackOr s1 t (inSpan (AccountView.dataPtr p0) Dex.size) ∧
      Dex.read t (AccountView.dataPtr p0) =
        { D with totalInsurance := D.totalInsurance + amount, vaultBalance := D.vaultBalance + amount } ∧
      Market.read t (AccountView.dataPtr p1) = { M with insurance := M.insurance + amount } ∧
      splBalance t p3 = splBalance s p3 - amount ∧ splBalance t p5 = splBalance s p5 + amount := by
  obtain ⟨⟨⟩, sCpi, hXferExec, hSrcOut, hVltOut⟩ :=
    tokenTransferChecked_succeeds hXfer ⟨hSp ▸ by decide, hSp ▸ by decide⟩ hCallerSig
  have hAvoid0 (x : Ptr) (hx : inSpan (AccountView.dataPtr p0) Dex.size x) :
      ¬ transferBalanceWrites p3 p5 x := fun hbw =>
    hbw.elim (fun h3 => not_inSpan_of_spansDisjoint hDisj03 (s3Span.inSpan_sub (by decide) h3) hx)
      (fun h5 => not_inSpan_of_spansDisjoint hDisj05 (s5Span.inSpan_sub (by decide) h5) hx)
  have hAvoid1 (x : Ptr) (hx : inSpan (AccountView.dataPtr p1) Market.size x) :
      ¬ transferBalanceWrites p3 p5 x := fun hbw =>
    hbw.elim (fun h3 => not_inSpan_of_spansDisjoint hDisj13 (s3Span.inSpan_sub (by decide) h3) hx)
      (fun h5 => not_inSpan_of_spansDisjoint hDisj15 (s5Span.inSpan_sub (by decide) h5) hx)
  have hD_cpi : Dex.read sCpi (AccountView.dataPtr p0) = D :=
    (Dex.read_eq_of_memStackOr dSpan hXferExec.mem hAvoid0).trans hD0
  have hM_cpi : Market.read sCpi (AccountView.dataPtr p1) = M :=
    (Market.read_eq_of_memStackOr mSpan hXferExec.mem hAvoid1).trans hM0
  obtain ⟨s1, s2, t, h1, h2, h3, hW1, hW2, hMt, hDt⟩ :=
    depIns_post_cpi dSpan mSpan hDisj01 hD_cpi hM_cpi insFit tiFit vbFit
  have hW_post : MemStackOr sCpi t
      (fun x => inSpan (AccountView.dataPtr p0) Dex.size x ∨ inSpan (AccountView.dataPtr p1) Market.size x) :=
    (hW1.weaken fun _ hx => Or.inr (mSpan.inSpan_sub (by decide) hx)).trans_same
      (hW2.weaken fun _ => Or.inl)
  have hSrcT : splBalance t p3 = splBalance sCpi p3 :=
    hW_post.readU64_outside s3Span (off := 64) (by decide) fun _ hx hor =>
      hor.elim (not_inSpan_of_spansDisjoint hDisj03 (s3Span.inSpan_sub (by decide) hx))
        (not_inSpan_of_spansDisjoint hDisj13 (s3Span.inSpan_sub (by decide) hx))
  have hVltT : splBalance t p5 = splBalance sCpi p5 :=
    hW_post.readU64_outside s5Span (off := 64) (by decide) fun _ hx hor =>
      hor.elim (not_inSpan_of_spansDisjoint hDisj05 (s5Span.inSpan_sub (by decide) hx))
        (not_inSpan_of_spansDisjoint hDisj15 (s5Span.inSpan_sub (by decide) hx))
  exact ⟨sCpi, s1, s2, t, hXferExec.run, h1, h2, h3, hXferExec.mem, hW1, hW2, hDt, hMt,
    hSrcT.trans hSrcOut, hVltT.trans hVltOut⟩

theorem depIns_transfer_inputs {c : Chain}
    {pid dexKey mktKey depKey srcKey mintKey vaultKey tokKey : Pubkey}
    {d src mnt vlt : ChainAcct} {amount : UInt64}
    (b : TxSlotBundle c (depositMetas dexKey mktKey depKey srcKey mintKey vaultKey tokKey)
      [depKey] (depInsIxOf amount) pid 7)
    (nd : ∀ i : Fin 7, b.nonDup i = true)
    (hsrc : c.accts srcKey = some src) (hmnt : c.accts mintKey = some mnt)
    (hvlt : c.accts vaultKey = some vlt)
    (spl : DepositSplFacts dexKey mintKey vaultKey tokKey depKey d src mnt vlt amount)
    (hCallerW : ∀ i ∈ ([3, 5] : List (Fin 7)), SplTokenSpecs.accCallerWritable b.sPre (b.slotPtr i) = true) :
    TransferInputs b.sPre (b.slotPtr 6) (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5)
      (b.slotPtr 2) amount (Dex.readBytes d.data).decimals := by
  have sb (i : Fin 7) := slot_basic b (nd i)
  have a3 := slot_acct b (i := 3) hsrc
  have a4 := slot_acct b (i := 4) hmnt
  have a5 := slot_acct b (i := 5) hvlt
  have g3 : (165 : Nat) ≤ (b.acct 3).data.size := a3 ▸ Nat.le_of_eq spl.splSz.2.2.symm
  have g5 : (165 : Nat) ≤ (b.acct 5).data.size := a5 ▸ Nat.le_of_eq spl.splSz.1.symm
  have hDisj35 : spansDisjoint (b.slotPtr 3) 253 (b.slotPtr 5) 253 :=
    slot_disj88 b (by decide : (3 : Fin 7) ≠ 5) (nd 3) (nd 5) (szi := 165) (szj := 165) g3 g5
  have hBal35 : spansDisjoint (b.dataPtr 3 + 64) 8 (b.dataPtr 5 + 64) 8 :=
    data_field_disj b (by decide : (3 : Fin 7) ≠ 5) (nd 3) (nd 5)
      (by
        change 64 + 8 ≤ _
        omega)
      (by
        change 64 + 8 ≤ _
        omega)
  have mkAcc (i : Fin 7) (w : Nat) (hw : w ≤ 88 + (b.acct i).data.size) :
      inAccMem (b.slotPtr i) w := ⟨(sb i).1, Nat.lt_of_le_of_lt (by omega) (sb i).2.1⟩
  have hNeKey (i j : Fin 7) (hij : i ≠ j) : accKey b.sPre (b.slotPtr i) ≠ accKey b.sPre (b.slotPtr j) :=
    fun eq => b.key_ne hij (nd i) (nd j) ((sb i).2.2.2.1.symm.trans (eq.trans (sb j).2.2.2.1))
  refine ⟨rfl, show (0 : UInt64) ≤ MAX_TX_DATA_ALLOC by decide,
    mkAcc 6 88 (by omega), mkAcc 3 253 (by omega),
    mkAcc 4 170 (by
      rw [a4, spl.splSz.2.1]
      decide), mkAcc 5 253 (by omega), mkAcc 2 88 (by omega),
    (sb 6).2.2.2.1.trans spl.tokId,
    (sb 3).2.2.2.2.1.trans (a3 ▸ spl.splOwn.2.2), (sb 4).2.2.2.2.1.trans (a4 ▸ spl.splOwn.2.1),
    (sb 5).2.2.2.2.1.trans (a5 ▸ spl.splOwn.1),
    (sb 3).2.2.2.2.2.1.trans (congrArg _ (a3 ▸ spl.splSz.2.2)),
    (sb 4).2.2.2.2.2.1.trans (congrArg _ (a4 ▸ spl.splSz.2.1)),
    (sb 5).2.2.2.2.2.1.trans (congrArg _ (a5 ▸ spl.splSz.1)),
    hCallerW 3 (by decide), hCallerW 5 (by decide),
    (slot_rd8 b (nd 4) hmnt 45 (spl.splSz.2.1 ▸ by decide)).trans spl.mintInit,
    (slot_rd8 b (nd 4) hmnt 44 (spl.splSz.2.1 ▸ by decide)).trans spl.mintDec,
    (slot_rd8 b (nd 3) hsrc 108 (spl.splSz.2.2 ▸ by decide)).trans spl.srcSt,
    (slot_rd8 b (nd 5) hvlt 108 (spl.splSz.1 ▸ by decide)).trans spl.vaultSt,
    (u64_add_0 _ ▸ slot_rdPk b (nd 3) hsrc 0 (spl.splSz.2.2 ▸ by decide)).trans
      (spl.srcMint.trans (sb 4).2.2.2.1.symm),
    (u64_add_0 _ ▸ slot_rdPk b (nd 5) hvlt 0 (spl.splSz.1 ▸ by decide)).trans
      (spl.vaultMint.trans (sb 4).2.2.2.1.symm),
    (slot_rd32 b (nd 3) hsrc 109 (spl.splSz.2.2 ▸ by decide)).trans spl.srcNN,
    (slot_rd32 b (nd 5) hvlt 109 (spl.splSz.1 ▸ by decide)).trans spl.vaultNN,
    (slot_rdPk b (nd 3) hsrc 32 (spl.splSz.2.2 ▸ by decide)).trans (spl.srcAuth.trans (sb 2).2.2.2.1.symm),
    ?_, hNeKey 3 5 (by decide), ?_, hBal35, hDisj35,
    (slot_splAmt b (nd 3) hsrc (spl.splSz.2.2 ▸ by decide)) ▸ spl.srcBal,
    (slot_splAmt b (nd 5) hvlt (spl.splSz.1 ▸ by decide)) ▸ spl.vaultNoOv,
    (fun h => by cases h),
    (show ¬ ([] : List (List UInt8)).contains (pubkeyToBytes splTokenProgId) by simp), ?_⟩
  · rcases spl.srcNoDel with h72 | h76
    · exact Or.inl ((slot_rd32 b (nd 3) hsrc 72 (spl.splSz.2.2 ▸ by decide)).symm ▸ h72)
    · exact Or.inr fun eq => h76 ((slot_rdPk b (nd 3) hsrc 76 (spl.splSz.2.2 ▸ by decide)).symm.trans
        (eq.trans (sb 2).2.2.2.1))
  · have hMem (x : Ptr) (hx : x ∈ [b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, b.slotPtr 2]) :
        ∃ i : Fin 7, x = b.slotPtr i := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨2, rfl⟩
    intro x hx y hy eq
    obtain ⟨i, rfl⟩ := hMem x hx
    obtain ⟨j, rfl⟩ := hMem y hy
    by_cases hij : i = j
    · subst hij
      rfl
    · exact absurd eq (hNeKey i j hij)
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact Percolator.Verify.AbstractWindDownTrace.op7_callerAccount b (i := 3) (nd 3)
    · exact Percolator.Verify.AbstractWindDownTrace.op7_callerAccount b (i := 4) (nd 4)
    · exact Percolator.Verify.AbstractWindDownTrace.op7_callerAccount b (i := 5) (nd 5)
    · exact Percolator.Verify.AbstractWindDownTrace.op7_callerAccount b (i := 2) (nd 2)

#print axioms depIns_cpi_and_post

end Percolator.Verify.AbstractResolveDebtWitnessDepInsA

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtWitnessDepInsA."
