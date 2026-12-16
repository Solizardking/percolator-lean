import Percolator.Verify.TypedOutageExit
import LeanSVM.Verify.ConstructiveAuto
import LeanSVM.Verify.Hygiene

/-!
Shared definitions and SPL transfer/slot-frame helpers for constructive compiled Op 6
(`DepositCollateral`) and downstream chain steps on `AccountDb`.
-/

namespace Percolator.Verify.TypedDepositStep

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.ChainLiveness
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractWindDownAndLiveness Percolator.Verify.TypedOutageExit

/-- Valid data-span proof for any non-dup slot of a `TxSlotBundle`. -/
theorem slot_dataSpan {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) {i : Fin n}
    (nd : b.nonDup i = true) {w : UInt64} (hw : w.toNat ≤ (b.acct i).data.size) :
    SpanValid (b.dataPtr i.val) w := by
  have sb := slot_basic b nd
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have dp : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 :=
    dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  exact ⟨by omega, by omega⟩

/-- Data-span disjointness for any two distinct non-dup slots of a `TxSlotBundle`. -/
theorem slot_dataDisj {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) {i j : Fin n}
    (hne : i ≠ j) (ni : b.nonDup i = true) (nj : b.nonDup j = true) {wi wj : UInt64}
    (hi : wi.toNat ≤ (b.acct i).data.size) (hj : wj.toNat ≤ (b.acct j).data.size) :
    spansDisjoint (b.dataPtr i.val) wi (b.dataPtr j.val) wj := by
  simpa only [u64_add_0] using
    data_field_disj b hne ni nj (oi := 0) (oj := 0) (by simpa using hi) (by simpa using hj)

/-- Canonical Op 6 (`DepositCollateral`) instruction bytes: `[6, amount:u64]`. -/
def depositIx (amount : UInt64) : ByteArray :=
  ⟨([IxOp.depositCollateral] ++ u64ToLeBytes amount).toArray⟩

@[simp] theorem depositIx_size (amount : UInt64) : (depositIx amount).size = 9 := rfl

@[simp] theorem depositIx_op (amount : UInt64) :
    byteArrayRead (depositIx amount) 0 = IxOp.depositCollateral := rfl

@[simp] theorem depositIx_amount (amount : UInt64) :
    byteArrayReadU64 (depositIx amount) 1 = amount :=
  withdrawIx_amount amount

/-- Canonical Op 6 account list `[dex, pfl, owner, srcTok, mint, vaultPda, tokProg]`. -/
def depositMetas (dexKey pflKey ownerKey srcKey mintKey vaultKey tokKey : Pubkey) :
    List TxAccMeta :=
  [⟨dexKey, true⟩, ⟨pflKey, true⟩, ⟨ownerKey, false⟩, ⟨srcKey, true⟩,
   ⟨mintKey, false⟩, ⟨vaultKey, true⟩, ⟨tokKey, false⟩]

/-- SPL-side preconditions for Op 6 (`DepositCollateral`) with owner-signed SPL transfer. -/
structure DepositSplFacts (dexKey mintKey vaultKey tokKey ownerKey : Pubkey)
    (d src mnt vlt : ChainAcct) (amount : UInt64) : Prop where
  amtPos : 0 < amount.toNat
  tokId : tokKey = splTokenProgId
  dexMint : (Dex.readBytes d.data).quoteMint = mintKey
  dexVault : (Dex.readBytes d.data).vaultPda = vaultKey
  splOwn : vlt.owner = splTokenProgId ∧ mnt.owner = splTokenProgId ∧ src.owner = splTokenProgId
  splSz : vlt.data.size = 165 ∧ mnt.data.size = 82 ∧ src.data.size = 165
  mintInit : byteArrayRead mnt.data 45 = 1
  mintDec : byteArrayRead mnt.data 44 = (Dex.readBytes d.data).decimals
  srcSt : byteArrayRead src.data 108 = 1
  vaultSt : byteArrayRead vlt.data 108 = 1
  srcMint : byteArrayReadPubkey src.data 0 = mintKey
  vaultMint : byteArrayReadPubkey vlt.data 0 = mintKey
  srcNN : byteArrayReadU32 src.data 109 = 0
  vaultNN : byteArrayReadU32 vlt.data 109 = 0
  srcAuth : byteArrayReadPubkey src.data 32 = ownerKey
  srcNoDel : byteArrayReadU32 src.data 72 ≠ 1 ∨ byteArrayReadPubkey src.data 76 ≠ ownerKey
  srcBal : amount.toNat ≤ src.splAmount.toNat
  vaultNoOv : vlt.splAmount.toNat + amount.toNat < 2 ^ 64

/-- Any leg `j < 8` lies inside the portfolio span and disjoint from `PortfolioHeader.capital`. -/
theorem leg_span_and_disj_cap {p : Ptr} (fSpan : SpanValid p portfolioLayout.totalSize)
    {j : Nat} (hj : j < 8) :
    let lp := legPtrAt p (UInt64.ofNat j)
    SpanValid lp Leg.size ∧ (∀ x, inSpan lp Leg.size x → inSpan p portfolioLayout.totalSize x) ∧
    spansDisjoint lp Leg.size (p + PortfolioHeader.capitalOff) 8 := by
  have h1 := fSpan.1
  have h2 := fSpan.2
  have hT : portfolioLayout.totalSize.toNat = 976 := rfl
  have hLS : Leg.size.toNat = 104 := rfl
  have h88 : PortfolioHeader.capitalOff.toNat = 88 := rfl
  have h144 : (144 : UInt64).toNat = 144 := rfl
  have h104 : (104 : UInt64).toNat = 104 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hJ : (UInt64.ofNat j).toNat = j := legLayout.ofNat_toNat_of_lt hj
  have hL := u64_add_toNat_noWrap (a := p) (b := 144) (by omega)
  have hC := u64_add_toNat_noWrap (a := p) (b := PortfolioHeader.capitalOff) (by omega)
  have hM : (UInt64.ofNat j * 104).toNat = j * 104 := by
    rw [UInt64.toNat_mul, hJ, h104, Nat.mod_eq_of_lt (by omega)]
  have hA : (legPtrAt p (UInt64.ofNat j)).toNat = p.toNat + 144 + j * 104 := by
    change (p + 144 + UInt64.ofNat j * 104).toNat = _
    rw [u64_add_toNat_noWrap (by omega), hL, hM, h144]
  refine ⟨⟨by omega, by omega⟩, fun x hx => ?_, ?_⟩
  · unfold inSpan at hx ⊢
    omega
  · unfold spansDisjoint
    omega

/-- Construct `TransferInputs` for the classic owner-signed SPL transfer inside Op 6. -/
theorem deposit_transfer_inputs {c : Chain}
    {pid dexKey pflKey ownerKey srcKey mintKey vaultKey tokKey : Pubkey}
    {d src mnt vlt : ChainAcct} {amount : UInt64}
    (b : TxSlotBundle c (depositMetas dexKey pflKey ownerKey srcKey mintKey vaultKey tokKey)
      [ownerKey] (depositIx amount) pid 7)
    (nd : ∀ i : Fin 7, b.nonDup i = true)
    (hsrc : c.accts srcKey = some src) (hmnt : c.accts mintKey = some mnt)
    (hvlt : c.accts vaultKey = some vlt)
    (spl : DepositSplFacts dexKey mintKey vaultKey tokKey ownerKey d src mnt vlt amount)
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
    (slot_rdPk b (nd 3) hsrc 32 (spl.splSz.2.2 ▸ by decide)).trans
      (spl.srcAuth.trans (sb 2).2.2.2.1.symm),
    ?_, hNeKey 3 5 (by decide),
    ?_, hBal35, hDisj35, (slot_splAmt b (nd 3) hsrc (spl.splSz.2.2 ▸ by decide)) ▸ spl.srcBal,
    (slot_splAmt b (nd 5) hvlt (spl.splSz.1 ▸ by decide)) ▸ spl.vaultNoOv,
    (fun h => by cases h),
    (show ¬ ([] : List (List UInt8)).contains (pubkeyToBytes splTokenProgId) by simp), ?_⟩
  · rcases spl.srcNoDel with h72 | h76
    · left
      exact (slot_rd32 b (nd 3) hsrc 72 (spl.splSz.2.2 ▸ by decide)).symm ▸ h72
    · right
      have h76' := slot_rdPk b (nd 3) hsrc 76 (spl.splSz.2.2 ▸ by decide)
      have hk2 := (sb 2).2.2.2.1
      intro eq
      exact h76 (h76'.symm.trans (eq.trans hk2))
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

theorem deposit_post_cpi {dPtr fPtr : Ptr} {amount : UInt64} {sCpi : SvmState}
    {D : Dex} {H : PortfolioHeader}
    (dSpan : SpanValid dPtr Dex.size) (fSpan : SpanValid fPtr portfolioLayout.totalSize)
    (hDisj01 : spansDisjoint dPtr Dex.size fPtr portfolioLayout.totalSize)
    (hD0 : Dex.read sCpi dPtr = D) (hH0 : PortfolioHeader.read sCpi fPtr = H)
    (vbFit : D.vaultBalance.toNat + amount.toNat < 2 ^ 64)
    (tcFit : D.totalCapital.toNat + amount.toNat < 2 ^ 64)
    (capFit : H.capital.toNat + amount.toNat < 2 ^ 64) :
    ∃ s1 s2 t,
      Dex.add_vaultBalance dPtr amount Err.arithmeticOverflow sCpi = .ok (D.vaultBalance + amount) s1 ∧
      Dex.add_totalCapital dPtr amount Err.arithmeticOverflow s1 = .ok (D.totalCapital + amount) s2 ∧
      PortfolioHeader.add_capital fPtr amount Err.arithmeticOverflow s2 = .ok (H.capital + amount) t ∧
      MemStackOr sCpi s2 (inSpan dPtr Dex.size) ∧
      MemStackOr s2 t (inSpan (fPtr + PortfolioHeader.capitalOff) 8) ∧
      Dex.read t dPtr = { D with vaultBalance := D.vaultBalance + amount, totalCapital := D.totalCapital + amount } ∧
      PortfolioHeader.read t fPtr = { H with capital := H.capital + amount } ∧
      ∀ j, j < 8 → Leg.read t (legPtrAt fPtr (UInt64.ofNat j)) =
        Leg.read sCpi (legPtrAt fPtr (UInt64.ofNat j)) := by
  obtain ⟨_, s1, hAdd1⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := dPtr)
    (off := Dex.vaultBalanceOff) (delta := amount) (s := sCpi) (by
      rw [show sCpi.readU64 (dPtr + Dex.vaultBalanceOff) = (Dex.read sCpi dPtr).vaultBalance from rfl, hD0]
      exact vbFit)
  obtain ⟨rd1, -, -, -, w1⟩ := Dex.read_after_add_vaultBalance _ _ _ _ _ dSpan hAdd1
  have hTC1 : (Dex.read s1 dPtr).totalCapital = D.totalCapital := by rw [rd1, hD0]
  obtain ⟨_, s2, hAdd2⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := dPtr)
    (off := Dex.totalCapitalOff) (delta := amount) (s := s1) (by
      rw [show s1.readU64 (dPtr + Dex.totalCapitalOff) = (Dex.read s1 dPtr).totalCapital from rfl, hTC1]
      exact tcFit)
  obtain ⟨rd2, -, -, -, w2⟩ := Dex.read_after_add_totalCapital _ _ _ _ _ dSpan hAdd2
  have dSf {sa sb : SvmState} {off wd : UInt64} (fit : off.toNat + wd.toNat ≤ Dex.size.toNat)
      (hw' : StructMemWrites dPtr [⟨off, wd⟩] sa sb) : MemStackOr sa sb (inSpan dPtr Dex.size) :=
    MemStackOr.weaken (fun _ ⟨_, hg, hx⟩ => by
      cases List.mem_singleton.mp hg
      exact dSpan.inSpan_sub fit hx) hw'
  have hW12 : MemStackOr sCpi s2 (inSpan dPtr Dex.size) :=
    (dSf (by decide) w1).trans_same (dSf (by decide) w2)
  have hHdrInF (x : Ptr) (hx : inSpan fPtr PortfolioHeader.size x) :
      inSpan fPtr portfolioLayout.totalSize x := by
    unfold inSpan at hx ⊢
    have h1 : PortfolioHeader.size.toNat ≤ portfolioLayout.totalSize.toNat := by decide
    omega
  have hH_s2 : PortfolioHeader.read s2 fPtr = H :=
    (PortfolioHeader.read_eq_of_memStackOr (fSpan.mono (by decide)) hW12 fun _ h1 h2 =>
      not_inSpan_of_spansDisjoint hDisj01 (hHdrInF _ h1) h2).trans hH0
  obtain ⟨_, t, hAdd3⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := fPtr)
    (off := PortfolioHeader.capitalOff) (delta := amount) (s := s2) (by
      rw [show s2.readU64 (fPtr + PortfolioHeader.capitalOff) = (PortfolioHeader.read s2 fPtr).capital from rfl, hH_s2]
      exact capFit)
  obtain ⟨rh3, -, -, -, w3⟩ := PortfolioHeader.read_after_add_capital _ _ _ _ _ (fSpan.mono (by decide)) hAdd3
  have hW23 : MemStackOr s2 t (inSpan (fPtr + PortfolioHeader.capitalOff) 8) :=
    MemStackOr.weaken (fun _ ⟨_, hg, hx⟩ => by
      cases List.mem_singleton.mp hg
      exact hx) w3
  have hA1 : Dex.add_vaultBalance dPtr amount Err.arithmeticOverflow sCpi = .ok (D.vaultBalance + amount) s1 := by
    have hv := ((addU64AtErr_ok_iff ..).mp hAdd1).2.1
    rw [show sCpi.readU64 (dPtr + Dex.vaultBalanceOff) = D.vaultBalance from congrArg Dex.vaultBalance hD0] at hv
    exact hv ▸ hAdd1
  have hA2 : Dex.add_totalCapital dPtr amount Err.arithmeticOverflow s1 = .ok (D.totalCapital + amount) s2 := by
    have hv := ((addU64AtErr_ok_iff ..).mp hAdd2).2.1
    rw [show s1.readU64 (dPtr + Dex.totalCapitalOff) = D.totalCapital from hTC1] at hv
    exact hv ▸ hAdd2
  have hA3 : PortfolioHeader.add_capital fPtr amount Err.arithmeticOverflow s2 = .ok (H.capital + amount) t := by
    have hv := ((addU64AtErr_ok_iff ..).mp hAdd3).2.1
    have hCapS2 : s2.readU64 (fPtr + PortfolioHeader.capitalOff) = H.capital :=
      congrArg PortfolioHeader.capital hH_s2
    rw [hCapS2] at hv
    exact hv ▸ hAdd3
  refine ⟨s1, s2, t, hA1, hA2, hA3, hW12, hW23, ?_, ?_, ?_⟩
  · rw [Dex.read_eq_of_memStackOr dSpan hW23 fun _ h1 h2 =>
      not_inSpan_of_spansDisjoint hDisj01 (fSpan.inSpan_sub (by decide) h2) h1, rd2, rd1, hD0]
  · rw [rh3, hH_s2]
  · intro j hj
    obtain ⟨hLS, hLInF, hLDjC⟩ := leg_span_and_disj_cap fSpan hj
    exact (Leg.read_eq_of_memStackOr hLS hW23 fun _ h1 h2 =>
      not_inSpan_of_spansDisjoint hLDjC h2 h1).trans
      (Leg.read_eq_of_memStackOr hLS hW12 fun _ h1 h2 =>
        not_inSpan_of_spansDisjoint hDisj01 (hLInF _ h1) h2)

#print axioms slot_dataSpan
#print axioms slot_dataDisj
#print axioms deposit_transfer_inputs
#print axioms deposit_post_cpi

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedDepositStep."

end Percolator.Verify.TypedDepositStep
