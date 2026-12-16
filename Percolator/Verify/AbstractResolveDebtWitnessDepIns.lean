import Percolator.Verify.AbstractResolveDebtWitnessDepInsA

/-!
# Constructive Op 8 (`DepositInsurance`) at `AccountDb` Level (Issue #158)

Proves `op8_depositInsurance_constructive`, mirroring `TypedDepositChain.op6_depositCollateral_constructive`.
-/

namespace Percolator.Verify.AbstractResolveDebtWitnessDepIns

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.ChainLiveness
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractWindDownAndLiveness Percolator.Verify.TypedOutageExit
open Percolator.Verify.TypedDepositStep Percolator.Verify.TypedDepositByteFrame
open Percolator.Verify.AbstractResolveDebtWitnessDepInsA

private theorem depIns_nonAmt_byte_eq {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sCpi s1 t : SvmState}
    (b : TxSlotBundle c metas sg ix pid 7) (nd : ∀ i : Fin 7, b.nonDup i = true)
    (g0 : Dex.size.toNat ≤ (b.acct 0).data.size) (g1 : Market.size.toNat ≤ (b.acct 1).data.size)
    (g3 : (165 : UInt64).toNat ≤ (b.acct 3).data.size) (g5 : (165 : UInt64).toNat ≤ (b.acct 5).data.size)
    (hXferMem : MemStackOr b.sPre sCpi (transferBalanceWrites (b.slotPtr 3) (b.slotPtr 5)))
    (hW1 : MemStackOr sCpi s1 (inSpan (b.dataPtr 1 + Market.insuranceOff) 8))
    (hW2 : MemStackOr s1 t (inSpan (b.dataPtr 0) Dex.size))
    {k : Fin 7} (hk : k = 3 ∨ k = 5) (hRb : SlotReadback b t k)
    {off : Nat} (hoff : off < 165) (hOut : off < 64 ∨ 72 ≤ off) :
    byteArrayRead ((commitTx c metas sg t).acctOrEmpty (b.key k)).data off =
      byteArrayRead (b.acct k).data off := by
  have gk : (165 : UInt64).toNat ≤ (b.acct k).data.size := hk.elim (fun h => h ▸ g3) (fun h => h ▸ g5)
  have hSub : byteArrayRead ((commitTx c metas sg t).acctOrEmpty (b.key k)).data off =
      t.mem (b.dataPtr k.val + UInt64.ofNat off) := by
    rw [hRb.data_eq]
    exact byteArrayRead_readByteArray t (b.dataPtr k.val) (b.acct k).data.size off (Nat.lt_of_lt_of_le hoff gk)
  have hPre : b.sPre.mem (b.dataPtr k.val + UInt64.ofNat off) = byteArrayRead (b.acct k).data off :=
    (b.slot_info (nd k)).2.2.2.2.2.2.2.2.2 off (Nat.lt_of_lt_of_le hoff gk)
  have hSpK := slot_dataSpan b (nd k) gk
  have h165 : (165 : UInt64).toNat = 165 := rfl
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hP : (b.dataPtr k.val + UInt64.ofNat off).toNat = (b.dataPtr k.val).toNat + off :=
    u64_add_ofNat_toNat_noWrap (by have := hSpK.2
                                   omega)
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
  have hNot1 : ¬ inSpan (b.dataPtr 1 + Market.insuranceOff) 8 (b.dataPtr k.val + UInt64.ofNat off) := fun h1 => by
    have hne : (1 : Fin 7) ≠ k := by
      rcases hk with rfl | rfl
      · decide
      · decide
    exact not_inSpan_of_spansDisjoint (slot_dataDisj b hne (nd 1) (nd k) g1 gk) hInK
      ((slot_dataSpan b (nd 1) g1).inSpan_sub (by decide) h1)
  exact hSub.trans ((hW2 _ (not_or.mpr ⟨hNotStk, hNot0⟩)).trans
    ((hW1 _ (not_or.mpr ⟨hNotStk, hNot1⟩)).trans ((hXferMem _ (not_or.mpr ⟨hNotStk, hNotX⟩)).trans hPre)))

theorem op8_depositInsurance_constructive (c : Chain)
    (pid dexKey mktKey depKey srcKey mintKey vaultKey tokKey : Pubkey)
    (d m src mnt vlt : ChainAcct) (amount : UInt64)
    (bounds : AgaveTxBounds c (depositMetas dexKey mktKey depKey srcKey mintKey vaultKey tokKey)
      [depKey] (depInsIxOf amount))
    (distinct : [dexKey, mktKey, depKey, srcKey, mintKey, vaultKey, tokKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hsrc : c.accts srcKey = some src) (hmnt : c.accts mintKey = some mnt)
    (hvlt : c.accts vaultKey = some vlt)
    (owner : d.owner = pid ∧ m.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Market.readBytes m.data).magic = MAGIC_MARKET)
    (linked : (Market.readBytes m.data).dex = dexKey)
    (active : (Market.readBytes m.data).status = STATUS_ACTIVE)
    (insFit : (Market.readBytes m.data).insurance.toNat + amount.toNat < 2 ^ 64)
    (tiFit : (Dex.readBytes d.data).totalInsurance.toNat + amount.toNat < 2 ^ 64)
    (vbFit : (Dex.readBytes d.data).vaultBalance.toNat + amount.toNat < 2 ^ 64)
    (spl : DepositSplFacts dexKey mintKey vaultKey tokKey depKey d src mnt vlt amount) :
    let metas := depositMetas dexKey mktKey depKey srcKey mintKey vaultKey tokKey
    ∃ t, Core.dispatch ACC_MEM_LO (serializeTx c metas [depKey] (depInsIxOf amount) pid) = .ok () t ∧
      let post := commitTx c metas [depKey] t
      (∀ k, k ≠ dexKey → k ≠ mktKey → k ≠ srcKey → k ≠ vaultKey → post.accts k = c.accts k) ∧
      ∃ d' m' src' vlt', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧
        post.accts srcKey = some src' ∧ post.accts vaultKey = some vlt' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ src'.owner = src.owner ∧ vlt'.owner = vlt.owner ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧
        src'.data.size = src.data.size ∧ vlt'.data.size = vlt.data.size ∧
        Dex.readBytes d'.data = { Dex.readBytes d.data with
          totalInsurance := (Dex.readBytes d.data).totalInsurance + amount
          vaultBalance := (Dex.readBytes d.data).vaultBalance + amount } ∧
        Market.readBytes m'.data = { Market.readBytes m.data with
          insurance := (Market.readBytes m.data).insurance + amount } ∧
        src'.splAmount = src.splAmount - amount ∧ vlt'.splAmount = vlt.splAmount + amount ∧
        (∀ off, off < 165 → (off < 64 ∨ 72 ≤ off) → byteArrayRead src'.data off = byteArrayRead src.data off) ∧
        (∀ off, off < 165 → (off < 64 ∨ 72 ≤ off) → byteArrayRead vlt'.data off = byteArrayRead vlt.data off) := by
  dsimp only
  let metas := depositMetas dexKey mktKey depKey srcKey mintKey vaultKey tokKey
  let b : TxSlotBundle c metas [depKey] (depInsIxOf amount) pid 7 :=
    AgaveConstructiveStep.ofBounds bounds (by simpa [metas, depositMetas] using! distinct)
  have nd (i : Fin 7) : b.nonDup i = true := rfl
  have sb (i : Fin 7) := slot_basic b (nd i)
  have hw : ∀ i ∈ ([0, 1, 3, 5] : List (Fin 7)), WritableSlot b i := fun i hi =>
    ⟨rfl, metaIsWritable_of_getElem _ _ (by
      simp at hi
      rcases hi with rfl | rfl | rfl | rfl
      all_goals rfl)⟩
  have a0 : b.acct 0 = d := slot_acct b hd
  have a1 : b.acct 1 = m := slot_acct b hm
  have a3 : b.acct 3 = src := slot_acct b hsrc
  have a4 : b.acct 4 = mnt := slot_acct b hmnt
  have a5 : b.acct 5 = vlt := slot_acct b hvlt
  have g0 : Dex.size.toNat ≤ (b.acct 0).data.size := a0 ▸ Nat.le_of_eq size.1.symm
  have g1 : Market.size.toNat ≤ (b.acct 1).data.size := a1 ▸ Nat.le_of_eq size.2.symm
  have g3 : (165 : UInt64).toNat ≤ (b.acct 3).data.size := a3 ▸ Nat.le_of_eq spl.splSz.2.2.symm
  have g5 : (165 : UInt64).toNat ≤ (b.acct 5).data.size := a5 ▸ Nat.le_of_eq spl.splSz.1.symm
  have preD : Dex.read b.sPre (b.dataPtr 0) = Dex.readBytes d.data := a0 ▸ readStruct b (nd 0) (svm_codec Dex) g0
  have preM : Market.read b.sPre (b.dataPtr 1) = Market.readBytes m.data :=
    a1 ▸ readStruct b (nd 1) (svm_codec Market) g1
  have hCallerSig : SplTokenSpecs.accCallerSigner b.sPre (b.slotPtr 2) = true :=
    (SplTokenSpecs.accCallerSigner_iff_mem_signers c metas [depKey] (depInsIxOf amount) pid b.hB
      rfl (by simp [metas, depositMetas]) (b.hNonDup 2 (nd 2))).mpr (by simp [metas, depositMetas])
  have hCallerW (i : Fin 7) (hi : i ∈ ([3, 5] : List (Fin 7))) :
      SplTokenSpecs.accCallerWritable b.sPre (b.slotPtr i) = true :=
    Percolator.Verify.AbstractWindDownTrace.op7_callerWritable b (nd i) (by
      simp at hi
      rcases hi with rfl | rfl
      · exact (hw 3 (by decide)).2
      · exact (hw 5 (by decide)).2)
  obtain ⟨sCpi, s1, s2, t, hXferRun, h1, h2, h3, hXferMem, hW1, hW2, hDt, hMt, hSrcT, hVltT⟩ :=
    depIns_cpi_and_post (slot_dataSpan b (nd 0) g0) (slot_dataSpan b (nd 1) g1)
      (slot_dataSpan b (nd 3) g3) (slot_dataSpan b (nd 5) g5)
      (slot_dataDisj b (by decide : (0 : Fin 7) ≠ 1) (nd 0) (nd 1) g0 g1)
      (slot_dataDisj b (by decide : (0 : Fin 7) ≠ 3) (nd 0) (nd 3) g0 g3)
      (slot_dataDisj b (by decide : (0 : Fin 7) ≠ 5) (nd 0) (nd 5) g0 g5)
      (slot_dataDisj b (by decide : (1 : Fin 7) ≠ 3) (nd 1) (nd 3) g1 g3)
      (slot_dataDisj b (by decide : (1 : Fin 7) ≠ 5) (nd 1) (nd 5) g1 g5)
      preD preM rfl hCallerSig (depIns_transfer_inputs b nd hsrc hmnt hvlt spl hCallerW) insFit tiFit vbFit
  have hRun : Core.VaultOps.handleDepositInsurance ACC_MEM_LO b.sPre = .ok () t :=
    depIns_exec_abstract
      (bind_step (fwd_unpack7 b PErr.aliasedAccounts (by decide) (fun j _ => nd j)).run rfl)
      (by
        rw [show (ixSlice b).len = 9 from rfl]
        decide)
      ((requireSigner_ok_iff ..).mpr ⟨((sb 2).2.2.2.2.2.2.1).mpr (List.mem_singleton.mpr rfl), rfl⟩)
      (writable b (i := 0) (nd 0) (hw 0 (by decide)).2)
      (writable b (i := 1) (nd 1) (hw 1 (by decide)).2)
      (writable b (i := 3) (nd 3) (hw 3 (by decide)).2)
      (writable b (i := 5) (nd 5) (hw 5 (by decide)).2)
      (owned_magic b (i := 0) (nd 0) hd owner.1 size.1 (by decide) magic.1)
      (owned_magic b (i := 1) (nd 1) hm owner.2 size.2 (by decide) magic.2)
      ((requireKeyEq_ok_iff ..).mpr ⟨(sb 0).2.2.2.1.trans
        (linked.symm.trans (congrArg Market.dex preM.symm)), rfl⟩)
      (Percolator.Verify.AbstractLiqForwardHelpers.mode0_bundle_vault b nd preD
        spl.dexMint spl.dexVault spl.tokId (a4 ▸ (spl.splOwn.2.1.trans spl.tokId.symm))
        (a5 ▸ (spl.splOwn.1.trans spl.tokId.symm)))
      ((requireKeyNe_ok_iff ..).mpr ⟨fun eq =>
        b.key_ne (by decide : (3 : Fin 7) ≠ 5) (nd 3) (nd 5)
          ((sb 3).2.2.2.1.symm.trans (eq.trans (sb 5).2.2.2.1)), rfl⟩)
      ((Market.get_status_ok_iff ..).mpr ⟨(congrArg Market.status preM).symm, rfl⟩)
      (by simp [active])
      ((loadU64_ok_iff ..).mpr
        ⟨((readIxWord b 1 (by simp [depInsIxOf_size])).trans (depInsIxOf_amount amount)).symm, rfl⟩)
      (by simpa [UInt64.lt_iff_toNat_lt] using spl.amtPos)
      ((Dex.get_decimals_ok_iff ..).mpr ⟨(congrArg Dex.decimals preD).symm, rfl⟩)
      hXferRun h1 h2 h3
  have hDisp : Core.dispatch ACC_MEM_LO b.sPre = .ok () t := by
    rw [TxSlotBundle.sPre, route_serialized bounds (by simp [depInsIxOf_size]), depInsIxOf_op]
    exact hRun
  have hDirty : MemStackOr b.sPre t (dirtyData b [0, 1, 3, 5]) :=
    (hXferMem.weaken fun _ hx => hx.elim
      (in_dirtyData_small (by decide) (nd 3) (by decide))
      (in_dirtyData_small (by decide) (nd 5) (by decide))).trans_same
      ((hW1.weaken fun _ hx => in_dirtyData_small (dirty := [0, 1, 3, 5]) (i := (1 : Fin 7))
        (by decide) (nd 1) (by decide) hx).trans_same
        (hW2.weaken fun _ hx => in_dirtyData_base (dirty := [0, 1, 3, 5]) (i := (0 : Fin 7))
          (by decide) (nd 0) (Nat.le_trans g0 (Nat.le_add_right ..)) hx))
  have hCover := commitCoverage_of_writable_present (b := b) (dirty := [0, 1, 3, 5]) fun k hk => by
    simp only [metas, depositMetas, metaIsWritable, List.any_cons, List.any_nil, Bool.or_false,
      Bool.false_or, Bool.and_true, Bool.and_false, Bool.or_eq_true, beq_iff_eq] at hk
    rcases hk with rfl | rfl | rfl | rfl
    all_goals simp [hd, hm, hsrc, hvlt]
  have post := commit_dirty_and_clean rfl hDirty hw hCover [] (by simp)
  have hB3 (off : Nat) (hoff : off < 165) (hOut : off < 64 ∨ 72 ≤ off) :=
    (depIns_nonAmt_byte_eq b nd g0 g1 g3 g5 hXferMem hW1 hW2 (Or.inl rfl)
      (post.readback 3 (by decide)) hoff hOut).trans (congrArg (fun a => byteArrayRead a.data off) a3)
  have hB5 (off : Nat) (hoff : off < 165) (hOut : off < 64 ∨ 72 ≤ off) :=
    (depIns_nonAmt_byte_eq b nd g0 g1 g3 g5 hXferMem hW1 hW2 (Or.inr rfl)
      (post.readback 5 (by decide)) hoff hOut).trans (congrArg (fun a => byteArrayRead a.data off) a5)
  refine ⟨t, hDisp,
    fun k h0 h1 h3 h5 => post.clean k (show k ∉ [dexKey, mktKey, srcKey, vaultKey] by simp [*]),
    _, _, _, _, post.present 0 (by decide), post.present 1 (by decide), post.present 3 (by decide),
    post.present 5 (by decide), (post.owner 0 (by decide)).trans ((congrArg ChainAcct.owner a0).trans owner.1),
    (post.owner 1 (by decide)).trans ((congrArg ChainAcct.owner a1).trans owner.2),
    (post.owner 3 (by decide)).trans (congrArg ChainAcct.owner a3),
    (post.owner 5 (by decide)).trans (congrArg ChainAcct.owner a5),
    (post.dataLen 0 (by decide)).trans (congrArg (fun a => a.data.size) a0),
    (post.dataLen 1 (by decide)).trans (congrArg (fun a => a.data.size) a1),
    (post.dataLen 3 (by decide)).trans (congrArg (fun a => a.data.size) a3),
    (post.dataLen 5 (by decide)).trans (congrArg (fun a => a.data.size) a5),
    (post.readStruct 0 (by decide) (svm_codec Dex) g0).trans hDt,
    (post.readStruct 1 (by decide) (svm_codec Market) g1).trans hMt,
    (commitSlot_readU64 (off := 64) (post.readback 3 (by decide)) (Nat.le_trans (by decide) g3)).trans
      (hSrcT.trans (congrArg (· - amount) (slot_splAmt b (nd 3) hsrc (spl.splSz.2.2 ▸ by decide)))),
    (commitSlot_readU64 (off := 64) (post.readback 5 (by decide)) (Nat.le_trans (by decide) g5)).trans
      (hVltT.trans (congrArg (· + amount) (slot_splAmt b (nd 5) hvlt (spl.splSz.1 ▸ by decide)))),
    hB3, hB5⟩

#print axioms op8_depositInsurance_constructive

end Percolator.Verify.AbstractResolveDebtWitnessDepIns

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtWitnessDepIns."
