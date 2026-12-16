import Percolator.Verify.AbstractSameSlotPoolInsCpiHelper

/-!
Shared post-CPI same-slot commit frame for `InsuranceModule` Op 1 (`Deposit`)
and Op 2 (`Withdraw`), proving that slots 0 and 1 read back their pre-CPI writes,
every other receipt clock is unchanged, and another tracked pool's timing and
`poolKind` are unchanged.
-/

namespace Percolator.Verify.AbstractSameSlotPoolInsCpi

open LeanSVM LeanSVM.Verify Percolator LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
open Percolator.InsuranceModule
open Percolator.Verify.AbstractShareLedgerTrace AbstractShareLedgerOps AbstractShareLedgerIns
open Percolator.Verify.AbstractSameSlotPoolTypes TypedInsCpiForward
open Percolator.Verify.AbstractSameSlotPoolInsRequest AbstractSameSlotPoolInsCpiHelper
open WireAuto.CpiBufAuto (inAccMem)

theorem ins_liq_mkt_not82 {pid : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} (b : TxSlotBundle c metas signers ix pid 10)
    (nd : ∀ i, b.nonDup i = true) {dex market v2 token mint vault tokenProgram : AccountView}
    {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {data : LeanSVM.ByteSlice} (edex : dex = b.slotPtr 3) (emarket : market = b.slotPtr 4)
    (wire : CpiInvokeSpec s u call program data
      (withdrawEntries dex market v2 token mint vault tokenProgram)
      [dex, market, v2, token, mint, vault, tokenProgram])
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (headers : ∀ i, b.nonDup i = true → AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (hmkt : MktOff.size ≤ s.readU64 (b.slotPtr 4 + ABI.accDataLenOffset)) :
    ∀ src mnt rest', resolveDefaultCpiInfos u.mem (call.inv u) = some (src :: mnt :: rest') → mnt.dataLen ≠ 82 :=
  resolveDefaultCpiInfos_ins_market_size b (iDex := 3) (iMkt := 4) (by decide) (nd 3) (nd 4) wire hi
    (headers 3 (nd 3)) (headers 4 (nd 4)) (e0 := (1, 0)) (e1 := (1, 0))
    (eTail := [(v2, 0, 1), (token, 1, 0), (mint, 0, 0), (vault, 1, 0), (tokenProgram, 0, 0)])
    (vTail := [v2, token, mint, vault, tokenProgram])
    (edex ▸ emarket ▸ rfl)
    (edex ▸ emarket ▸ rfl) hmkt

theorem ins_dirty_slots_of_span {pid : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix pid 10) (nd0 : b.nonDup 0 = true) (nd1 : b.nonDup 1 = true)
    (poolSize : InsPoolOff.size.toNat ≤ (b.acct 0).data.size) (recFits : InsRecOff.size.toNat ≤ (b.acct 1).data.size)
    {s0 s1 : SvmState} (hmem : s0.mem = b.sPre.mem)
    (hfr : MemStackOr s0 s1 (fun x => inSpan (b.dataPtr 0) InsPoolOff.size x ∨
      inSpan (b.dataPtr 1) InsRecOff.size x)) :
    MemStackOr b.sPre s1 (b.inDirtyDataSlots [0, 1]) := fun x out =>
  (hfr x fun hit => out (hit.imp id fun hit => by
    rcases hit with h | h
    · exact ⟨0, by simp, nd0, h.1, Nat.lt_of_lt_of_le h.2
        (Nat.add_le_add_left (Nat.le_trans poolSize (Nat.le_add_right _ _)) _)⟩
    · exact ⟨1, by simp, nd1, h.1, Nat.lt_of_lt_of_le h.2
        (Nat.add_le_add_left (Nat.le_trans recFits (Nat.le_add_right _ _)) _)⟩)).trans (congrFun hmem x)

/-- Shared post-CPI same-slot readback for Insurance/Buffer Deposit and Withdraw. -/
theorem ins_liq_cpi_same_slot_frame {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix p.program 10) (nd : ∀ i, b.nonDup i = true)
    {written u final : SvmState} {call : CpiCallArgs} {program : AccountView}
    {data : LeanSVM.ByteSlice} {entries : List MetaEntry} {views : List AccountView} {k : Nat}
    (wire : CpiInvokeSpec written u call program data entries views) (signed : SignedCpiCallSpec call u final)
    (frame : AccountFrameAuto.StepFrame (writableByte call u) k written final)
    (hi : written.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (headers : ∀ i, b.nonDup i = true → AccMemUnchanged b.sPre written (b.slotPtr i.val) 88)
    (mapped : ∀ a ∈ views, ∃ i : Fin 10, b.nonDup i = true ∧ a = b.slotPtr i.val)
    (programWindow : AccWindow program) (direct : cpiModeOf u (call.inv u) = .direct)
    (env : CpiAgaveStrict p.program u.cpiHandler) (length : (call.inv u).dataLen = 9)
    (opcode : u.mem (call.inv u).dataPtr = 8 ∨ u.mem (call.inv u).dataPtr = 9 ∨
      u.mem (call.inv u).dataPtr = 24 ∨ u.mem (call.inv u).dataPtr = 25)
    (mintNot82 : ∀ src mnt rest',
      resolveDefaultCpiInfos u.mem (call.inv u) = some (src :: mnt :: rest') → mnt.dataLen ≠ 82)
    (preFrame : AgaveAuto.AccountFrame c (commitTx c metas signers written)
      (fun key => key = b.key 0 ∨ key = b.key 1))
    (outside : AgaveAuto.AccountFrame c (commitTx c metas signers final)
      (fun key => ∃ i : Fin 10, key = b.key i))
    (wp : TxCommitFrame.WritableSlot b 0) (wr : TxCommitFrame.WritableSlot b 1)
    (poolOwner : (b.acct 0).owner = p.program) (recOwner : (b.acct 1).owner = p.program)
    (hk : p.kind = .insurance ∨ p.kind = .buffer) :
    let post := commitTx c metas signers final
    TxCommitFrame.SlotReadback b final 0 ∧
      AccMemUnchanged written final (b.dataPtr 0) (UInt64.ofNat (b.acct 0).data.size) ∧
      TxCommitFrame.SlotReadback b final 1 ∧
      AccMemUnchanged written final (b.dataPtr 1) (UInt64.ofNat (b.acct 1).data.size) ∧
      (∀ r, r ≠ b.key 0 → r ≠ b.key 1 → receipt p post r = receipt p c r) ∧
      (p.key ≠ b.key 0 → p.key ≠ b.key 1 → (c.acctOrEmpty p.key).owner = p.program →
        timing p post = timing p c ∧
        byteArrayRead (post.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat =
          byteArrayRead (c.acctOrEmpty p.key).data InsPoolOff.poolKind.toNat) := by
  have foreign : accKey written program ≠ p.program := by
    have noSelf := env.noSelf u.mem (call.inv u) (proposal call u) signed.success
    have key := wire.programKey_window programWindow hi
    change readPubkey { mem := u.mem } (call.inv u).progKeyPtr = accKey written program at key
    change readPubkey { mem := u.mem } (call.inv u).progKeyPtr ≠ p.program at noSelf
    rwa [key] at noSelf
  have ownedSlot (j : Fin 10) (wj : TxCommitFrame.WritableSlot b j) (oj : (b.acct j).owner = p.program) :=
    ins_cpi_caller_owned_readback b j wire frame hi wj headers mapped programWindow foreign direct oj
  have rb0 := ownedSlot 0 wp poolOwner
  have rb1 := ownedSlot 1 wr recOwner
  have external := ins_liquidity_cpi_external env signed.success length opcode mintNot82
  have slotEffect (j : Fin 10) (wj : TxCommitFrame.WritableSlot b j) :
      (TxCommitFrame.SlotReadback b final j ∧
        AccMemUnchanged written final (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size)) ∨
        ((b.acct j).owner ≠ p.program ∧ ¬ InsRecBound p.program p.key (commitTx c metas signers final) (b.key j)) := by
    by_cases owned : (b.acct j).owner = p.program
    · exact Or.inl (ownedSlot j wj owned)
    by_cases notCallee : accOwner written (b.slotPtr j.val) ≠ accKey written program
    · exact Or.inl (ins_noncallee_readback b j wire frame hi wj headers mapped programWindow notCallee direct)
    by_cases allowed : ∃ q, expectedCpiInfo written q (b.slotPtr j.val) ∈ (call.inv u).infos ∧
        cpiMetaAllowsWrite u.mem (call.inv u) (expectedCpiInfo written q (b.slotPtr j.val)) = true
    · obtain ⟨q, member, hwr⟩ := allowed
      have mem := (WireAuto.CpiBufAuto.inAccMem_slot wj.1).mono (by omega : 88 ≤ _)
      have calleeOwned := wire.owned_of_accOwner hi (AccWindow.of_inAccMem mem) programWindow
        (Classical.not_not.mp notCallee)
      have hdrU : AccMemUnchanged b.sPre u (b.slotPtr j.val) 88 := fun x hx =>
        (headers j wj.1 x hx).trans (wire.above x (Nat.le_trans hi (Nat.le_trans
          (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) (Nat.le_trans (b.slot_info wj.1).1 hx.1)))).symm
      refine Or.inr ⟨owned, ins_external_cpi_commit_not_receipt fun a ha ao =>
        ins_external_cpi_commit_zero b j wj.1 hdrU env signed.run external.1 external.2
          member hwr calleeOwned rfl rfl rfl (b.slot_hdr_info_of_unchanged wj.1 (headers j wj.1)).2.2.1 owned ha ao⟩
    · exact Or.inl (ins_readonly_readback b j wire signed hi wj headers mapped
        (fun q member hwr => allowed ⟨q, member, hwr⟩))
  have slotSameData (j : Fin 10) (wj : TxCommitFrame.WritableSlot b j) (ne0 : b.key j ≠ b.key 0)
      (ne1 : b.key j ≠ b.key 1) (rbj : TxCommitFrame.SlotReadback b final j)
      (unchj : AccMemUnchanged written final (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size)) :
      ((commitTx c metas signers final).acctOrEmpty (b.key j)).data = (b.acct j).data := by
    have preRb := (TxCommitFrame.readback_of_header wj (headers j wj.1)).1
    have hpreData : ((commitTx c metas signers written).acctOrEmpty (b.key j)).data = (b.acct j).data := by
      cases hc : c.accts (b.key j) with
      | none =>
          have h0 := (preFrame.absent (b.key j) (fun h => h.elim ne0 ne1) hc _ preRb.lookup).2
          have hsz0 : (b.acct j).data.size = 0 := by
            simp only [TxSlotBundle.acct, Chain.acctOrEmpty, hc, ByteArray.size_empty]
          rw [AgaveAuto.acctOrEmpty_eq_of_lookup preRb.lookup, ByteArray.size_eq_zero_iff.mp h0,
            ByteArray.size_eq_zero_iff.mp hsz0]
      | some a =>
          obtain ⟨preA, hpre, _, preData, _⟩ := preFrame.present (b.key j) a (fun h => h.elim ne0 ne1) hc
          rw [AgaveAuto.acctOrEmpty_eq_of_lookup hpre, preData]
          exact congrArg ChainAcct.data (AgaveAuto.acctOrEmpty_eq_of_lookup hc).symm
    rw [← hpreData, rbj.data_eq, preRb.data_eq]
    apply byteArray_ext_of_read_eq (by rw [readByteArray_size, readByteArray_size])
    intro i hi_lt
    rw [readByteArray_size] at hi_lt
    rw [byteArrayRead_readByteArray _ _ _ _ hi_lt, byteArrayRead_readByteArray _ _ _ _ hi_lt]
    have hsz : (UInt64.ofNat (b.acct j).data.size).toNat = (b.acct j).data.size :=
      UInt64.toNat_ofNat_of_lt' (by
        have hinfo := (b.slot_info wj.1).2.1
        change (b.acct j).data.size < 2 ^ 64
        omega)
    have hdp : (b.dataPtr j.val).toNat = (b.slotPtr j.val).toNat + 88 :=
      dataPtr_toNat_of_lt (a := b.slotPtr j.val) (by
        have hinfo := (b.slot_info wj.1).2.1
        omega)
    exact (unchj (b.dataPtr j.val + UInt64.ofNat i) (by
      unfold inSpan
      rw [hsz, u64_add_ofNat_toNat_noWrap (by
        have hinfo := (b.slot_info wj.1).2.1
        rw [hdp]
        omega)]
      omega)).symm
  refine ⟨rb0.1, rb0.2, rb1.1, rb1.2, fun r ne0 ne1 => ?_, fun ne0 ne1 ownP => ?_⟩
  · by_cases hwr : metaIsWritable metas r = true
    · by_cases hslot : ∃ j : Fin 10, r = b.key j
      · obtain ⟨j, rfl⟩ := hslot
        rcases slotEffect j ⟨nd j, hwr⟩ with ⟨rbj, unchj⟩ | ⟨foreignJ, noRecJ⟩
        · have hdataE := slotSameData j ⟨nd j, hwr⟩ ne0 ne1 rbj unchj
          have hliveEq : liveReceiptB insReceiptLayout p.program p.key (commitTx c metas signers final) (b.key j) =
              liveReceiptB insReceiptLayout p.program p.key c (b.key j) := by
            cases hc : c.accts (b.key j) with
            | none =>
                have hsz0 : (b.acct j).data.size = 0 := by
                  simp only [TxSlotBundle.acct, Chain.acctOrEmpty, hc, ByteArray.size_empty]
                simp only [liveReceiptB, rbj.lookup, hc, rbj.data_size_eq, hsz0,
                  show (0 == insReceiptLayout.size) = false from by decide, Bool.and_false, Bool.false_and]
            | some a =>
                have hae : b.acct j = a := AgaveAuto.acctOrEmpty_eq_of_lookup hc
                simp only [liveReceiptB, rbj.lookup, hc, rbj.owner_eq.trans (congrArg (·.owner) hae),
                  hdataE.trans (congrArg (·.data) hae)]
          simp only [ins_receipt_eq hk, hliveEq, hdataE, TxSlotBundle.acct]
        · have hnotPre : liveReceiptB insReceiptLayout p.program p.key c (b.key j) = false :=
            Bool.eq_false_iff.mpr fun hl => by
              obtain ⟨a, ha, ao, _, _, _⟩ := liveReceiptB_iff.mp hl
              exact foreignJ ((congrArg (·.owner) (AgaveAuto.acctOrEmpty_eq_of_lookup ha : b.acct j = a)).trans ao)
          have hnotPost : liveReceiptB insReceiptLayout p.program p.key
              (commitTx c metas signers final) (b.key j) = false :=
            Bool.eq_false_iff.mpr fun hl => noRecJ (liveReceiptB_iff.mp hl)
          simp only [ins_receipt_eq hk, hnotPre, hnotPost, Bool.false_and, Bool.false_eq_true, ite_false]
      · exact receipt_eq_of_frame outside hslot
    · exact receipt_eq_of_acct_eq (commitTx_readOnly_eq c metas signers final (Bool.eq_false_iff.mpr hwr))
  · by_cases hwr : metaIsWritable metas p.key = true
    · by_cases hslot : ∃ j : Fin 10, p.key = b.key j
      · obtain ⟨j, hj⟩ := hslot
        have hwrj : metaIsWritable metas (b.key j) = true := hj ▸ hwr
        have oj : (b.acct j).owner = p.program := by
          change (c.acctOrEmpty (b.key j)).owner = p.program
          rw [← hj]
          exact ownP
        obtain ⟨rbj, unchj⟩ := ownedSlot j ⟨nd j, hwrj⟩ oj
        have hdataE : ((commitTx c metas signers final).acctOrEmpty p.key).data =
            (c.acctOrEmpty p.key).data := hj ▸ slotSameData j ⟨nd j, hwrj⟩ (hj ▸ ne0) (hj ▸ ne1) rbj unchj
        exact ⟨by simp only [ins_timing_eq hk, hdataE], by rw [hdataE]⟩
      · exact ⟨timing_eq_of_frame outside hslot, poolKind_eq_of_frame outside hslot⟩
    · have hro := commitTx_readOnly_eq c metas signers final (Bool.eq_false_iff.mpr hwr)
      exact ⟨timing_eq_of_acct_eq hro, by simp only [Chain.acctOrEmpty, hro]⟩

end Percolator.Verify.AbstractSameSlotPoolInsCpi

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractSameSlotPoolInsCpi."

#print axioms Percolator.Verify.AbstractSameSlotPoolInsCpi.ins_liq_cpi_same_slot_frame
