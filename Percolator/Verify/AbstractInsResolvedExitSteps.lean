import Percolator.Verify.AbstractInsResolvedExitFixture
import LeanSVM.Verify.WitnessAuto
import LeanSVM.Verify.WitnessExecTactic
import LeanSVM.Verify.Hygiene
/-! # Concrete 5-Stage Steps: Helpers + Stages 1, 3a, 3b, 3c, 4 (Issue #163) -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractInsResolvedExitSteps
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WitnessAuto LeanSVM.Verify.WitnessExecTactic
open Percolator Percolator.Core Percolator.InsuranceModule
open Percolator.Verify.TypedInsDelayedExitFixture Percolator.Verify.AbstractInsResolvedExitFixture
def acctEqb (a b : ChainAcct) : Bool :=
  a.key == b.key && a.owner == b.owner && a.lamports == b.lamports &&
    a.data.data == b.data.data && a.executable == b.executable
theorem acctEqb_eq {a b : ChainAcct} (h : acctEqb a b = true) : a = b := by
  rcases a with ⟨k1, o1, l1, ⟨d1⟩, e1⟩
  rcases b with ⟨k2, o2, l2, ⟨d2⟩, e2⟩
  simp only [acctEqb, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  rfl
def optAcctEqb : Option ChainAcct → Option ChainAcct → Bool
  | none, none => true | some a, some b => acctEqb a b | _, _ => false
theorem optAcctEqb_eq {a b : Option ChainAcct} (h : optAcctEqb a b = true) : a = b := by
  match a, b with
  | none, none => rfl
  | some _, some _ => exact congrArg some (acctEqb_eq h)
  | none, some _ | some _, none => exact Bool.noConfusion h
theorem commitTx_eq_target {c target : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {sPost : SvmState}
    (hSl : (commitTx c metas sg sPost).slot = target.slot)
    (hWrt : ∀ k, metaIsWritable metas k = true → (commitTx c metas sg sPost).accts k = target.accts k)
    (hClean : ∀ k, metaIsWritable metas k = false → c.accts k = target.accts k)
    (hEst : (commitTx c metas sg sPost).epochStartTimestamp = target.epochStartTimestamp := by rfl)
    (hEp : (commitTx c metas sg sPost).epoch = target.epoch := by rfl)
    (hLse : (commitTx c metas sg sPost).leaderScheduleEpoch = target.leaderScheduleEpoch := by rfl)
    (hUt : (commitTx c metas sg sPost).unixTimestamp = target.unixTimestamp := by rfl)
    (hRent : (commitTx c metas sg sPost).rent = target.rent := by rfl) : commitTx c metas sg sPost = target := by
  have hAccts : ∀ k, (commitTx c metas sg sPost).accts k = target.accts k := fun k => by
    cases hw : metaIsWritable metas k with
    | true => exact hWrt k hw
    | false => exact (TypedWithdrawQueueNiAgave.receipt_readOnly_frame c metas sg sPost (rKey := k) fun m hm hmw heq =>
        Bool.noConfusion ((List.any_eq_true.mpr ⟨m, hm, by simp only [heq, hmw, beq_self_eq_true, Bool.and_self]⟩ :
          metaIsWritable metas k = true).symm.trans hw)).trans (hClean k hw)
  cases c
  cases target
  dsimp only at hSl hEst hEp hLse hUt hRent hAccts
  subst hSl hEst hEp hLse hUt hRent
  have hFun : _ = _ := funext hAccts
  subst hFun
  rfl
theorem metaIsWritable_mem_dirty {metas : List TxAccMeta} {dirty : List Pubkey} {k : Pubkey}
    (hSub : metas.all (fun m => !m.isWritable || dirty.contains m.key) = true)
    (hw : metaIsWritable metas k = true) : k ∈ dirty := by
  obtain ⟨m, hm, hmk⟩ := List.any_eq_true.mp hw
  simp only [Bool.and_eq_true, beq_iff_eq] at hmk
  have hM := List.all_eq_true.mp hSub m hm
  simp only [hmk.2, Bool.not_true, Bool.false_or] at hM
  exact hmk.1 ▸ List.mem_of_elem_eq_true hM
theorem metaIsWritable_false_ne {metas : List TxAccMeta} {k target : Pubkey}
    (hw : metaIsWritable metas k = false) (ht : metaIsWritable metas target = true) :
    k ≠ target := fun eq => Bool.noConfusion ((eq ▸ hw).symm.trans ht)
theorem rChainOf_ro {metas : List TxAccMeta} {k : Pubkey} (hw : metaIsWritable metas k = false)
    {d1 m1 p1 a1 b1 da1 sb1 v1 w1 l1 d2 m2 p2 a2 b2 da2 sb2 v2 w2 l2 : List BufPiece}
    (hd : d1 = d2 ∨ metaIsWritable metas fDexKey = true) (hm : m1 = m2 ∨ metaIsWritable metas fMktKey = true)
    (hp : p1 = p2 ∨ metaIsWritable metas fInsPool = true) (ha : a1 = a2 ∨ metaIsWritable metas fRecA = true)
    (hb : b1 = b2 ∨ metaIsWritable metas fRecB = true) (hda : da1 = da2 ∨ metaIsWritable metas fDestA = true)
    (hsb : sb1 = sb2 ∨ metaIsWritable metas fSrcB = true) (hv : v1 = v2 ∨ metaIsWritable metas fVaultKey = true)
    (hwf : w1 = w2 ∨ metaIsWritable metas rPflW = true) (hl : l1 = l2 ∨ metaIsWritable metas rPflL = true) :
    (rChainOf 2900 d1 m1 p1 a1 b1 da1 sb1 v1 w1 l1).accts k =
      (rChainOf 2900 d2 m2 p2 a2 b2 da2 sb2 v2 w2 l2).accts k :=
  let f {x y t} (h : x = y ∨ metaIsWritable metas t = true) :=
    h.elim Or.inl fun z => Or.inr (metaIsWritable_false_ne hw z)
  rChainOf_accts_eq_of_ne 2900 2900 d1 m1 p1 a1 b1 da1 sb1 v1 w1 l1 d2 m2 p2 a2 b2 da2 sb2 v2 w2 l2
    (f hd) (f hm) (f hp) (f ha) (f hb) (f hda) (f hsb) (f hv) (f hwf) (f hl)
def checkSlot (s : SvmState) (ptr : Ptr) (own : Pubkey) (lamp : UInt64) (pcs : List BufPiece) (n : Nat) : Bool :=
  readPubkey s (AccountView.ownerPtr ptr) == own && s.readU64 (ptr + ABI.accLamportsOffset) == lamp &&
  s.readU64 (ptr + ABI.accDataLenOffset) == UInt64.ofNat n &&
  (List.range n).all (fun i => s.mem (AccountView.dataPtr ptr + UInt64.ofNat i) == readPieces pcs i)
theorem readChainAcctFromSlot_eq_of_checkSlot {s : SvmState} {k own : Pubkey} {ptr : Ptr} {lamp : UInt64}
    {pcs : List BufPiece} {n : Nat} (hChk : checkSlot s ptr own lamp pcs n = true)
    (hLen : piecesLen pcs = n) (hLt : n < 2 ^ 64) :
    readChainAcctFromSlot s k ptr false = mkAcct k own lamp (baOfPieces pcs) := by
  simp only [checkSlot, Bool.and_eq_true, beq_iff_eq] at hChk
  obtain ⟨⟨⟨hOwn, hLamp⟩, hDLen⟩, hBytes⟩ := hChk
  simp only [readChainAcctFromSlot, mkAcct, hOwn, hLamp,
    hDLen ▸ UInt64.toNat_ofNat'.trans (Nat.mod_eq_of_lt hLt)]
  congr 1
  rcases hA : readByteArray s (AccountView.dataPtr ptr) n with ⟨da⟩
  rcases hB : baOfPieces pcs with ⟨db⟩
  have hSzA : da.size = n := by simpa only [ByteArray.size, hA] using readByteArray_size s (AccountView.dataPtr ptr) n
  have hSzB : db.size = n := by simpa only [ByteArray.size, hB, hLen] using baOfPieces_size pcs
  refine congrArg ByteArray.mk (Array.ext (hSzA.trans hSzB.symm) fun i h1 h2 => ?_)
  have hFin := (byteArrayRead_readByteArray s (AccountView.dataPtr ptr) n i (hSzA ▸ h1)).trans
    ((beq_iff_eq.mp (List.all_eq_true.mp hBytes i (List.mem_range.mpr (hSzA ▸ h1)))).trans
      (byteArrayRead_baOfPieces pcs i).symm)
  unfold byteArrayRead at hFin
  simp only [ByteArray.size, hA, hB, h1, h2, ↓reduceDIte] at hFin
  exact hFin
private abbrev zipDP (pcs : List (List BufPiece × Nat)) (sps : List SerializedAccSpec) :=
  List.zipWith (fun pn s => (pn.1, pn.2, s)) pcs sps
private theorem rChainOf_ro_dmw {d1 d2 m1 m2 w1 w2 p a b da sb v l : List BufPiece}
    {metas : List TxAccMeta} {k : Pubkey} (hw : metaIsWritable metas k = false)
    (hd : metaIsWritable metas fDexKey = true) (hm : metaIsWritable metas fMktKey = true)
    (hwf : metaIsWritable metas rPflW = true) :
    (rChainOf 2900 d1 m1 p a b da sb v w1 l).accts k = (rChainOf 2900 d2 m2 p a b da sb v w2 l).accts k :=
  rChainOf_ro hw (Or.inr hd) (Or.inr hm) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    (Or.inl rfl) (Or.inr hwf) (Or.inl rfl)
private def s1Sps : List SerializedAccSpec :=
  [mkSpec fInsPool fModProg false false false 168, mkSpec fRecA fModProg false true false 136,
   mkSpec fOwnerA systemProgId true false false 0, mkSpec fMktKey fCoreProg false false false 464]
private def s1Dp := zipDP [(rPoolPieces 0 1 3000, 168), (rRecA0Pieces, 136), ([], 0), (rMkt0Pieces, 464)] s1Sps
private def s1Fast : SvmState :=
  fastSerializeTxWithCpi rChain0 s1Sps s1Dp 4 (totalAccsBytes s1Sps) rIxReq fModProg defaultCpiHandler
theorem stage1_request_withdraw : ∃ s1, InsuranceModule.dispatch ACC_MEM_LO
    (serializeTxWithCpi rChain0 rMetasReq rSgReq rIxReq fModProg defaultCpiHandler) = .ok () s1 ∧
    commitTx rChain0 rMetasReq rSgReq s1 = rChain1 := by
  have hFast := fastSerializeMem_eq_serializeTxWithCpi rChain0 rMetasReq rSgReq rIxReq fModProg defaultCpiHandler s1Sps
    s1Dp 4 (totalAccsBytes s1Sps) (by decide +kernel) (by decide)
    (fun j _ _ => match j with | 0 | 1 | 2 | 3 => ⟨rfl, rfl, rfl⟩) (by decide) rfl
  obtain ⟨_, s1, hDisp, hRec⟩ := of_stepOkPred (by decide +kernel : stepOkPred (InsuranceModule.dispatch ACC_MEM_LO
    s1Fast) (fun _ s => optAcctEqb ((commitTx rChain0 rMetasReq rSgReq s).accts fRecA) (rChain1.accts fRecA)) = true)
  refine ⟨s1, hFast.symm ▸ hDisp, commitTx_eq_target rfl (fun k hw => ?_) (fun k hw => rChainOf_ro hw (Or.inl rfl)
    (Or.inl rfl) (Or.inl rfl) (Or.inr (by decide +kernel)) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    (Or.inl rfl) (Or.inl rfl))⟩
  rw [List.mem_singleton.mp (metaIsWritable_mem_dirty (dirty := [fRecA]) (by decide +kernel) hw)]
  exact optAcctEqb_eq hRec
private abbrev SlotEntry := Nat × Pubkey × Pubkey × List BufPiece × Nat
private def metaChecks (c : Chain) (metas : List TxAccMeta) (specs : List SerializedAccSpec)
    (es : List SlotEntry) : Bool :=
  (txAccSpecs c metas [] == specs) && metas.all (fun m => !m.isWritable || es.any fun e => e.2.1 == m.key) &&
  es.all fun (j, k, _, pcs, n) => decide (j < metas.length ∧ j < specs.length ∧ piecesLen pcs = n ∧ n < 2 ^ 64) &&
    (metas[j]?.map TxAccMeta.key == some k) && (specs[j]?.map SerializedAccSpec.isDup == some false) &&
    (specs[j]?.map SerializedAccSpec.isExecutable == some 0)
private def slotsTgt (target : Chain) : List SlotEntry → Prop
  | [] => True
  | e :: es => target.accts e.2.1 = some (mkAcct e.2.1 e.2.2.1 10000000 (baOfPieces e.2.2.2.1)) ∧ slotsTgt target es
private theorem slotsTgt_mem {t : Chain} {es : List SlotEntry} (h : slotsTgt t es) {e} (he : e ∈ es) :
    t.accts e.2.1 = some (mkAcct e.2.1 e.2.2.1 10000000 (baOfPieces e.2.2.2.1)) := by
  induction es with
  | nil => cases he
  | cons _ _ ih =>
    rcases List.mem_cons.mp he with rfl | hr
    · exact h.1
    · exact ih h.2 hr
private theorem core_stage_of_check {c target : Chain} {metas : List TxAccMeta} {ix : ByteArray}
    (specs : List SerializedAccSpec) (fast : SvmState) (es : List SlotEntry)
    (hNd : (metas.map TxAccMeta.key).Nodup) (hMeta : metaChecks c metas specs es = true)
    (hFast : serializeTx c metas [] ix fCoreProg = fast) (hTgt : slotsTgt target es)
    (hExec : stepOkPred (Core.dispatch ACC_MEM_LO fast)
      (fun _ s => es.all fun (j, _, own, ps, n) => checkSlot s (accPtr ACC_MEM_LO specs j) own 10000000 ps n) = true)
    (hClean : ∀ k, metaIsWritable metas k = false → c.accts k = target.accts k)
    (hSl : c.slot = target.slot := by rfl) (hEst : c.epochStartTimestamp = target.epochStartTimestamp := by rfl)
    (hEp : c.epoch = target.epoch := by rfl) (hLse : c.leaderScheduleEpoch = target.leaderScheduleEpoch := by rfl)
    (hUt : c.unixTimestamp = target.unixTimestamp := by rfl) (hRent : c.rent = target.rent := by rfl) :
    ∃ sPost, Core.dispatch ACC_MEM_LO (serializeTx c metas [] ix fCoreProg) = .ok () sPost ∧
      commitTx c metas [] sPost = target := by
  obtain ⟨_, sPost, hDisp, hSlots⟩ := of_stepOkPred hExec
  simp only [metaChecks, Bool.and_eq_true, beq_iff_eq] at hMeta
  obtain ⟨⟨hSpEq, hCover⟩, hEs⟩ := hMeta
  subst hSpEq
  refine ⟨sPost, hFast ▸ hDisp, commitTx_eq_target (by simpa [commitTx] using hSl) (fun k hw => ?_) hClean
    (by simpa [commitTx] using hEst) (by simpa [commitTx] using hEp) (by simpa [commitTx] using hLse)
    (by simpa [commitTx] using hUt) (by simpa [commitTx] using hRent)⟩
  obtain ⟨m, hm, hmk⟩ := List.any_eq_true.mp hw
  simp only [Bool.and_eq_true, beq_iff_eq] at hmk
  have hAny := List.all_eq_true.mp hCover m hm
  simp only [hmk.2, Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at hAny
  obtain ⟨⟨j, k', own, ps, n⟩, hIn, hkEq⟩ := hAny
  have hkK : k = k' := (hkEq.trans hmk.1).symm
  subst hkK
  have hEntry := List.all_eq_true.mp hEs _ hIn
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hEntry
  obtain ⟨⟨⟨⟨hjM, hjS, hPL, hLt⟩, hMK⟩, hDup⟩, hEx⟩ := hEntry
  rw [List.getElem?_eq_getElem hjS] at hDup hEx
  have hKeyJ : (metas[j]'hjM).key = k :=
    Option.some.inj (by simpa only [List.getElem?_eq_getElem hjM, Option.map_some] using hMK)
  have hLook := commitTx_slot_lookup c metas [] sPost hNd j hjM (hKeyJ.symm ▸ hw) (Option.some.inj hDup)
  rw [hKeyJ, Option.some.inj hEx] at hLook
  simp only [bne_self_eq_false] at hLook
  rw [hLook, readChainAcctFromSlot_eq_of_checkSlot (List.all_eq_true.mp hSlots _ hIn) hPL hLt,
    (slotsTgt_mem hTgt hIn).symm]
private theorem find_mkChain {l : List ChainAcct} (hNd : (l.map ChainAcct.key).Nodup) {a : ChainAcct} {k : Pubkey}
    (hk : a.key = k) (hMem : a ∈ l) : l.find? (fun x => x.key == k) = some a := by
  induction l with
  | nil => cases hMem
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hNd
    rcases List.mem_cons.mp hMem with rfl | hRest
    · simp only [List.find?, hk, beq_self_eq_true]
    · simp only [List.find?, beq_false_of_ne fun h => hNd.1 ⟨a, hRest, hk.trans h.symm⟩, ih hNd.2 hRest]
private theorem rChain_dirty (d m w l : List BufPiece) :
    let c := rChainOf 2900 d m (rPoolPieces 0 1 4000) rRecAReqPieces rRecBDepPieces (rTokPieces fOwnerA 100)
      (rTokPieces fOwnerB 4000) (rTokPieces fVaultKey 5520) w l
    c.accts fDexKey = some (mkAcct fDexKey fCoreProg 10000000 (baOfPieces d)) ∧
    c.accts fMktKey = some (mkAcct fMktKey fCoreProg 10000000 (baOfPieces m)) ∧
    c.accts rPflW = some (mkAcct rPflW fCoreProg 10000000 (baOfPieces w)) ∧
    c.accts rPflL = some (mkAcct rPflL fCoreProg 10000000 (baOfPieces l)) ∧
    c.accts fVaultKey = some (mkAcct fVaultKey splTokenProgId 10000000 (baOfPieces (rTokPieces fVaultKey 5520))) ∧
    c.accts rTokLiq = some (mkAcct rTokLiq splTokenProgId 10000000 (baOfPieces (rTokPieces rOracle 0))) := by
  have hNd : ([fMktKey, fInsPool, fBufPool, fDexKey, fRecA, fOwnerA, fDestA, fRecB, fOwnerB, fSrcB,
      fMintKey, fVaultKey, splTokenProgId, fCoreProg, rPflW, rPflL, rTokLiq] : List Pubkey).Nodup := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [rChainOf, mkChain_accts]
    refine find_mkChain (by dsimp only [List.map, mkAcct]
                            exact hNd) rfl (by simp only [List.mem_cons, or_true, true_or])
private def dmwSps : List SerializedAccSpec :=
  [mkSpec fDexKey fCoreProg false true false 136, mkSpec fMktKey fCoreProg false true false 464,
   mkSpec rPflW fCoreProg false true false 976]
private def s3aDp := zipDP [(rDexPieces 5520 1520 4000, 136), (rMkt2Pieces, 464), (rPflW0Pieces, 976)] dmwSps
private def s3aFast : SvmState := fastSerializeTx rChain2 dmwSps s3aDp 3 (totalAccsBytes dmwSps) rIxRef fCoreProg
private def s3aEs : List SlotEntry := [(0, fDexKey, fCoreProg, rDexPieces 5520 2291 3229, 136),
  (1, fMktKey, fCoreProg, rMkt3Pieces, 464), (2, rPflW, fCoreProg, rPflWRefPieces, 976)]
private theorem s3a_exec : stepOkPred (Core.dispatch ACC_MEM_LO s3aFast) (fun _ s => s3aEs.all fun (j, _, own, ps, n) =>
    checkSlot s (accPtr ACC_MEM_LO dmwSps j) own 10000000 ps n) = true := by decide +kernel
theorem stage3a_refresh_winner : ∃ s3, Core.dispatch ACC_MEM_LO
    (serializeTx rChain2 rMetasRef [] rIxRef fCoreProg) = .ok () s3 ∧ commitTx rChain2 rMetasRef [] s3 = rChain3 :=
  have hD := rChain_dirty (rDexPieces 5520 2291 3229) rMkt3Pieces rPflWRefPieces rPflL0Pieces
  core_stage_of_check dmwSps s3aFast s3aEs (by decide +kernel) (by decide +kernel)
    (fastSerializeMem_eq_serializeTx rChain2 rMetasRef [] rIxRef fCoreProg dmwSps s3aDp 3 (totalAccsBytes dmwSps)
      (by decide +kernel) rfl (fun j _ _ => match j with | 0 | 1 | 2 => ⟨rfl, rfl, rfl⟩) rfl rfl)
    ⟨hD.1, hD.2.1, hD.2.2.1, trivial⟩ s3a_exec fun k hw =>
    rChainOf_ro_dmw hw (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def s3bSps : List SerializedAccSpec :=
  [mkSpec fDexKey fCoreProg false true false 136, mkSpec fMktKey fCoreProg false true false 464,
   mkSpec rPflL fCoreProg false true false 976, mkSpec rTokLiq splTokenProgId false true false 165,
   mkSpec fMintKey splTokenProgId false false false 82, mkSpec fVaultKey splTokenProgId false true false 165,
   mkSpec splTokenProgId systemProgId false false true 0]
private def s3bDp := zipDP [(rDexPieces 5520 2291 3229, 136), (rMkt3Pieces, 464), (rPflL0Pieces, 976),
  (rTokPieces rOracle 0, 165), (rMintPieces, 82), (rTokPieces fVaultKey 5520, 165), ([], 0)] s3bSps
private def s3bFast : SvmState := fastSerializeTx rChain3 s3bSps s3bDp 7 (totalAccsBytes s3bSps) rIxLiq fCoreProg
private def s3bEs : List SlotEntry := [(0, fDexKey, fCoreProg, rDexPieces 5520 1571 3949, 136),
  (1, fMktKey, fCoreProg, rMkt4Pieces, 464), (2, rPflL, fCoreProg, rPflLLiqPieces, 976),
  (3, rTokLiq, splTokenProgId, rTokPieces rOracle 0, 165),
  (5, fVaultKey, splTokenProgId, rTokPieces fVaultKey 5520, 165)]
private theorem s3b_exec : stepOkPred (Core.dispatch ACC_MEM_LO s3bFast) (fun _ s => s3bEs.all fun (j, _, own, ps, n) =>
    checkSlot s (accPtr ACC_MEM_LO s3bSps j) own 10000000 ps n) = true := by decide +kernel
theorem stage3b_liquidate_bankrupt : ∃ s4, Core.dispatch ACC_MEM_LO
    (serializeTx rChain3 rMetasLiq [] rIxLiq fCoreProg) = .ok () s4 ∧ commitTx rChain3 rMetasLiq [] s4 = rChain4 :=
  have hD := rChain_dirty (rDexPieces 5520 1571 3949) rMkt4Pieces rPflWRefPieces rPflLLiqPieces
  core_stage_of_check s3bSps s3bFast s3bEs (by decide +kernel) (by decide +kernel)
    (fastSerializeMem_eq_serializeTx rChain3 rMetasLiq [] rIxLiq fCoreProg s3bSps s3bDp 7 (totalAccsBytes s3bSps)
      (by decide +kernel) rfl (fun j _ _ => match j with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => ⟨rfl, rfl, rfl⟩) rfl rfl)
    ⟨hD.1, hD.2.1, hD.2.2.2.1, hD.2.2.2.2.2, hD.2.2.2.2.1, trivial⟩ s3b_exec fun k hw =>
    rChainOf_ro hw (Or.inr (by decide +kernel)) (Or.inr (by decide +kernel)) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr (by decide +kernel))
private def s3cDp := zipDP [(rDexPieces 5520 1571 3949, 136), (rMkt4Pieces, 464), (rPflWRefPieces, 976)] dmwSps
private def s3cFast : SvmState := fastSerializeTx rChain4 dmwSps s3cDp 3 (totalAccsBytes dmwSps) rIxClr fCoreProg
private def s3cEs : List SlotEntry := [(0, fDexKey, fCoreProg, rDexPieces 5520 1571 3949, 136),
  (1, fMktKey, fCoreProg, rMkt5Pieces, 464), (2, rPflW, fCoreProg, rPflWClrPieces, 976)]
private theorem s3c_exec : stepOkPred (Core.dispatch ACC_MEM_LO s3cFast) (fun _ s => s3cEs.all fun (j, _, own, ps, n) =>
    checkSlot s (accPtr ACC_MEM_LO dmwSps j) own 10000000 ps n) = true := by decide +kernel
theorem stage3c_clear_dead_leg : ∃ s5, Core.dispatch ACC_MEM_LO
    (serializeTx rChain4 rMetasClr [] rIxClr fCoreProg) = .ok () s5 ∧ commitTx rChain4 rMetasClr [] s5 = rChain5 :=
  have hD := rChain_dirty (rDexPieces 5520 1571 3949) rMkt5Pieces rPflWClrPieces rPflLLiqPieces
  core_stage_of_check dmwSps s3cFast s3cEs (by decide +kernel) (by decide +kernel)
    (fastSerializeMem_eq_serializeTx rChain4 rMetasClr [] rIxClr fCoreProg dmwSps s3cDp 3 (totalAccsBytes dmwSps)
      (by decide +kernel) rfl (fun j _ _ => match j with | 0 | 1 | 2 => ⟨rfl, rfl, rfl⟩) rfl rfl)
    ⟨hD.1, hD.2.1, hD.2.2.1, trivial⟩ s3c_exec fun k hw =>
    rChainOf_ro_dmw hw (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def s4Sps : List SerializedAccSpec :=
  [mkSpec fDexKey fCoreProg false true false 136, mkSpec fMktKey fCoreProg false true false 464]
private def s4Dp := zipDP [(rDexPieces 5520 1571 3949, 136), (rMkt5Pieces, 464)] s4Sps
private def s4Fast : SvmState := fastSerializeTx rChain5 s4Sps s4Dp 2 (totalAccsBytes s4Sps) rIxRes fCoreProg
private def s4Es : List SlotEntry := [(0, fDexKey, fCoreProg, rDexPieces 5520 1571 3949, 136),
  (1, fMktKey, fCoreProg, rMkt6Pieces, 464)]
private theorem s4_exec : stepOkPred (Core.dispatch ACC_MEM_LO s4Fast) (fun _ s => s4Es.all fun (j, _, own, ps, n) =>
    checkSlot s (accPtr ACC_MEM_LO s4Sps j) own 10000000 ps n) = true := by decide +kernel
theorem stage4_resolve_market : ∃ s6, Core.dispatch ACC_MEM_LO
    (serializeTx rChain5 rMetasRes [] rIxRes fCoreProg) = .ok () s6 ∧ commitTx rChain5 rMetasRes [] s6 = rChain6 :=
  have hD := rChain_dirty (rDexPieces 5520 1571 3949) rMkt6Pieces rPflWClrPieces rPflLLiqPieces
  core_stage_of_check s4Sps s4Fast s4Es (by decide +kernel) (by decide +kernel)
    (fastSerializeMem_eq_serializeTx rChain5 rMetasRes [] rIxRes fCoreProg s4Sps s4Dp 2 (totalAccsBytes s4Sps)
      (by decide +kernel) rfl (fun j _ _ => match j with | 0 | 1 => ⟨rfl, rfl, rfl⟩) rfl rfl)
    ⟨hD.1, hD.2.1, trivial⟩ s4_exec fun k hw => rChainOf_ro hw (Or.inr (by decide +kernel))
      (Or.inr (by decide +kernel)) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
theorem s2_rChain2_accts :
    some (mkAcct fInsPool fModProg 10000000 (baOfPieces (rPoolPieces 0 1 4000))) = rChain2.accts fInsPool ∧
    some (mkAcct fRecB fModProg 10000000 (baOfPieces rRecBDepPieces)) = rChain2.accts fRecB ∧
    some (mkAcct fDexKey fCoreProg 10000000 (baOfPieces (rDexPieces 5520 1520 4000))) = rChain2.accts fDexKey ∧
    some (mkAcct fMktKey fCoreProg 10000000 (baOfPieces rMkt2Pieces)) = rChain2.accts fMktKey ∧
    some (mkAcct fSrcB splTokenProgId 10000000 (baOfPieces (rTokPieces fOwnerB 4000))) = rChain2.accts fSrcB ∧
    some (mkAcct fVaultKey splTokenProgId 10000000 (baOfPieces (rTokPieces fVaultKey 5520))) =
      rChain2.accts fVaultKey := by
  have hNd : ([fMktKey, fInsPool, fBufPool, fDexKey, fRecA, fOwnerA, fDestA, fRecB, fOwnerB, fSrcB,
      fMintKey, fVaultKey, splTokenProgId, fCoreProg, rPflW, rPflL, rTokLiq] : List Pubkey).Nodup := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [rChain2, rChainOf, mkChain_accts]
    exact (find_mkChain (by dsimp only [List.map, mkAcct]
                            exact hNd) rfl (by simp only [List.mem_cons, or_true, true_or])).symm
end Percolator.Verify.AbstractInsResolvedExitSteps
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsResolvedExitSteps."
