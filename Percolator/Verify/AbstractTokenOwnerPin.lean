import Percolator.Verify.AbstractTokenOwnerPinCore
import Percolator.Verify.AbstractTokenOwnerPinReward
import Percolator.Verify.AbstractRewardFullTraceD
import LeanSVM.Verify.Hygiene

/-!
Issue #126 (Leaf — SubmitBid & unified Token Owner Pin exports): proves `reward_submitBid_ownerPin`
through the clock and receipt writes using `AbstractRewardFullTrace.bidTransferBody` and
`AbstractTokenOwnerPinCore.percolatorVault_insurance_reward_transfer_ownerPin`, and imports all
Core, CPI-invocation, and RewardModule owner-pin guarantees from `AbstractTokenOwnerPinCore` and
`AbstractTokenOwnerPinReward`.
-/

namespace Percolator.Verify.AbstractTokenOwnerPin

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.Verify.DoStep
open LeanSVM.CPI LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto
open Percolator.Core Percolator.Verify.AbstractRewardFullTrace
open Percolator.Verify.AbstractTokenOwnerPinCore Percolator.Verify.AbstractTokenOwnerPinReward

private theorem hdrPres {s t : SvmState} {a : AccountView} (w : WireAuto.CpiBufAuto.inAccMem a 88)
    (same : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x) :
    accKey t a = accKey s a ∧ accOwner t a = accOwner s a :=
  have valid : SpanValid a 88 := w
  have k := valid.field_noWrap (off := ABI.accKeyOffset) (w := 32) (by decide)
  have o := valid.field_noWrap (off := ABI.accOwnerOffset) (w := 32) (by decide)
  ⟨readPubkey_eq_of_memEqRange k.2.1 fun x hx => same x (Nat.le_trans k.2.2 hx.1),
   readPubkey_eq_of_memEqRange o.2.1 fun x hx => same x (Nat.le_trans o.2.2 hx.1)⟩

private theorem bidXfer_ownerPin {s t : SvmState} {tok src mint dst auth : AccountView}
    {amount : UInt64} {decimals : UInt8}
    (policy : CpiPolicyAgaveToken2022 (bytesToPubkey s.callerProgramId) s.cpiHandler)
    (room : StackRoom s 377) (mems : ∀ a ∈ [tok, src, mint, dst, auth], WireAuto.CpiBufAuto.inAccMem a 88)
    (canonical : accKey s tok = splTokenProgId ∨ accKey s tok = splToken2022ProgId)
    (distinct : accKey s src ≠ accKey s dst)
    (run : tokenTransferChecked tok src mint dst auth amount decimals s = .ok () t) :
    OwnerPin s mint dst tok := by
  unfold tokenTransferChecked at run
  svm_symexec run 5
  change SplTokenSpecs.mirrorExecTransferChecked tok accs4 amount decimals 0 s₅ = .ok () t at run
  rw [mirrorBidTransfer_eq, show s₅.readU64 (accs4 + 0) = src by svm_pres_close,
    show s₅.readU64 (accs4 + 8) = mint by svm_pres_close, show s₅.readU64 (accs4 + 16) = dst by svm_pres_close,
    show s₅.readU64 (accs4 + 24) = auth by svm_pres_close] at run
  have sc : MemStackOr s s₅ (fun _ => False) := by svm_pres_close
  have r5 : StackRoom s₅ 345 := (by svm_pres_close : StackStep s s₅ 32).room_after room
  let buf := s₅.stackSp - 344
  let L := metasFirstLayout buf (bidTransferEntries src mint dst auth) [src, mint, dst, auth] 0 0
  obtain ⟨alloc, bg, sc0⟩ := CpiScratchBudget.alloc_frame (reserve := 344) (by decide)
    (r5.mono (by decide)) (UInt64.lt_iff_toNat_lt.mpr r5.1)
  have fits : L.Fits buf s₅.stackSp := bg.fits_metasFirst (by decide : 40 + 16 * 4 + 56 * 4 ≤ 344)
    (by decide : 4 ≤ 255) (by decide : 4 ≤ 255)
  unfold bidTransferBody at run
  obtain ⟨b, v, ha, run⟩ := (bind_ok_iff ..).mp run
  cases alloc.symm.trans ha
  obtain ⟨_, u, marshal, run⟩ := (bind_ok_iff ..).mp run
  unfold bidTransferMarshal at marshal
  obtain ⟨_, s1, op, marshal⟩ := (bind_ok_iff ..).mp marshal
  obtain ⟨_, s2, amt, marshal⟩ := (bind_ok_iff ..).mp marshal
  obtain ⟨_, s3, dec, marshal⟩ := (bind_ok_iff ..).mp marshal
  have sc1 := sc0.step_storeU8 ((u64_add_0 (buf + 328)).symm ▸ bg.fit (k := 328) (w := 1) (by decide)) op
  have sc2 := sc1.step_storeU64 ((UInt64.add_assoc buf 328 1).symm ▸ bg.fit (k := 329) (w := 8) (by decide)) amt
  have sc3 := sc2.step_storeU8 ((UInt64.add_assoc buf 328 9).symm ▸ bg.fit (k := 337) (w := 1) (by decide)) dec
  obtain ⟨_, sM, metas, marshal⟩ := (bind_ok_iff ..).mp marshal
  obtain ⟨_, sI, infos, instruction⟩ := (bind_ok_iff ..).mp marshal
  obtain ⟨wire, mPtrEq, scratch, outside⟩ := bg.marshal_metasFirst_within (L := L) (wAll := 328) (kM := 40) (kI := 104)
    (wM := 64) (wI := 224) tok ⟨buf + 328, 10⟩ fits sc3
    (fun a ha => AccWindow.of_inAccMem88 (mems a (List.mem_cons_of_mem tok ha)))
    rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) metas infos instruction
  have hdr (a : AccountView) (ha : a ∈ [tok, src, mint, dst, auth]) :
      accKey u a = accKey s a ∧ accOwner u a = accOwner s a :=
    hdrPres (mems a ha) fun x hx => (scratch.agreeAccMem r5.2 x hx).trans (sc x (by
      simp only [stackOrRegion, or_false]
      omega))
  have prog : readPubkey u (L.call.inv u).progKeyPtr = accKey s tok :=
    wire.programPtr ▸ (hdr tok (by simp)).1
  have canon : isSplTokenV1Inv u.mem (L.call.inv u) ∨ isToken2022Inv u.mem (L.call.inv u) :=
    canonical.elim (fun h => Or.inl ((isSplTokenV1Inv_iff_readPubkey u _).mpr (prog.trans h)))
      (fun h => Or.inr ((isProgInv_iff_readPubkey splToken2022ProgId u _).mpr (prog.trans h)))
  have bounds := bg.fit0 (by decide : 344 ≤ 344)
  have b328 := bg.off_toNat (k := 328) (by decide)
  have b329 := bg.off_toNat (k := 329) (by decide)
  have b337 := bg.off_toNat (k := 337) (by decide)
  change (buf + 328).toNat = buf.toNat + 328 at b328
  change (buf + 329).toNat = buf.toNat + 329 at b329
  change (buf + 337).toNat = buf.toNat + 337 at b337
  change buf.toNat ≤ buf.toNat ∧ buf.toNat + 344 ≤ s₅.stackSp.toNat at bounds
  have eight : (8 : UInt64).toNat = 8 := rfl
  have lim : s₅.stackSp.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt r5.2 (by decide)
  have op12 : u.mem (buf + 328) = 12 := by
    simp only [UInt64.add_zero] at outside
    rw [outside _ (by
      unfold inSpanNat
      rw [b328]
      dsimp only [buf]
      omega)]
    rw [show s3 = s2.writeU8 (buf + 337) decimals by simpa [u64_add_assoc] using SplTokenSpecs.storeU8_ok_elim dec,
      show s2 = s1.writeU64 (buf + 329) amount by simpa [u64_add_assoc] using SplTokenSpecs.storeU64_ok_elim amt,
      show s1 = { s₅ with stackSp := buf }.writeU8 (buf + 328) 12 by simpa using SplTokenSpecs.storeU8_ok_elim op,
      mem_writeU8_ne _ _ _ _ (fun eq => by
        have := congrArg UInt64.toNat eq
        rw [b328, b337] at this
        omega),
      mem_writeU64_outside_span _ _ _ _ (by
        rw [b329]
        omega) (fun h => by
        unfold inSpan at h
        rw [b328, b329] at h
        omega), mem_writeU8_same]
  have pol : CpiPolicyAgaveToken2022 (bytesToPubkey u.callerProgramId) u.cpiHandler := by
    rw [scratch.handler, scratch.caller, show s₅.cpiHandler = s.cpiHandler by svm_pres_close,
      show s₅.callerProgramId = s.callerProgramId by svm_pres_close]
    exact policy
  have hInfos : (L.call.inv u).infos =
      [expectedCpiInfo s₅ (buf + 104) src, expectedCpiInfo s₅ (buf + 104 + 56) mint,
        expectedCpiInfo s₅ (buf + 104 + 56 + 56) dst,
        expectedCpiInfo s₅ (buf + 104 + 56 + 56 + 56) auth] := by
    have hWI := wire.infos
    dsimp only [L, metasFirstLayout, CpiBufLayout.call, bidTransferEntries, List.length_cons,
      List.length_nil] at hWI
    simp only [Nat.reduceAdd, Nat.reduceMul, UInt64.reduceOfNat, expectedCpiInfosList] at hWI
    exact hWI
  have hMPtr : (L.call.inv u).metasPtr = buf + 40 := mPtrEq
  have hMLen : (L.call.inv u).metasLen = 4 := UInt64.toNat_inj.mp (by
    have hL := congrArg List.length wire.metas
    rw [decodeCpiMetas_length] at hL
    exact hL)
  have hMetas := congrArg (List.map CpiAccountMeta.pubkeyPtr) wire.metas
  have hM4 : (4 : UInt64).toNat = 4 := rfl
  rw [hMPtr, hMLen, hM4] at hMetas
  dsimp only [L, metasFirstLayout] at hMetas
  unfold decodeCpiMetas bidTransferEntries at hMetas
  unfold decodeCpiMetas at hMetas
  unfold decodeCpiMetas at hMetas
  unfold decodeCpiMetas at hMetas
  unfold decodeCpiMetas at hMetas
  dsimp only at hMetas
  simp only [expectedCpiMetasList, expectedCpiMeta, List.map_cons, List.map_nil, List.cons.injEq] at hMetas
  obtain ⟨hm0, hm1, hm2, hm3⟩ := hMetas
  rw [← hMPtr] at hm0 hm1 hm2 hm3
  have hMPtrNe : (L.call.inv u).metasPtr ≠ 0 := by
    rw [hMPtr]
    intro hZ
    have := congrArg UInt64.toNat hZ
    have b40 := bg.off_toNat (k := 40) (by decide)
    change (buf + 40).toNat = buf.toNat + 40 at b40
    change (buf + 40).toNat = 0 at this
    omega
  have hResolved : isSplTokenV1Inv u.mem (L.call.inv u) →
      ∃ auth', resolveDefaultCpiInfos u.mem (L.call.inv u) =
        some [expectedCpiInfo s₅ (buf + 104) src, expectedCpiInfo s₅ (buf + 104 + 56) mint,
          expectedCpiInfo s₅ (buf + 104 + 56 + 56) dst, auth'] := by
    intro classic
    have defRun : defaultCpiHandler u.mem (L.call.inv u) = (0, proposal L.call u) :=
      (pol.1.1 u.mem (L.call.inv u) (Or.inl classic)).symm.trans (signedCall_of_checked run).success
    obtain ⟨dst', auth', _, hNeFn, _, _, _, hRes⟩ :=
      SplTokenSpecs.resolveDefaultCpiInfos_splTransferChecked_of_metas4 u.mem (proposal L.call u)
        (L.call.inv u) (expectedCpiInfo s₅ (buf + 104) src) (expectedCpiInfo s₅ (buf + 104 + 56) mint)
        (expectedCpiInfo s₅ (buf + 104 + 56 + 56) dst)
        (expectedCpiInfo s₅ (buf + 104 + 56 + 56 + 56) auth)
        classic (wire.dataLen ▸ UInt64.le_refl _) (wire.dataPtr ▸ op12) hInfos hMLen hMPtrNe
        hm0 hm1 hm2 hm3.1 defRun
    have hNe : memEq32 u.mem (expectedCpiInfo s₅ (buf + 104) src).keyPtr
        (expectedCpiInfo s₅ (buf + 104 + 56 + 56) dst).keyPtr = false := by
      rw [Bool.eq_false_iff]
      intro hEq
      have hPub := (memEq32_iff_readPubkey u _ _).mp hEq
      exact distinct ((hdr src (by simp)).1.symm.trans (hPub.trans (hdr dst (by simp)).1))
    exact ⟨auth', hNeFn hNe ▸ hRes⟩
  have pin := (percolatorVault_insurance_reward_transfer_ownerPin pol canon (wire.dataLen ▸ UInt64.le_refl _)
    (wire.dataPtr ▸ op12) hInfos hResolved (signedCall_of_checked run).success).2
  change readPubkey u (L.call.inv u).progKeyPtr = accOwner u mint ∧ accOwner u mint = accOwner u dst at pin
  rwa [prog, (hdr mint (by simp)).2, (hdr dst (by simp)).2] at pin

private theorem copyMeta (d s : Ptr) : SvmMetaPres (pubkeyCopy d s) :=
  SvmMetaPres.bind (SvmMetaPres.rawLoadU64 s) fun _ => SvmMetaPres.bind (SvmMetaPres.rawStoreU64 d _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.rawLoadU64 (s + 8)) fun _ => SvmMetaPres.bind (SvmMetaPres.rawStoreU64 (d + 8) _)
      fun _ => SvmMetaPres.bind (SvmMetaPres.rawLoadU64 (s + 16)) fun _ =>
        SvmMetaPres.bind (SvmMetaPres.rawStoreU64 (d + 16) _) fun _ =>
          SvmMetaPres.bind (SvmMetaPres.rawLoadU64 (s + 24)) fun _ => SvmMetaPres.rawStoreU64 (d + 24) _

private theorem clockMeta : SvmMetaPres RewardModule.getSlot :=
  SvmMetaPres.bind (SvmMetaPres.stackAlloc 40) fun _ => SvmMetaPres.bind (SvmMetaPres.sysGetClock _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.require _ _) fun _ => SvmMetaPres.loadU64 _ _

/-- SubmitBid success pins the entry-state target headers through the clock and receipt writes. -/
theorem reward_submitBid_ownerPin {input : Ptr} {s t : SvmState}
    {n : UInt64} {cfg ep rc bidder src escrow mint tok : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : parseIxOnly input s = .ok (n, cfg, ix, pid) s)
    (c1 : AccountView.nextCursor cfg s = .ok ep s) (c2 : AccountView.nextCursor ep s = .ok rc s)
    (c3 : AccountView.nextCursor rc s = .ok bidder s) (c4 : AccountView.nextCursor bidder s = .ok src s)
    (c5 : AccountView.nextCursor src s = .ok escrow s) (c6 : AccountView.nextCursor escrow s = .ok mint s)
    (c7 : AccountView.nextCursor mint s = .ok tok s)
    (policy : CpiPolicyAgaveToken2022 (bytesToPubkey s.callerProgramId) s.cpiHandler)
    (room : StackRoom s 417) (windows : ∀ a ∈ [tok, src, mint, escrow, bidder], WireAuto.CpiBufAuto.inAccMem a 88)
    (canonical : accKey s tok = splTokenProgId ∨ accKey s tok = splToken2022ProgId)
    (receipt : SpanValid rc.dataPtr 120)
    (disjoint : ∀ a ∈ [tok, src, mint, escrow, bidder], ∀ x, inSpanNat a 88 x → ¬ inSpan rc.dataPtr 120 x)
    (run : RewardModule.handleSubmitBid input s = .ok () t) :
    OwnerPin s mint escrow tok ∧ (accOwner s escrow = splTokenProgId → accKey s tok = splTokenProgId) := by
  unfold RewardModule.handleSubmitBid RewardModule.checkRewardCfg RewardModule.checkEpochAcc at run
  simp only [bind_assoc] at run
  svm_symexec run
  cases parse.symm.trans hparse
  cases c1.symm.trans hcursor
  cases c2.symm.trans hcursor_1
  cases c3.symm.trans hcursor_2
  cases c4.symm.trans hcursor_3
  cases c5.symm.trans hcursor_4
  cases c6.symm.trans hcursor_5
  cases c7.symm.trans hcursor_6
  obtain ⟨slot, clock, clockRun, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨clockFrame, clockStack⟩ := getSlot_frame (room.mono (by decide)) clockRun
  have afterRoom : StackRoom clock 377 := clockStack.room_after room
  svm_symexec run
  have finish {pre post : SvmState} {amt : UInt64} {dec : UInt8}
      (fr : MemStackOr s pre (inSpan rc.dataPtr 120)) (pr : StackRoom pre 377)
      (hh : pre.cpiHandler = s.cpiHandler) (hc : pre.callerProgramId = s.callerProgramId)
      (distinct : accKey s src ≠ accKey s escrow)
      (tr : tokenTransferChecked tok src mint escrow bidder amt dec pre = .ok () post) :
      OwnerPin s mint escrow tok ∧ (accOwner s escrow = splTokenProgId → accKey s tok = splTokenProgId) := by
    have hd (a : AccountView) (ha : a ∈ [tok, src, mint, escrow, bidder]) :
        accKey pre a = accKey s a ∧ accOwner pre a = accOwner s a := by
      have kp (off : UInt64) (fit : off.toNat + 32 ≤ 88) : readPubkey pre (a + off) = readPubkey s (a + off) := by
        have valid : SpanValid a 88 := windows a ha
        have f := valid.field_noWrap (off := off) (w := 32) fit
        exact readPubkey_eq_of_memEqRange f.2.1 fun x hx => fr x fun bad =>
          have ins : inSpanNat a 88 x := valid.inSpan_sub fit hx
          disjoint a ha x ins (bad.resolve_left fun lo => by
            have := (windows a ha).1
            unfold inSpanNat at ins
            omega)
      exact ⟨kp ABI.accKeyOffset (by decide), kp ABI.accOwnerOffset (by decide)⟩
    have pin := bidXfer_ownerPin (by rwa [hh, hc]) pr windows (by rwa [(hd tok (by simp)).1])
      (by rwa [(hd src (by simp)).1, (hd escrow (by simp)).1]) tr
    unfold OwnerPin at pin
    rw [(hd tok (by simp)).1, (hd mint (by simp)).2, (hd escrow (by simp)).2] at pin
    exact ⟨pin, OwnerPin.classic pin⟩
  have distinct : accKey s src ≠ accKey s escrow := by
    have clkKey (a : AccountView) (ha : a ∈ [tok, src, mint, escrow, bidder]) :
        readPubkey clock a.keyPtr = accKey s a := by
      have valid : SpanValid a 88 := windows a ha
      have f := valid.field_noWrap (off := ABI.accKeyOffset) (w := 32) (by decide)
      exact readPubkey_eq_of_memEqRange f.2.1 fun x hx => clockFrame.mem x fun bad =>
        bad.elim (fun lt => by
          have hLo : STACK_MEM_HI.toNat ≤ a.toNat := (windows a ha).1
          have hIn : a.toNat ≤ x.toNat := (valid.inSpan_sub (by decide) hx).1
          have hHi := room.2
          omega) id
    rw [clkKey src (by simp), clkKey escrow (by simp)] at hreq_18
    exact hreq_18
  rcases (do_ite_ok_iff ..).mp run with ⟨_, fresh⟩ | ⟨_, topup⟩
  · svm_symexec fresh 8
    svm_symexec fresh 2
    obtain ⟨_, _, tr, _⟩ := (bind_ok_iff ..).mp fresh
    apply finish (by svm_pres_close)
      ((by svm_pres_close : StackStep clock clock₆ 0).room_after afterRoom) _ _ distinct tr
    · subst clock₆ clock₂
      exact (copyMeta _ _).cpiHandler hcopy_2 |>.trans ((copyMeta _ _).cpiHandler hcopy_1 |>.trans
        ((copyMeta _ _).cpiHandler hcopy |>.trans ((zeroWords_metaPres _ _ _).cpiHandler hzero |>.trans
          (clockMeta.cpiHandler clockRun))))
    · subst clock₆ clock₂
      exact (copyMeta _ _).callerProgramId hcopy_2 |>.trans ((copyMeta _ _).callerProgramId hcopy_1 |>.trans
        ((copyMeta _ _).callerProgramId hcopy |>.trans ((zeroWords_metaPres _ _ _).callerProgramId hzero |>.trans
          (clockMeta.callerProgramId clockRun))))
  · svm_symexec topup 9
    svm_symexec topup 2
    obtain ⟨_, _, tr, _⟩ := (bind_ok_iff ..).mp topup
    exact finish (by svm_pres_close) afterRoom (clockMeta.cpiHandler clockRun)
      (clockMeta.callerProgramId clockRun) distinct tr

end Percolator.Verify.AbstractTokenOwnerPin

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractTokenOwnerPin."
