import Percolator.Verify.AbstractRewardDbCpiInv
/-! Default-handler inversion for `RewardModule.tokenBurnSigned`, excluding Token-2022 and bounding memory edits. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractRewardDbBurnInv
open LeanSVM Input Verify MathSpecs CPI DoStep TxForward SvmPeel CpiInvokeAuto Percolator RewardModule
open AbstractRewardDbSlots AbstractRewardDbCpiInv
private theorem settlementBurnMem_outside {mem : UInt64 → UInt8} {src mint : CpiAccountInfo} {amt x : UInt64}
    (h1 : ¬ inSpan (src.dataPtr + 64) 8 x) (h2 : ¬ inSpan (mint.dataPtr + 36) 8 x)
    (hs : (src.dataPtr + 64).toNat + 8 ≤ 2 ^ 64) (hm : (mint.dataPtr + 36).toNat + 8 ≤ 2 ^ 64) :
    AbstractRewardAccountCpiInputs.settlementBurnMem mem src mint amt x = mem x :=
  (memWriteU64_outside _ _ _ _ hm h2).trans (memWriteU64_outside _ _ _ _ hs h1)
theorem burnInv {m v : UInt64 → UInt8} {i : CpiInvocation} {x y z : CpiAccountInfo}
    (spl : isSplTokenV1Inv m i) (len : i.dataLen = 9) (op : m i.dataPtr = 8)
    (resolved : resolveDefaultCpiInfos m i = some [x, y, z]) (nd : memReadU32 m (x.dataPtr + 72) = 0)
    (ok : defaultCpiHandler m i = (0, v)) :
    memEq32 m y.ownerPtr i.progKeyPtr = true ∧ y.dataLen = 82 ∧ x.dataLen = 165 ∧
    v = AbstractRewardAccountCpiInputs.settlementBurnMem m x y (memReadU64 m (i.dataPtr + 1)) := by
  obtain ⟨h0, h1, h2, h3⟩ := spl
  unfold defaultCpiHandler at ok
  simp [h0, h1, h2, h3, TOKEN_PROG_W0, TOKEN_PROG_W1, TOKEN_PROG_W2, TOKEN_PROG_W3, op, len, resolved, nd] at ok
  split at ok
  · cases ok
  · rename_i good
    simp only [not_or, Bool.not_eq_false] at good
    split at ok
    · cases ok
    · split at ok
      · cases ok
      · exact ⟨good.1.1.1.1.1.1.2, Classical.byContradiction good.1.1.1.1.2,
          Classical.byContradiction good.1.1.1.1.1.2, (Prod.mk.inj ok).2.symm⟩
theorem tokenBurnSigned_default_ok {tp esc tm au : AccountView} {amt : UInt64} {cfgKey : Ptr} {bump : UInt8}
    {s t : SvmState} (room : StackRoom s 345) (hHand : s.cpiHandler = defaultCpiHandler)
    (hTp : accKey s tp = splTokenProgId ∨ accKey s tp = splToken2022ProgId)
    (hTpLo : ACC_MEM_LO.toNat ≤ tp.toNat) (hTpNW : tp.toNat + 88 < 2 ^ 64)
    (hEscLo : ACC_MEM_LO.toNat ≤ esc.toNat) (hEscNW : esc.toNat + 88 + 165 < 2 ^ 64)
    (hTmLo : ACC_MEM_LO.toNat ≤ tm.toNat) (hTmNW : tm.toNat + 88 + 82 < 2 ^ 64)
    (hAuLo : ACC_MEM_LO.toNat ≤ au.toNat) (hAuNW : au.toNat + 88 < 2 ^ 64) (hNoDel : s.readU32 (esc.dataPtr + 72) = 0)
    (run : tokenBurnSigned tp esc tm au amt cfgKey bump s = .ok () t) :
    t.stackSp = s.stackSp - 344 ∧ accOwner s tm = splTokenProgId ∧ s.readU64 (tm + 80) = 82 ∧
    s.readU64 (esc + 80) = 165 ∧ ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ inSpan (esc.dataPtr + 64) 8 x → ¬ inSpan (tm.dataPtr + 36) 8 x → t.mem x = s.mem x := by
  let buf := s.stackSp - 344
  let L := metasFirstLayout buf [(esc, 1, 0), (tm, 1, 0), (au, 0, 1)] [esc, tm, au] (buf + 272 + 56) 1
  have bg : CpiScratchBudget s 344 buf := ⟨room.mono (by decide), UInt64.lt_iff_toNat_lt.mpr room.1, rfl⟩
  have fits : L.Fits buf s.stackSp := bg.fits_metasFirst
    (by decide : 40 + 16 * 3 + 56 * 3 ≤ 344) (by decide : (3 : Nat) ≤ 255) (by decide : (3 : Nat) ≤ 255)
  have mems : ∀ a ∈ L.views, WireAuto.CpiBufAuto.inAccMem a 88 := fun a ha => by
    simp only [L, metasFirstLayout, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    all_goals exact inAcc_of _ (by omega) (by omega)
  obtain ⟨s2, sM, sI, u, hOp, hM, hI, hX, _, sc, _, me, inf, hd, br, _⟩ :=
    CpiStaging.stageWord (L := L) (km := 40) (ki := 88) (kd := 256) tp 8 amt bg fits mems rfl rfl rfl (by decide)
      (by decide : 40 + 16 * 3 ≤ 256) (by decide : 88 + 56 * 3 ≤ 256) (by decide)
  let preAct : SolanaM Unit := do
    storeU8 (buf + 256) 0 8
    storeU64 (buf + 256) 1 amt
    writeMetasList (buf + 40) [(esc, 1, 0), (tm, 1, 0), (au, 0, 1)]
    writeInfosList (buf + 88) [esc, tm, au]
    CPI.writeInstruction buf tp.keyPtr (buf + 40) 3 (buf + 256) 9
  have hPre : preAct { s with stackSp := buf } = .ok () u :=
    have ⟨_, v', h1, h2⟩ := (bind_ok_iff ..).mp hOp
    (bind_ok_iff ..).mpr ⟨(), v', h1, (bind_ok_iff ..).mpr ⟨(), s2, h2,
      (bind_ok_iff ..).mpr ⟨(), sM, hM, (bind_ok_iff ..).mpr ⟨(), sI, hI, hX⟩⟩⟩⟩
  unfold tokenBurnSigned at run
  simp only [show ∀ p, writeRewPdaSeeds p cfgKey bump = CPI.writePdaSigner3 p TAG_REW_AUTH cfgKey bump from
    fun _ => rfl, u64_add_assoc, UInt64.reduceAdd] at run
  obtain ⟨b, _, alloc, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨hb, rfl⟩ := (stackAlloc_ok_iff ..).mp alloc
  rw [show (((344 : UInt64) + 7) &&& 0xfffffffffffffff8) = 344 by decide] at hb
  subst b
  obtain ⟨_, u', hPre', run⟩ := (bind_ok_iff ..).mp (show (preAct >>= fun _ => do
        let groups ← CPI.writePdaSigner3 (buf + 272) TAG_REW_AUTH cfgKey bump
        let rc ← sysInvokeSignedC buf (buf + 88) 3 groups 1
        SolanaM.require (rc == 0) rc) { s with stackSp := buf } = .ok () t from by
    simpa only [preAct, writeMetasList, writeInfosList, bind_assoc, pure_bind,
      u64_add_assoc, UInt64.reduceAdd] using run)
  cases hPre'.symm.trans hPre
  obtain ⟨groups, w, seeds, run⟩ := (bind_ok_iff ..).mp run
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := by decide
  have hB0 : buf.toNat + 344 = s.stackSp.toNat := by
    have := bg.bNat
    have := room.1
    have : (344 : UInt64).toNat = 344 := rfl
    omega
  have hN : (40 : UInt64).toNat = 40 ∧ (88 : UInt64).toNat = 88 ∧
      (256 : UInt64).toNat = 256 ∧ (272 : UInt64).toNat = 272 := by decide
  have h40 := bg.off_toNat (k := 40) (by decide)
  have h88 := bg.off_toNat (k := 88) (by decide)
  have h256 := bg.off_toNat (k := 256) (by decide)
  have h272 := bg.off_toNat (k := 272) (by decide)
  have hSpHi := room.2
  obtain ⟨_, sp, hand, caller, tx, sl, _, out, _⟩ :=
    CpiStaging.writePdaSigner3_ok_spec (buf + 272) TAG_REW_AUTH cfgKey bump u w groups (by omega) seeds
  subst groups
  have scW := sc.stepSpan (by omega) sp hand caller tx sl (by
    cases seeds
    rfl) (by
    cases seeds
    rfl) out
  have brLen : ([8] ++ u64ToLeBytes amt).length = 9 := by simp [u64ToLeBytes]
  have outOf {p : Ptr} {np w0 : Nat} (hp : p.toNat = np) (hlo : buf.toNat ≤ np) (hhi : np + w0 ≤ buf.toNat + 272)
      {x : Ptr} (hx : inSpanNat p w0 x) : ¬ inSpanNat (buf + 272) 72 x := by
    unfold inSpanNat at hx ⊢
    omega
  have specW : CpiInvokeSpec s w L.call tp ⟨buf + 256, 9⟩ L.entries L.views := CpiInvokeSpec.of_slices scW
    (me.preserve out fun x hx => outOf (w0 := 48) h40 (by omega) (by omega) (hx : inSpanNat (buf + 40) 48 x))
    (inf.preserve out fun x hx => outOf (w0 := 168) h88 (by omega) (by omega) (hx : inSpanNat (buf + 88) 168 x))
    (hd.preserve out fun x hx => outOf (w0 := 40) rfl (by omega) (by omega) hx)
  have brW := br.preserve out fun x hx => by
    rw [brLen] at hx
    exact outOf (w0 := 9) h256 (by omega) (by omega) hx
  have hdW := hd.preserve out fun x hx => outOf (w0 := 40) rfl (by omega) (by omega) hx
  have hSigned := signedCall_of_checked run
  have hAccLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hWMem : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → w.mem x = s.mem x :=
    fun x hx => scW.outside x (Or.inr (by omega))
  have h8 : tp.keyPtr.toNat = tp.toNat + 8 := addConst (p := tp) (c := 8) (n := 8) rfl (by omega)
  have hProgKey : readPubkey w (L.call.inv w).progKeyPtr = accKey s tp :=
    specW.programPtr ▸ pk_eq_of_range (by omega) fun x _ _ => hWMem x (by omega)
  have hOk := hSigned.success
  rw [scW.handler.trans hHand] at hOk
  rcases hTp with hSpl | h22
  · have hSplInv := (isSplTokenV1Inv_iff_readPubkey w _).mpr (hProgKey.trans hSpl)
    have hOpByte : w.mem (L.call.inv w).dataPtr = 8 := by
      have hhd := congrArg List.head? (brLen ▸ brW.2 : memReadBytes w.mem (buf + 256) 9 = [8] ++ u64ToLeBytes amt)
      simp [memReadBytes, specW.dataPtr] at hhd ⊢
      exact hhd
    have hInfos : (L.call.inv w).infos = [expectedCpiInfo s (buf + 88) esc,
        expectedCpiInfo s (buf + 88 + 56) tm, expectedCpiInfo s (buf + 88 + 56 + 56) au] := by
      simpa [L, metasFirstLayout, CpiBufLayout.call, expectedCpiInfosList] using specW.infos
    have hEsc88 : esc.dataPtr.toNat = esc.toNat + 88 := addConst (p := esc) (c := 88) (n := 88) rfl (by omega)
    have hEsc72 : (esc.dataPtr + 72).toNat = esc.dataPtr.toNat + 72 :=
      addConst (p := esc.dataPtr) (c := 72) (n := 72) rfl (by omega)
    have hNdW : memReadU32 w.mem ((expectedCpiInfo s (buf + 88) esc).dataPtr + 72) = 0 :=
      (memReadU32_eq_readU32 w (esc.dataPtr + 72)).symm ▸
        (u32_eq_of_range (by omega) fun x _ _ => hWMem x (by omega)).trans hNoDel
    let x0 := expectedCpiInfo s (buf + 88) esc
    let y0 := expectedCpiInfo s (buf + 88 + 56) tm
    let z0 := expectedCpiInfo s (buf + 88 + 56 + 56) au
    have hMLen : (L.call.inv w).metasLen = 3 := (memReadU64_eq_readU64 w (buf + 16)).trans hdW.2.2.2.1
    have hMPtr : (L.call.inv w).metasPtr = buf + 40 := (memReadU64_eq_readU64 w (buf + 8)).trans hdW.2.2.1
    have hMPtrNz : (L.call.inv w).metasPtr ≠ 0 := fun h0 => by
      have h0n := congrArg UInt64.toNat (hMPtr ▸ h0)
      have : (0 : UInt64).toNat = 0 := rfl
      omega
    have hMetas : decodeCpiMetas w.mem (L.call.inv w).metasPtr (L.call.inv w).metasLen.toNat =
        [⟨esc.keyPtr, true, false⟩, ⟨tm.keyPtr, true, false⟩, ⟨au.keyPtr, false, true⟩] := by
      simpa [L, metasFirstLayout, CpiBufLayout.call, expectedCpiMetasList, expectedCpiMeta] using specW.metas
    have hResEx : ∃ y' z', (y' = x0 ∨ y' = y0) ∧ resolveDefaultCpiInfos w.mem (L.call.inv w) = some [x0, y', z'] := by
      unfold resolveDefaultCpiInfos
      have hCond : (((L.call.inv w).metasLen != 0 && (L.call.inv w).metasPtr == 0) ||
          (L.call.inv w).metasLen > 255) = false := by simp [hMLen, hMPtrNz]
      rw [hCond, hInfos, hMetas]
      simp only [Bool.false_eq_true, ↓reduceIte, resolveCpiMetaInfos, List.find?_cons]
      have hx0 : x0.keyPtr = esc.keyPtr := rfl
      have hy0 : y0.keyPtr = tm.keyPtr := rfl
      have hz0 : z0.keyPtr = au.keyPtr := rfl
      rw [hx0, hy0, hz0, memEq32_self]
      cases memEq32 w.mem esc.keyPtr tm.keyPtr
      all_goals simp only [memEq32_self]
      all_goals cases memEq32 w.mem esc.keyPtr au.keyPtr
      all_goals try exact ⟨_, _, Or.inr rfl, rfl⟩
      all_goals try exact ⟨_, _, Or.inl rfl, rfl⟩
      all_goals cases memEq32 w.mem tm.keyPtr au.keyPtr
      all_goals first | exact ⟨_, _, Or.inr rfl, rfl⟩ | exact ⟨_, _, Or.inl rfl, rfl⟩
    obtain ⟨y', z', hYOr, hRes⟩ := hResEx
    obtain ⟨hTmOwnW, hTmLen, hEscLen, hProp⟩ := burnInv hSplInv specW.dataLen hOpByte hRes hNdW hOk
    have hYEq : y' = y0 := hYOr.elim (fun h => absurd (hTmLen.symm.trans ((congrArg CpiAccountInfo.dataLen h).trans
      hEscLen)) (by decide : (82 : UInt64) ≠ 165)) id
    subst hYEq
    have hTmOwn : accOwner s tm = splTokenProgId :=
      have hTm40 : tm.ownerPtr.toNat = tm.toNat + 40 := addConst (p := tm) (c := 40) (n := 40) rfl (by omega)
      (pk_eq_of_range (by omega) fun x _ _ => hWMem x (by omega)).symm.trans
        (((memEq32_iff_readPubkey w _ _).mp hTmOwnW).trans (hProgKey.trans hSpl))
    refine ⟨(UInt64.toNat_inj.mp (by
      have := hSigned.frame.stack.1
      have := hSigned.frame.stack.2
      omega)).trans scW.sp, hTmOwn, hTmLen, hEscLen, fun x hx hNotEsc hNotTm => ?_⟩
    have hTm88 : tm.dataPtr.toNat = tm.toNat + 88 := addConst (p := tm) (c := 88) (n := 88) rfl (by omega)
    have hEsc64 : (esc.dataPtr + 64).toNat = esc.dataPtr.toNat + 64 :=
      addConst (p := esc.dataPtr) (c := 64) (n := 64) rfl (by omega)
    have hTm36 : (tm.dataPtr + 36).toNat = tm.dataPtr.toNat + 36 :=
      addConst (p := tm.dataPtr) (c := 36) (n := 36) rfl (by omega)
    have hX0 : x0.dataPtr = esc.dataPtr := rfl
    have hY0 : y0.dataPtr = tm.dataPtr := rfl
    rw [hSigned.writeback x, hProp, settlementBurnMem_outside (mem := w.mem)
      (src := x0) (mint := y0) (amt := memReadU64 w.mem ((L.call.inv w).dataPtr + 1)) hNotEsc hNotTm
      (by
        rw [hX0]
        omega) (by
        rw [hY0]
        omega), ite_self]
    exact hWMem x hx
  · exact False.elim (no2022 (hProgKey.trans h22) hOk)
end Percolator.Verify.AbstractRewardDbBurnInv
open Lean Elab Command in #eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardDbBurnInv."
