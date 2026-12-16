import Percolator.Verify.AbstractInsuranceSpecsLayout
import Percolator.Verify.TypedToken2022Guard
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs LeanSVM.Input
open Percolator Percolator.InsuranceModule
open LeanSVM.Verify.CpiInvokeAuto (signedCall_of_checked resolveMeta)
set_option autoImplicit false
namespace Percolator.Verify.AbstractInsuranceSpecs
open Kit
theorem Kit.cpiDepositCore_ok {op : UInt8} {off : UInt64} (fit : off.toNat + 8 ≤ MktOff.size.toNat)
    {pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg : AccountView} {accs7 : Ptr} {amount : UInt64}
    {s s' : SvmState} (hSpLo : 560 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hLink : s.linkedCalleeProgs = [])
    (table : CoreAccountTable s accs7 dex mkt owner srcTok mint vaultPda tokProg)
    (hMktOwn : accOwner s mkt = accKey s percProg)
    (hMktLen : MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat)
    (hLayout : InsDepositLayoutOk s pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg)
    (hCore : credit.contract (accKey s percProg) s.cpiHandler op off)
    (h : cpiDepositInsurance percProg accs7 amount op s = .ok () s') :
    credit.effects s s s' pool receipt mkt off amount := by
  unfold cpiDepositInsurance at h
  svm_symexec h 8
  rw [table.1, table.2.1, table.2.2.1, table.2.2.2.1, table.2.2.2.2.1, table.2.2.2.2.2.1, table.2.2.2.2.2.2] at h
  subst hs₁
  replace h : (writeCoreCall buf percProg dex mkt owner srcTok mint vaultPda tokProg op amount >>=
      fun _ => sysInvokeSignedC buf (buf + 152) 7 0 0 >>= fun rc => SolanaM.require (rc == 0) rc)
      (SymExec.withStackSp s buf) = .ok () s' := by
    simpa only [writeCoreCall, coreMetas, writeMetasList, writeInfosList, bind_assoc, pure_bind, u64_add_assoc,
      UInt64.reduceAdd] using h
  obtain ⟨⟨⟩, u, hW, h⟩ := (bind_ok_iff ..).mp h
  have hUl := writeCoreCall_linked hW
  exact (marketCpiEffects hLayout.toLiquidityLayout (fun _ h => Or.inl h) fit hbuf hSpLo hSpHi (by decide)
    hW id (fun _ _ => rfl) hMktOwn hMktLen hCore hLink hUl (signedCall_of_checked h).run).1 hLayout.mktCallerWritable
private theorem signedBySeeds_one_derive {s : SvmState} {cp : List UInt8} {keyPtr sp : UInt64}
    {seeds : List UInt8} (hNz : sp ≠ 0)
    (hDec : decodeSignerSeedGroup s.mem (s.readU64 sp) (s.readU64 (sp + 8)).toNat = some seeds)
    (h : cpiSignedBySeeds s.mem cp keyPtr sp 1 = true) : pdaDerive seeds cp = memReadBytes s.mem keyPtr 32 := by
  simp [cpiSignedBySeeds, cpiSignedBySeedsLoop, hNz, memReadU64_eq_readU64, hDec, MAX_CPI_SIGNERS] at h
  rw [pdaDerive, List.append_assoc]
  exact h.2.1
theorem systemAllocateInsPoolSigned_pda {sysProg pool : AccountView} {space : UInt64} {mk cd : Ptr}
    {delay : UInt64} {bump : UInt8} {tag : UInt64} {s s' : SvmState}
    (hSpLo : 312 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hPool : inAccMem pool 88) (hMk : inAccMem mk 32) (hCd : inAccMem cd 8)
    (hNS : SplTokenSpecs.accCallerSigner s pool = false) (hSlot : AgaveAuto.CallerSlotConsistent s pool)
    (h : systemAllocateInsPoolSigned sysProg pool space mk cd delay bump tag s = .ok () s') :
    pdaDerive (u64ToLeBytes tag ++ pubkeyToBytes (readPubkey s mk) ++ u64ToLeBytes (s.readU64 cd) ++
      (if delay = 0 then [] else u64ToLeBytes delay) ++ [bump]) s.callerProgramId =
      pubkeyToBytes (accKey s pool) := by
  unfold systemAllocateInsPoolSigned at h
  svm_symexec h 4
  obtain ⟨⟨⟩, s5, h5, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨⟨⟩, s6, h6, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨⟨⟩, s7, h7, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨⟨⟩, s8, h8, h⟩ := (bind_ok_iff ..).mp h
  have signed := signedCall_of_checked h
  obtain ⟨-, -, -, -, -, -, -, f5⟩ := writeMeta_ok_spec _ _ _ _ _ _ (by svm_frame_arith) h5
  have f5' : memEqOutside s5.mem s₄.mem (inSpanNat (buf + 40) 10) := f5
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, f6⟩ :=
    writeAccountInfo_ok_spec (buf + 56) pool s5 s6 (by svm_frame_arith) h6
  have f6' : memEqOutside s6.mem s5.mem (inSpanNat (buf + 56) 51) := f6
  obtain ⟨-, -, -, -, -, k8, k16, -, -, f7⟩ := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by svm_frame_arith) h7
  have f7' : memEqOutside s7.mem s6.mem (inSpanNat buf 40) := f7
  obtain ⟨cp8, cid8, pv8, ol8, -, f8, sd⟩ := poolSeedGroup
    (fun e => absurd (congrArg UInt64.toNat e) (by svm_frame_arith))
    (by svm_frame_arith) hMk hCd ⟨by svm_frame_arith, by svm_frame_arith⟩ h8
  simp only [u64_add_0] at hs₂ hs₃ hs₄
  have orig := CpiInvokeAuto.expectedCpiInfo_congr_window (p := buf + 56) (.of_inAccMem hPool) fun x hx =>
    (by svm_frame_close : memEqOutside s5.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)) x (Nat.not_lt.mpr hx)
  have hInf := CpiInvokeAuto.infoCons (u := s8) h6 (by svm_frame_arith) (by svm_frame_close) orig (n := 0) rfl
  have hMet := CpiInvokeAuto.metaCons (u := s8) h5 (by svm_frame_arith) (by svm_frame_close) (n := 0) rfl
  have eMP : s8.readU64 (buf + 8) = buf + 40 := k8 ▸ (by svm_frame_close : s8.readU64 (buf + 8) = s7.readU64 _)
  have eML : s8.readU64 (buf + 16) = 1 := k16 ▸ (by svm_frame_close : s8.readU64 (buf + 16) = s7.readU64 _)
  have entry : (decodeCpiMetas s8.mem (memReadU64 s8.mem (buf + 8)) (memReadU64 s8.mem (buf + 16)).toNat)[0]? =
      some (expectedCpiMeta pool 1 1) := by
    rw [memReadU64_eq_readU64, memReadU64_eq_readU64, eMP, eML, show (1 : UInt64).toNat = 1 from rfl, hMet]
    rfl
  have ⟨cid, hPriv, hLens⟩ : s7.callerProgramId = s.callerProgramId ∧
      s7.callerSlotPrivileges = s.callerSlotPrivileges ∧ s7.callerSlotOrigDataLens = s.callerSlotOrigDataLens := by
    cases h5
    cases h6
    cases h7
    subst hs₄ hs₃ hs₂ hs₁
    exact ⟨rfl, rfl, rfl⟩
  have hAbv : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → s8.mem x = s.mem x := fun x hx =>
    (by svm_frame_close : memEqOutside s8.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)) x (Nat.not_lt.mpr hx)
  have hMeta0 : CpiInvokeAuto.cpiMetaInfo s8.mem (CpiCallArgs.inv ⟨buf, buf + 56, 1, buf + 128 + 80, 1⟩ s8) 0 =
      some (expectedCpiInfo s (buf + 56) pool) := by
    unfold CpiInvokeAuto.cpiMetaInfo resolveCpiInfo resolveKey cpiInfoPool
    dsimp only [CpiCallArgs.inv, decodeCpiInvocation]
    rw [entry, show (1 : UInt64).toNat = 0 + 1 from rfl, hInf]
    simp [cpiInfoKey, expectedCpiMeta, expectedCpiInfo]
  obtain ⟨info, hMeta0', rights⟩ := resolveMeta signed.privileges entry (Or.inr ⟨_, hMeta0⟩) fun info' hInfo' => by
    obtain rfl := Option.some.inj (hMeta0.symm.trans hInfo')
    exact hSlot.to_match (u := s8) hAbv (by
      simp only [CpiCallArgs.inv, decodeCpiInvocation, ol8.trans hLens]) rfl rfl
  obtain rfl := Option.some.inj (hMeta0.symm.trans hMeta0')
  have hNoSig : (cpiCallerPrivileges s.callerSlotPrivileges s8.mem (expectedCpiInfo s (buf + 56) pool)).1 = false := by
    rw [SplTokenSpecs.cpiCallerPrivileges_eq_accCaller_hi (acc := pool) rfl rfl hPool.1
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hPool.2) hAbv]
    exact hNS
  rw [← pv8.trans hPriv] at hNoSig
  have hSig : cpiSignedBySeeds s8.mem s8.callerProgramId pool.keyPtr (buf + 128 + 80) 1 = true :=
    (rights.signer rfl).resolve_left (Bool.eq_false_iff.mp hNoSig)
  have hD := signedBySeeds_one_derive (fun e => absurd (congrArg UInt64.toNat e) (by svm_frame_arith))
    (sd (s₀ := s) (by svm_frame_close)) hSig
  obtain ⟨⟨hMk1, hMk2⟩, ⟨hCd1, hCd2⟩, ⟨hP1, hP2⟩⟩ := And.intro hMk (And.intro hCd hPool)
  have eDl : s7.readU64 (buf + 304) = delay := by svm_frame_close
  have eKey : memReadBytes s8.mem pool.keyPtr 32 = pubkeyToBytes (accKey s pool) :=
    (memReadBytes_32_eq_pubkeyToBytes ..).trans
      (congrArg pubkeyToBytes (show readPubkey s8 pool.keyPtr = readPubkey s pool.keyPtr by svm_frame_close))
  rwa [eDl, cid8, cid, eKey] at hD
theorem Kit.minShares_deposit_nat (oRS oMin newRec : UInt64) :
    (if oRS == 0 then newRec else if oMin <= newRec then oMin else newRec).toNat =
      if oRS.toNat = 0 then newRec.toNat else min oMin.toNat newRec.toNat := by
  split
  all_goals
    split
    all_goals svm_u64_arith
theorem Kit.cpiTrace_mulDiv64 (a b d : UInt64) : PreservesCpiTrace (Math.mulDiv64 a b d) := by
  intro s q s' h
  rcases MathSpecs.mulDiv64_state_eq a b d q s s' h with rfl | rfl
  all_goals rfl
theorem Kit.cpiTrace_log64 (a b c d e : UInt64) : PreservesCpiTrace (log64 a b c d e) := by
  intro _ _ _ h
  cases h
  rfl
theorem Kit.ins_clock_cpi {β : Type} {f : UInt64 → SolanaM β} {r : β} {s t : SvmState}
    (room : 41 ≤ s.stackSp.toNat) (run : (InsuranceModule.getClockSlot >>= f) s = .ok r t) :
    ∃ u, CfgEq s u ∧ SymExec.SymFrame (fun _ => False) s u ∧ StackStep s u 40 ∧
      u.cpiTrace = s.cpiTrace ∧ f s.slot u = .ok r t := by
  unfold InsuranceModule.getClockSlot at run
  obtain ⟨w, hw, hF, hS, hn⟩ := AgaveAuto.step_getClockSlot (f := f) (r := r) (t := t) room <| by
    unfold LeanSVM.getClockSlot LeanSVM.getClock
    simpa only [bind_ok_iff, require_ok_iff, loadU64_ok_iff, rawLoadU64_ok_iff, u64_add_0] using run
  obtain ⟨_, _, e⟩ := TypedToken2022Guard.getClockSlot_plain hw
  exact ⟨w, e ▸ ⟨rfl, rfl, rfl⟩, hF, hS, e ▸ rfl, hn⟩
theorem ins_clock {β : Type} {f : UInt64 → SolanaM β} {r : β} {s t : SvmState}
    (room : 41 ≤ s.stackSp.toNat) (run : (InsuranceModule.getClockSlot >>= f) s = .ok r t) :
    ∃ u, CfgEq s u ∧ SymExec.SymFrame (fun _ => False) s u ∧ StackStep s u 40 ∧
      f s.slot u = .ok r t :=
  let ⟨u, hc, hF, hS, _, hf⟩ := ins_clock_cpi room run
  ⟨u, hc, hF, hS, hf⟩
abbrev moduleWrites (pool receipt : AccountView) (x : Ptr) :=
  inSpan (AccountView.dataPtr receipt) InsRecOff.size x ∨ inSpan (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 x
theorem LiquidityLayout.transport {s t : SvmState} {pool receipt dex mkt core : AccountView} {ps rs}
    (hL : LiquidityLayout s pool receipt dex mkt core ps rs) (frame : MemStackOr s t (moduleWrites pool receipt))
    (priv : t.callerSlotPrivileges = s.callerSlotPrivileges) (incl : ps ⊆ rs) (cover : ∀ a ∈ rs, a = pool ∨ a ∈ ps)
    (dexIn : dex ∈ rs) (mktIn : mkt ∈ rs) :
    LiquidityLayout t pool receipt dex mkt core ps rs ∧ accKey t core = accKey s core ∧
      (∀ a ∈ rs, WireAuto.CpiBufAuto.HdrEq s t a) ∧ AccMemUnchanged s t mkt.dataPtr MktOff.size ∧
      SplTokenSpecs.accCallerWritable t mkt = SplTokenSpecs.accCallerWritable s mkt := by
  unfold moduleWrites at frame
  have coreSpan : SpanValid core 88 := hL.percMem
  have ⟨dataSpan, recSpan, marketSpan⟩ := hL.spans
  have ⟨_, _, _, _, _, _, rm, pm, cp, cr, _, _, _⟩ := hL
  have header (a) (ha : a ∈ rs) : WireAuto.CpiBufAuto.HdrEq s t a := by
    obtain ⟨hv, hd⟩ := disjointSlotHeader (w := InsRecOff.size) (hL.cpiDisjRec a ha)
    rcases cover a ha with rfl | h
    · svm_frame_close
    · have := (disjointSlotHeader (w := 8) (hL.cpiDisjPool a h)).2
      svm_frame_close
  refine ⟨⟨hL.poolMem, hL.recMem, hL.mktMem, hL.percMem, (header mkt mktIn).dataLen.symm ▸ hL.mktDlNW,
    hL.poolRecDisj, hL.recMktDisj, hL.poolMktDisj, hL.percPoolDisj, hL.percRecDisj,
    fun a ha => by simpa only [accSlotDisjointFrom, (header a (incl ha)).dataLen] using hL.cpiDisjPool a ha,
    fun a ha => by simpa only [accSlotDisjointFrom, (header a ha).dataLen] using hL.cpiDisjRec a ha,
    (header dex dexIn).key.symm ▸ (header mkt mktIn).key.symm ▸ hL.dexMktKeyNe⟩,
    by svm_frame_close, header, by svm_frame_close, ?_⟩
  have ⟨hv, hd⟩ := disjointSlotHeader (w := InsRecOff.size) (hL.cpiDisjRec mkt mktIn)
  have e : t.readU8 (mkt + ABI.accIsWritableOffset) = s.readU8 (mkt + ABI.accIsWritableOffset) := by
    rcases cover mkt mktIn with rfl | h
    · svm_frame_close
    · have := (disjointSlotHeader (w := 8) (hL.cpiDisjPool mkt h)).2
      svm_frame_close
  exact CpiCallerTransport.accCallerWritable_of_mem_eq priv e
abbrev Kit.recInitShares (s : SvmState) (r : Ptr) : Nat :=
  if s.readU32 (r + InsRecOff.magic) = 0 then 0 else (s.readU64 (r + InsRecOff.shares)).toNat
abbrev Kit.DepPostBody (s s' : SvmState) (pool receipt mkt : AccountView) (ix : LeanSVM.ByteSlice) : Prop :=
  ∃ minted newTotSh : UInt64,
    let amt := (s.readU64 (ix.ptr + 1)).toNat
    let I := (s.readU64 (mkt.dataPtr + MktOff.insurance)).toNat
    let F := (s.readU64 (mkt.dataPtr + MktOff.insFronted)).toNat
    let S := (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat
    let res := decide (s.readU8 (mkt.dataPtr + MktOff.status) = STATUS_RESOLVED)
    let I' := (s'.readU64 (mkt.dataPtr + MktOff.insurance)).toNat
    let F' := (s'.readU64 (mkt.dataPtr + MktOff.insFronted)).toNat
    let S' := (s'.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat
    let res' := decide (s'.readU8 (mkt.dataPtr + MktOff.status) = STATUS_RESOLVED)
    0 < amt ∧ I' = I + amt ∧ F' = F ∧ res' = res ∧ S' = newTotSh.toNat ∧
    (s'.readU64 (receipt.dataPtr + InsRecOff.shares)).toNat = recInitShares s receipt.dataPtr + minted.toNat ∧
    s'.readU64 (receipt.dataPtr + InsRecOff.startSlot) = s.slot ∧
    (s'.readU64 (receipt.dataPtr + InsRecOff.minShares)).toNat =
      (if recInitShares s receipt.dataPtr = 0 then recInitShares s receipt.dataPtr + minted.toNat
       else min (s.readU64 (receipt.dataPtr + InsRecOff.minShares)).toNat
         (recInitShares s receipt.dataPtr + minted.toNat)) ∧
    ((S = 0 ∧ DEAD_INS_SHARES.toNat < amt ∧ minted.toNat = amt - DEAD_INS_SHARES.toNat ∧
       S' = I + F + amt ∧ DEAD_INS_SHARES.toNat + minted.toNat ≤ S' ∧ 0 < S') ∨
     (0 < S ∧ 0 < I + F ∧ 0 < minted.toNat ∧ minted.toNat = (amt * S) / (I + F) ∧ S' = S + minted.toNat ∧
       (∀ maxFrontBps : Nat, InsPoolStep maxFrontBps (I, F, S, res) (I', F', S', res')) ∧
       (I + F) * S' ≤ (I' + F') * S ∧ I * S' ≤ I' * S))
theorem Kit.peel_receipt_init {β : Type} {pool receipt owner : Ptr} {rMagic : UInt32}
    {f : SolanaM β} {r : β} {s t : SvmState}
    (h : (if rMagic == 0 then do
        SolanaM.require (← AccountView.isSigner receipt) Err.missingRequiredSignature
        CPI.zeroWords (AccountView.dataPtr receipt) 0 (InsRecOff.size >>> 3)
        storeU32 (AccountView.dataPtr receipt) InsRecOff.magic MAGIC_INS_RECPT
        pubkeyCopy (AccountView.dataPtr receipt + InsRecOff.pool) (AccountView.keyPtr pool)
        pubkeyCopy (AccountView.dataPtr receipt + InsRecOff.owner) (AccountView.keyPtr owner)
        f
      else do
        SolanaM.require (rMagic == MAGIC_INS_RECPT) PErr.invalidMagic
        SolanaM.require (← pubkeyEq (AccountView.dataPtr receipt + InsRecOff.pool) (AccountView.keyPtr pool))
          IErr.poolMismatch
        SolanaM.require (← pubkeyEq (AccountView.dataPtr receipt + InsRecOff.owner) (AccountView.keyPtr owner))
          PErr.ownerMismatch
        f) s = .ok r t) :
    ∃ sm : SvmState, StackStep s sm 0 ∧ CfgEq s sm ∧
      (rMagic = 0 → s.readU8 (receipt + ABI.accIsSignerOffset) ≠ 0) ∧
      (inAccMem (AccountView.dataPtr receipt) InsRecOff.size.toNat →
        SymExec.SymFrame (inSpan (AccountView.dataPtr receipt) InsRecOff.size) s sm ∧
        sm.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) =
          (if rMagic = 0 then 0 else s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)) ∧
        sm.readU64 (AccountView.dataPtr receipt + InsRecOff.minShares) =
          (if rMagic = 0 then 0 else s.readU64 (AccountView.dataPtr receipt + InsRecOff.minShares))) ∧
      f sm = .ok r t := by
  svm_symexec +split h
  · refine ⟨s₄, hstack, (cfgEq_of_swap (.pubkeyCopy _ _) (.pubkeyCopy _ _) hcopy_1).trans <|
      (cfgEq_of_swap (.pubkeyCopy _ _) (.pubkeyCopy _ _) hcopy).trans
      (hs₂ ▸ (cfgEq_of_swap (.zeroWords _ _ _) (.zeroWords _ _ _) hzero : CfgEq s s₁)), fun _ => by assumption,
      fun hv => ?_, h⟩
    have v : SpanValid (AccountView.dataPtr receipt) InsRecOff.size := hv
    have hzs := (zeroWords_spec _ _ s s₁ hv.2 hzero).2.2.2.2.2.2.2.2.1
    simp only [hc, ↓reduceIte]
    exact ⟨by svm_frame_close,
      (show s₄.readU64 _ = s₁.readU64 _ by svm_frame_close).trans (hzs InsRecOff.shares (by decide)),
      (show s₄.readU64 _ = s₁.readU64 _ by svm_frame_close).trans (hzs InsRecOff.minShares (by decide))⟩
  · exact ⟨s, .refl _ _, .refl _, fun h0 => absurd h0 hc,
      fun _ => ⟨SymExec.SymFrame.refl _ _, by simp [hc]⟩, h⟩
end Percolator.Verify.AbstractInsuranceSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsuranceSpecs."
