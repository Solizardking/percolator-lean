import Percolator.Verify.TypedAuthenticModuleCpiStage

/-!
`CpiCallsWithin WellFormedCorePoolCpi` derivations for `InsuranceModule.cpiDepositInsurance` and
`InsuranceModule.cpiWithdrawInsurance` on any 10 non-dup `ValidSerializedInput` slots.
-/
namespace Percolator.Verify.TypedAuthenticModuleCpiCalls

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiStaging
open Percolator Percolator.InsuranceModule Percolator.Verify.TypedAuthenticCorePoolFrame
open Percolator.Verify.TypedAuthenticCorePoolCpi Percolator.Verify.TypedAuthenticModuleCpiStage
open Percolator.Verify.TypedCorePoolHistoryProjection Percolator.Verify.TypedGovernanceSpecs
open WireAuto.CpiBufAuto (inAccMem)

/-- Any `CpiHandlerFree` action preserves `cpiHandler`. -/
theorem cpiHandler_eq_of_free {α : Type} {m : SolanaM α} {s t : SvmState} {v : α}
    (hf : CpiHandlerFree m) (hm : m s = .ok v t) : t.cpiHandler = s.cpiHandler := by
  have h := hf s.cpiHandler s t v hm
  have hs : { s with cpiHandler := s.cpiHandler } = s := by
    cases s
    rfl
  rw [hs, hm] at h
  have hst : { t with cpiHandler := s.cpiHandler } = t := (SvmStep.ok.inj h).2.symm
  exact (congrArg SvmState.cpiHandler hst).symm

/-- `sysInvokeSignedC` always preserves `cpiHandler`. -/
theorem sysInvokeSignedC_cpiHandler {ix infos n seeds ns rc : UInt64} {s t : SvmState}
    (h : sysInvokeSignedC ix infos n seeds ns s = .ok rc t) : t.cpiHandler = s.cpiHandler := by
  unfold sysInvokeSignedC at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  cases h
  rfl

/-- `log64` is CPI-free. -/
theorem cpiFree_log64 (a b c d e : UInt64) : CpiHandlerFree (log64 a b c d e) :=
  cpiFree_step _ fun _ _ => rfl

/-- `CPI.zeroWords` is CPI-free. -/
theorem cpiFree_zeroWords (base off count : Ptr) : CpiHandlerFree (CPI.zeroWords base off count) := by
  induction off, count using CPI.zeroWords.induct with
  | case1 off n hn =>
    rw [CPI.zeroWords, dite_eq_left hn]
    cpi_free
  | case2 off n hn ih =>
    rw [CPI.zeroWords, dite_eq_right hn]
    exact cpiFree_bind (by cpi_free) fun _ => ih

/-- `writeInsPoolPdaSeedsD` is CPI-free. -/
theorem cpiFree_writeInsPoolPdaSeedsD (sbuf mk cd dl : Ptr) (bump : UInt8) (tag : UInt64) :
    CpiHandlerFree (writeInsPoolPdaSeedsD sbuf mk cd dl bump tag) := by
  unfold writeInsPoolPdaSeedsD writeInsPoolPdaSeeds writeInsPoolPdaSeeds5
  cpi_free

def cpiDepositStage (percProg : AccountView) (accs7Ptr : Ptr) (amount : UInt64) (op : UInt8) :
    SolanaM (Ptr × Ptr) := do
  let dex ← loadU64 accs7Ptr 0
  let mkt ← loadU64 accs7Ptr 8
  let owner ← loadU64 accs7Ptr 16
  let srcTok ← loadU64 accs7Ptr 24
  let mint ← loadU64 accs7Ptr 32
  let vaultPda ← loadU64 accs7Ptr 40
  let tokProg ← loadU64 accs7Ptr 48
  let buf ← stackAlloc 560
  let metas := buf + 40
  let infos := buf + 152
  let data := buf + 544
  storeU8 data 0 op
  storeU64 data 1 amount
  CPI.writeMeta metas dex 1 0
  CPI.writeMeta (metas + 16) mkt 1 0
  CPI.writeMeta (metas + 32) owner 0 1
  CPI.writeMeta (metas + 48) srcTok 1 0
  CPI.writeMeta (metas + 64) mint 0 0
  CPI.writeMeta (metas + 80) vaultPda 1 0
  CPI.writeMeta (metas + 96) tokProg 0 0
  CPI.writeAccountInfo infos dex
  CPI.writeAccountInfo (infos + 56) mkt
  CPI.writeAccountInfo (infos + 112) owner
  CPI.writeAccountInfo (infos + 168) srcTok
  CPI.writeAccountInfo (infos + 224) mint
  CPI.writeAccountInfo (infos + 280) vaultPda
  CPI.writeAccountInfo (infos + 336) tokProg
  CPI.writeInstruction buf (AccountView.keyPtr percProg) metas 7 data 9
  pure (buf, infos)

theorem cpiDepositInsurance_eq_stage (percProg : AccountView) (accs7Ptr : Ptr)
    (amount : UInt64) (op : UInt8) :
    cpiDepositInsurance percProg accs7Ptr amount op =
      (cpiDepositStage percProg accs7Ptr amount op >>= fun p =>
        sysInvokeSignedC p.1 p.2 7 0 0 >>= fun rc => SolanaM.require (rc == 0) rc) := by
  simp only [cpiDepositInsurance, cpiDepositStage, bind_assoc, pure_bind]

theorem inAccMem_of_slot {s0 : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s0 ACC_MEM_LO specs ixLen) (hLen : 10 ≤ specs.length)
    (hNd : ∀ k : Fin 10, (specs[k.val]'(by omega)).isDup = false) (k : Fin 10) :
    inAccMem (accPtr ACC_MEM_LO specs k.val) 88 := by
  have hb := nonDup_slot_bounds hv (k := k.val) (by omega) (hNd k)
  dsimp only at hb
  rw [hb.2.2.1] at hb
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  exact ⟨by omega, by omega⟩

theorem memReadPubkey_of_scratch {s u : SvmState} {buf p : Ptr}
    (hSc : CpiScratchFrame buf s.stackSp s u) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hp : ACC_MEM_LO.toNat ≤ p.toNat) (hnw : p.toNat + 32 ≤ 2 ^ 64) :
    memReadPubkey u.mem p = readPubkey s p := by
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have eqW (c : UInt64) (hc : c.toNat + 8 ≤ 32) : u.readU64 (p + c) = s.readU64 (p + c) := by
    have hpc : (p + c).toNat = p.toNat + c.toNat := u64_add_toNat_noWrap (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun y hy => hSc.outside y (Or.inr (by
      unfold inSpan at hy
      omega))
  have h0 : u.readU64 p = s.readU64 p := by simpa only [u64_add_0] using eqW 0 (by decide)
  unfold memReadPubkey readPubkey
  simp only [memReadU64_eq_readU64, h0, eqW 8 (by decide), eqW 16 (by decide), eqW 24 (by decide)]

theorem slot_keyPtr_memReadPubkey_of_scratch {s0 s u : SvmState} {specs : List SerializedAccSpec}
    {ixLen : UInt64} {buf : Ptr} {k : Fin 10}
    (hv : ValidSerializedInput s0 ACC_MEM_LO specs ixLen) (hLen : 10 ≤ specs.length)
    (hNd : ∀ j : Fin 10, (specs[j.val]'(by omega)).isDup = false)
    (hSc : CpiScratchFrame buf s.stackSp s u) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO specs k.val)) = (specs[k.val]'(by omega)).key) :
    memReadPubkey u.mem (AccountView.keyPtr (accPtr ACC_MEM_LO specs k.val)) = (specs[k.val]'(by omega)).key := by
  have hB := nonDup_slot_bounds hv (k := k.val) (by omega) (hNd k)
  dsimp only at hB
  have hKey8 : ABI.accKeyOffset.toNat = 8 := rfl
  have hKp : (AccountView.keyPtr (accPtr ACC_MEM_LO specs k.val)).toNat =
      (accPtr ACC_MEM_LO specs k.val).toNat + 8 := by
    rw [AccountView.keyPtr, u64_add_toNat_noWrap (by omega), hKey8]
  rw [memReadPubkey_of_scratch hSc hHi (by omega) (by omega), hK]

theorem stageCorePoolBody {s0 s : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s0 ACC_MEM_LO specs ixLen) (hLen : 10 ≤ specs.length)
    (hNd : ∀ k : Fin 10, (specs[k.val]'(by omega)).isDup = false)
    (frameSize : UInt64) (j2 : Nat) (hj2 : j2 < 10) (sPtr sLen : Ptr) (prog : AccountView)
    (op : UInt8) (amount : UInt64)
    (hFrame : 560 ≤ frameSize.toNat) (hRoom : StackRoom s frameSize.toNat) (hNz : frameSize < s.stackSp) :
    let buf := s.stackSp - frameSize
    let entries := [(accPtr ACC_MEM_LO specs 3, (1 : UInt8), (0 : UInt8)),
      (accPtr ACC_MEM_LO specs 4, 1, 0), (accPtr ACC_MEM_LO specs j2, 0, 1),
      (accPtr ACC_MEM_LO specs 5, 1, 0), (accPtr ACC_MEM_LO specs 6, 0, 0),
      (accPtr ACC_MEM_LO specs 7, 1, 0), (accPtr ACC_MEM_LO specs 8, 0, 0)]
    let views := [accPtr ACC_MEM_LO specs 3, accPtr ACC_MEM_LO specs 4, accPtr ACC_MEM_LO specs j2,
      accPtr ACC_MEM_LO specs 5, accPtr ACC_MEM_LO specs 6, accPtr ACC_MEM_LO specs 7, accPtr ACC_MEM_LO specs 8]
    let L := metasFirstLayout buf entries views sPtr sLen
    ∃ u0, (do
      (storeU8 (buf + 544) 0 op >>= fun _ => storeU64 (buf + 544) 1 amount)
      writeMetasList L.metasPtr L.entries
      writeInfosList L.infosPtr L.views
      CPI.writeInstruction buf prog.keyPtr L.metasPtr 7
        (buf + 544) 9) { s with stackSp := buf } = .ok () u0 ∧
      CpiInvokeSpec s u0 L.call prog ⟨buf + 544, 9⟩ L.entries L.views ∧
      CpiScratchFrame buf s.stackSp s u0 ∧ CfgKept s u0 ∧
      MetasReady u0 L.metasPtr L.entries ∧ InfosReady s u0 L.infosPtr L.views ∧
      IxHdrReady u0 buf prog.keyPtr L.metasPtr 7 (buf + 544) 9 ∧
      BytesReady u0 (buf + 544) ([op] ++ u64ToLeBytes amount) ∧
      buf.toNat + frameSize.toNat = s.stackSp.toNat := by
  intro buf entries views L
  have hBuf := CpiScratchBudget.of_room hRoom hNz
  have hFitLen : 40 + 16 * entries.length + 56 * views.length ≤ frameSize.toNat := by
    simp only [entries, views, List.length_cons, List.length_nil]
    omega
  have h7e : entries.length = 7 := rfl
  have h7v : views.length = 7 := rfl
  have hFit : L.Fits buf s.stackSp := hBuf.fits_metasFirst hFitLen (by omega) (by omega)
  have hMems : ∀ a ∈ L.views, inAccMem a 88 := by
    intro a ha
    simp only [L, views, metasFirstLayout, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact inAccMem_of_slot hv hLen hNd ⟨3, by decide⟩
    · exact inAccMem_of_slot hv hLen hNd ⟨4, by decide⟩
    · exact inAccMem_of_slot hv hLen hNd ⟨j2, hj2⟩
    · exact inAccMem_of_slot hv hLen hNd ⟨5, by decide⟩
    · exact inAccMem_of_slot hv hLen hNd ⟨6, by decide⟩
    · exact inAccMem_of_slot hv hLen hNd ⟨7, by decide⟩
    · exact inAccMem_of_slot hv hLen hNd ⟨8, by decide⟩
  have hmLe : (40 : UInt64).toNat + 16 * L.entries.length ≤ (544 : UInt64).toNat := by
    simp only [L, metasFirstLayout, h7e]
    decide
  have hiLe : (152 : UInt64).toNat + 56 * L.views.length ≤ (544 : UInt64).toNat := by
    simp only [L, metasFirstLayout, h7v]
    decide
  have hdLe : (544 : UInt64).toNat + 9 ≤ frameSize.toNat := by
    have h544 : (544 : UInt64).toNat = 544 := rfl
    omega
  obtain ⟨s2, sM, sI, u0, hOp, hM, hI, hX, hWire, hSc, hCfg, hMetas, hInfos, hHdr, hBr, _⟩ :=
    CpiStaging.stageWord (L := L) (km := 40) (ki := 152) (kd := 544)
      prog op amount hBuf hFit hMems rfl rfl rfl (by decide) hmLe hiLe hdLe
  refine ⟨u0, (bind_ok_iff ..).mpr ⟨(), s2, hOp, (bind_ok_iff ..).mpr ⟨(), sM, hM,
    (bind_ok_iff ..).mpr ⟨(), sI, hI, hX⟩⟩⟩, hWire, hSc, hCfg, hMetas, hInfos, hHdr, hBr, ?_⟩
  rw [hBuf.bNat, Nat.sub_add_cancel hRoom.1]

theorem cpiDepositStage_run {s0 s u : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s0 ACC_MEM_LO specs ixLen) (hLen : 10 ≤ specs.length)
    (hNd : ∀ k : Fin 10, (specs[k.val]'(by omega)).isDup = false)
    {prog : AccountView} {accs amount buf0 infos0 : UInt64} {op : UInt8}
    (hRoom : StackRoom s 560) (hNz : (560 : UInt64) < s.stackSp)
    (hTbl : s.readU64 (accs + 0) = accPtr ACC_MEM_LO specs 3 ∧
      s.readU64 (accs + 8) = accPtr ACC_MEM_LO specs 4 ∧
      s.readU64 (accs + 16) = accPtr ACC_MEM_LO specs 2 ∧
      s.readU64 (accs + 24) = accPtr ACC_MEM_LO specs 5 ∧
      s.readU64 (accs + 32) = accPtr ACC_MEM_LO specs 6 ∧
      s.readU64 (accs + 40) = accPtr ACC_MEM_LO specs 7 ∧
      s.readU64 (accs + 48) = accPtr ACC_MEM_LO specs 8)
    (hStg : cpiDepositStage prog accs amount op s = .ok (buf0, infos0) u) :
    let buf := s.stackSp - 560
    let entries := [(accPtr ACC_MEM_LO specs 3, (1 : UInt8), (0 : UInt8)),
      (accPtr ACC_MEM_LO specs 4, 1, 0), (accPtr ACC_MEM_LO specs 2, 0, 1),
      (accPtr ACC_MEM_LO specs 5, 1, 0), (accPtr ACC_MEM_LO specs 6, 0, 0),
      (accPtr ACC_MEM_LO specs 7, 1, 0), (accPtr ACC_MEM_LO specs 8, 0, 0)]
    let views := [accPtr ACC_MEM_LO specs 3, accPtr ACC_MEM_LO specs 4, accPtr ACC_MEM_LO specs 2,
      accPtr ACC_MEM_LO specs 5, accPtr ACC_MEM_LO specs 6, accPtr ACC_MEM_LO specs 7, accPtr ACC_MEM_LO specs 8]
    let L := metasFirstLayout buf entries views 0 0
    buf0 = buf ∧ infos0 = buf + 152 ∧ buf.toNat + 560 ≤ STACK_MEM_HI.toNat ∧
    CpiInvokeSpec s u L.call prog ⟨buf + 544, 9⟩ L.entries L.views ∧
    CpiScratchFrame buf s.stackSp s u ∧ CfgKept s u ∧
    BytesReady u (buf + 544) ([op] ++ u64ToLeBytes amount) := by
  intro buf entries views L
  obtain ⟨u0, hBody, hWire, hSc, hCfg, _, _, _, hBr, hBufEq⟩ :=
    stageCorePoolBody hv hLen hNd 560 2 (by decide) 0 0 prog op amount (by decide) hRoom hNz
  unfold cpiDepositStage at hStg
  have hLd {β : Type} (p off : Ptr) (f : UInt64 → SolanaM β) (st : SvmState) :
      (loadU64 p off >>= f) st = f (st.readU64 (p + off)) st := rfl
  rw [hLd, hLd, hLd, hLd, hLd, hLd, hLd,
    hTbl.1, hTbl.2.1, hTbl.2.2.1, hTbl.2.2.2.1, hTbl.2.2.2.2.1, hTbl.2.2.2.2.2.1, hTbl.2.2.2.2.2.2] at hStg
  have alloc : stackAlloc 560 s = .ok buf { s with stackSp := buf } := rfl
  obtain ⟨_, _, hAl, hStg⟩ := (bind_ok_iff ..).mp hStg
  rw [alloc] at hAl
  cases hAl
  have hG : ((do
      (storeU8 (buf + 544) 0 op >>= fun _ => storeU64 (buf + 544) 1 amount)
      writeMetasList L.metasPtr L.entries
      writeInfosList L.infosPtr L.views
      CPI.writeInstruction buf prog.keyPtr L.metasPtr 7 (buf + 544) 9) >>=
      fun _ => pure (buf, buf + 152)) { s with stackSp := buf } = .ok (buf0, infos0) u := by
    simpa only [L, entries, views, metasFirstLayout, writeMetasList, writeInfosList,
      bind_assoc, pure_bind, u64_add_assoc, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceMul, UInt64.reduceOfNat, UInt64.reduceAdd] using hStg
  obtain ⟨_, _, b1, hPure⟩ := (bind_ok_iff ..).mp hG
  rw [hBody] at b1
  cases b1
  have hInj := SvmStep.ok.inj hPure
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hInj.1
  cases hInj.2
  have hBufHi : buf.toNat + 560 ≤ STACK_MEM_HI.toNat := by
    have h560 : (560 : UInt64).toNat = 560 := rfl
    rw [h560] at hBufEq
    change (s.stackSp - 560).toNat + 560 ≤ STACK_MEM_HI.toNat
    rw [hBufEq]
    exact hRoom.2
  exact ⟨rfl, rfl, hBufHi, hWire, hSc, hCfg, hBr⟩

/-- `cpiDepositInsurance` makes a single `WellFormedCorePoolCpi` CPI call. -/
theorem cpiCallsWithin_cpiDepositInsurance {s0 s t : SvmState} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (hv : ValidSerializedInput s0 ACC_MEM_LO specs ixLen) (hLen : 10 ≤ specs.length)
    (hNd : ∀ k : Fin 10, (specs[k.val]'(by omega)).isDup = false)
    (hKeyNe : (specs[3]'(by omega)).key ≠ (specs[4]'(by omega)).key)
    (hDl : ∀ k : Fin 10, s.readU64 (accPtr ACC_MEM_LO specs k.val + ABI.accDataLenOffset) =
      (specs[k.val]'(by omega)).dataLen)
    (hK3 : readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO specs 3)) = (specs[3]'(by omega)).key)
    (hK4 : readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO specs 4)) = (specs[4]'(by omega)).key)
    {prog : AccountView} {accs amount : UInt64} {op : UInt8}
    (hRoom : StackRoom s 560) (hNz : (560 : UInt64) < s.stackSp)
    (hTbl : s.readU64 (accs + 0) = accPtr ACC_MEM_LO specs 3 ∧
      s.readU64 (accs + 8) = accPtr ACC_MEM_LO specs 4 ∧
      s.readU64 (accs + 16) = accPtr ACC_MEM_LO specs 2 ∧
      s.readU64 (accs + 24) = accPtr ACC_MEM_LO specs 5 ∧
      s.readU64 (accs + 32) = accPtr ACC_MEM_LO specs 6 ∧
      s.readU64 (accs + 40) = accPtr ACC_MEM_LO specs 7 ∧
      s.readU64 (accs + 48) = accPtr ACC_MEM_LO specs 8)
    (hRun : cpiDepositInsurance prog accs amount op s = .ok () t) :
    CpiCallsWithin WellFormedCorePoolCpi (cpiDepositInsurance prog accs amount op) s t := by
  rw [cpiDepositInsurance_eq_stage] at hRun ⊢
  obtain ⟨⟨buf0, infos0⟩, u, hStg, hRest⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨rc, mid, hInv, hReq⟩ := (bind_ok_iff ..).mp hRest
  have hFreeStg : CpiHandlerFree (cpiDepositStage prog accs amount op) := by
    unfold cpiDepositStage
    cpi_free
  refine cpiRunWithin_free_bind hFreeStg hStg (cpiHandler_eq_of_free hFreeStg hStg) ?_
  obtain ⟨rfl, rfl, hBufHi, hWire, hSc, _, _⟩ := cpiDepositStage_run hv hLen hNd hRoom hNz hTbl hStg
  have hK3u := slot_keyPtr_memReadPubkey_of_scratch hv hLen hNd hSc hRoom.2 (k := ⟨3, by decide⟩) hK3
  have hK4u := slot_keyPtr_memReadPubkey_of_scratch hv hLen hNd hSc hRoom.2 (k := ⟨4, by decide⟩) hK4
  have hWf := wf_of_seven_slots hv hLen hNd hKeyNe hDl hK3u hK4u (j2 := ⟨2, by decide⟩) (by decide) hBufHi hWire
  dsimp only [metasFirstLayout, CpiBufLayout.call, CpiCallArgs.inv, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceMul, UInt64.reduceOfNat] at hWf
  exact .bind (.invoke hWf hInv (sysInvokeSignedC_cpiHandler hInv))
    (.free (by cpi_free) hReq (cpiHandler_eq_of_free (by cpi_free) hReq))

#print axioms cpiHandler_eq_of_free
#print axioms cpiCallsWithin_cpiDepositInsurance

end Percolator.Verify.TypedAuthenticModuleCpiCalls

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticModuleCpiCalls."