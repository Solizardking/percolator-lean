import Percolator.Verify.AbstractVaultWithdrawPricing
import Percolator.Verify.TypedVaultWithdrawExists
import LeanSVM.Verify.CpiCommitted
import LeanSVM.Verify.CpiStaging
/-! Constructive PDA-signed `cpiVaultTransfer7` (`WithdrawCollateral`) forward existence and committed-mode payment
    readback for `PercolatorVault.handleWithdrawVault` (#82-B). -/
namespace Percolator.Verify.TypedVaultWithdrawCpi
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open Percolator Percolator.PercolatorVault LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem inAccMem_sub)

/-- `cpiVaultTransfer7` (no trailing markets) after its seven account-table loads. -/
def vtTail (percProg dex vaultPfl pda tokAcc mint dexVault tokProg : AccountView) (op : UInt8) (amount : UInt64)
    (vk : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 1208
  let metas := buf + 40
  let infos := buf + 280
  let data  := buf + 1120
  let sbuf  := buf + 1136
  storeU8  data 0 op
  storeU64 data 1 amount
  writeMeta metas        dex      1 0
  writeMeta (metas + 16) vaultPfl 1 0
  writeMeta (metas + 32) pda      0 1
  writeMeta (metas + 48) tokAcc   1 0
  writeMeta (metas + 64) mint     0 0
  writeMeta (metas + 80) dexVault 1 0
  writeMeta (metas + 96) tokProg  0 0
  writeAccountInfo infos         dex
  writeAccountInfo (infos + 56)  vaultPfl
  writeAccountInfo (infos + 112) pda
  writeAccountInfo (infos + 168) tokAcc
  writeAccountInfo (infos + 224) mint
  writeAccountInfo (infos + 280) dexVault
  writeAccountInfo (infos + 336) tokProg
  writeInstruction buf (AccountView.keyPtr percProg) metas 7 data 9
  let signersArr ← writePvPdaSeeds sbuf vk bump
  let rc ← sysInvokeSignedC buf infos 7 signersArr 1
  SolanaM.require (rc == 0) rc

theorem bind_loadU64_eq {α : Type} (p off : Ptr) (f : UInt64 → SolanaM α) (s : SvmState) :
    (loadU64 p off >>= f) s = f (s.readU64 (p + off)) s := rfl

theorem body_shape (percProg : AccountView) (accs7 : Ptr) (op : UInt8) (amount : UInt64) (vk : Ptr) (bump : UInt8)
    (ts : AccountView) (s : SvmState) :
    cpiVaultTransfer7 percProg accs7 op amount vk bump 1 ts 0 s =
    vtTail percProg (s.readU64 (accs7 + 0)) (s.readU64 (accs7 + 8)) (s.readU64 (accs7 + 16))
      (s.readU64 (accs7 + 24)) (s.readU64 (accs7 + 32)) (s.readU64 (accs7 + 40)) (s.readU64 (accs7 + 48))
      op amount vk bump s := by
  unfold cpiVaultTransfer7
  have hreq : ∀ (f : Unit → SolanaM Unit) (e : UInt64) (w : SvmState),
      (SolanaM.require ((0 : UInt64) ≤ MAX_LEGS) e >>= f) w = f () w := fun _ _ _ => rfl
  rw [hreq, bind_loadU64_eq, bind_loadU64_eq, bind_loadU64_eq, bind_loadU64_eq, bind_loadU64_eq,
    bind_loadU64_eq, bind_loadU64_eq]
  have h7 : (7 : UInt64) + 0 = 7 := by decide
  have hn : ¬ ((0 : UInt64) > 0) := by decide
  simp only [hn, h7, ↓reduceIte]
  rfl

/-- The seven CPI meta entries (`pda` is the only signer). -/
def vtEntries (dex vaultPfl pda tokAcc mint dexVault tokProg : AccountView) : List MetaEntry :=
  [(dex, 1, 0), (vaultPfl, 1, 0), (pda, 0, 1), (tokAcc, 1, 0), (mint, 0, 0), (dexVault, 1, 0), (tokProg, 0, 0)]

/-- CPI buffer layout of `cpiVaultTransfer7` for the stack buffer `buf` (infos at `buf + 280`). -/
def vtLayout (buf : Ptr) (dex vaultPfl pda tokAcc mint dexVault tokProg : AccountView) : CpiBufLayout :=
  ⟨buf, buf + 40, buf + 280, vtEntries dex vaultPfl pda tokAcc mint dexVault tokProg,
    [dex, vaultPfl, pda, tokAcc, mint, dexVault, tokProg], buf + 1136 + 56, 1⟩

theorem metas7_run {β : Type} {rest : Unit → SolanaM β} {b : Ptr}
    {dex vaultPfl pda tokAcc mint dexVault tokProg : AccountView} {s sM t : SvmState} {r : β}
    (hM : writeMetasList (b + 40) (vtEntries dex vaultPfl pda tokAcc mint dexVault tokProg) s = .ok () sM)
    (hr : rest () sM = .ok r t) :
    (writeMeta (b + 40) dex 1 0 >>= fun _ => writeMeta (b + 40 + 16) vaultPfl 1 0 >>= fun _ =>
      writeMeta (b + 40 + 32) pda 0 1 >>= fun _ => writeMeta (b + 40 + 48) tokAcc 1 0 >>= fun _ =>
      writeMeta (b + 40 + 64) mint 0 0 >>= fun _ => writeMeta (b + 40 + 80) dexVault 1 0 >>= fun _ =>
      writeMeta (b + 40 + 96) tokProg 0 0 >>= rest) s = .ok r t := by
  simp only [vtEntries, writeMetasList, u64_add_assoc, UInt64.reduceAdd] at hM ⊢
  simp only [bind_ok_iff, pure_ok_iff] at hM ⊢
  obtain ⟨⟨⟩, s1, h1, ⟨⟩, s2, h2, ⟨⟩, s3, h3, ⟨⟩, s4, h4, ⟨⟩, s5, h5, ⟨⟩, s6, h6, ⟨⟩, s7, h7, -, rfl⟩ := hM
  exact ⟨_, s1, h1, _, s2, h2, _, s3, h3, _, s4, h4, _, s5, h5, _, s6, h6, _, _, h7, hr⟩

theorem infos7_run {β : Type} {rest : Unit → SolanaM β} {b : Ptr}
    {dex vaultPfl pda tokAcc mint dexVault tokProg : AccountView} {s sI t : SvmState} {r : β}
    (hI : writeInfosList (b + 280) [dex, vaultPfl, pda, tokAcc, mint, dexVault, tokProg] s = .ok () sI)
    (hr : rest () sI = .ok r t) :
    (writeAccountInfo (b + 280) dex >>= fun _ => writeAccountInfo (b + 280 + 56) vaultPfl >>= fun _ =>
      writeAccountInfo (b + 280 + 112) pda >>= fun _ => writeAccountInfo (b + 280 + 168) tokAcc >>= fun _ =>
      writeAccountInfo (b + 280 + 224) mint >>= fun _ => writeAccountInfo (b + 280 + 280) dexVault >>= fun _ =>
      writeAccountInfo (b + 280 + 336) tokProg >>= rest) s = .ok r t := by
  simp only [writeInfosList, u64_add_assoc, UInt64.reduceAdd] at hI ⊢
  simp only [bind_ok_iff, pure_ok_iff] at hI ⊢
  obtain ⟨⟨⟩, s1, h1, ⟨⟩, s2, h2, ⟨⟩, s3, h3, ⟨⟩, s4, h4, ⟨⟩, s5, h5, ⟨⟩, s6, h6, ⟨⟩, s7, h7, -, rfl⟩ := hI
  exact ⟨_, s1, h1, _, s2, h2, _, s3, h3, _, s4, h4, _, s5, h5, _, s6, h6, _, _, h7, hr⟩

theorem op_run {β : Type} {rest : Unit → SolanaM β} {p : Ptr} {op : UInt8} {amount : UInt64}
    {s s2 t : SvmState} {r : β}
    (h : (storeU8 p 0 op >>= fun _ => storeU64 p 1 amount) s = .ok () s2) (hr : rest () s2 = .ok r t) :
    (storeU8 p 0 op >>= fun _ => storeU64 p 1 amount >>= rest) s = .ok r t := by
  obtain ⟨_, s1, h1, h2⟩ := (bind_ok_iff ..).mp h
  exact (bind_ok_iff ..).mpr ⟨(), s1, h1, (bind_ok_iff ..).mpr ⟨(), s2, h2, hr⟩⟩

export CpiStaging (CfgKept)
export CpiCommitted (infoMember resolve_mem CpiFoot)
export Percolator.Verify.AbstractVaultWithdrawPricing (GateWords)

/-- The PDA seed writer always succeeds, keeps the configuration, and is the library 3-seed signer buffer. -/
theorem seeds_run (sbuf vk : Ptr) (bump : UInt8) (s : SvmState) (hNW : sbuf.toNat + 72 ≤ 2 ^ 64) :
    ∃ s', writePvPdaSeeds sbuf vk bump s = .ok (sbuf + 56) s' ∧ CfgKept s s' ∧ s'.cpiTrace = s.cpiTrace ∧
      s'.callerSlotPrivileges = s.callerSlotPrivileges ∧ s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧
      s'.callerProgramId = s.callerProgramId ∧ s'.txDataAllocated = s.txDataAllocated ∧ s'.slot = s.slot ∧
      SplTokenSpecs.Pda3BufAt s' sbuf TAG_PV_AUTH vk bump ∧ ∀ x, ¬ inSpanNat sbuf 72 x → s'.mem x = s.mem x := by
  obtain ⟨s', h, cfg, tr, pv⟩ : ∃ s', writePvPdaSeeds sbuf vk bump s = .ok (sbuf + 56) s' ∧ CfgKept s s' ∧
      s'.cpiTrace = s.cpiTrace ∧ s'.callerSlotPrivileges = s.callerSlotPrivileges :=
    ⟨_, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
  obtain ⟨-, sp, hd, cp, tx, sl, pb, fr, -⟩ :=
    CpiStaging.writePdaSigner3_ok_spec sbuf TAG_PV_AUTH vk bump s s' _ hNW h
  exact ⟨s', h, cfg, tr, pv, sp, hd, cp, tx, sl, pb, fr⟩

theorem vt_fits {s : SvmState} {buf : Ptr} (bg : CpiScratchBudget s 1208 buf)
    (dex vaultPfl pda tokAcc mint dexVault tokProg : AccountView) :
    (vtLayout buf dex vaultPfl pda tokAcc mint dexVault tokProg).Fits buf s.stackSp := by
  have bn : buf.toNat + 1208 = s.stackSp.toNat := by
    have h1 := bg.bNat
    have h2 := bg.room.1
    change buf.toNat = s.stackSp.toNat - (1208 : UInt64).toNat at h1
    have : (1208 : UInt64).toNat = 1208 := rfl
    omega
  have hi := bg.room.2
  have m40 : (buf + 40).toNat = buf.toNat + 40 := u64_add_toNat_noWrap (by
    have : (40 : UInt64).toNat = 40 := rfl
    have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    omega)
  have m280 : (buf + 280).toNat = buf.toNat + 280 := u64_add_toNat_noWrap (by
    have : (280 : UInt64).toNat = 280 := rfl
    have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    omega)
  refine ⟨⟨Nat.le_refl _, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, hi, Or.inl ?_, Or.inl ?_, Or.inl ?_,
    by simp [vtLayout, vtEntries], by simp [vtLayout, vtEntries]⟩
  all_goals simp only [vtLayout, vtEntries, List.length_cons, List.length_nil, m40, m280]
  all_goals omega

theorem marshal_stage {s : SvmState} {percProg dex vaultPfl pda tokAcc mint dexVault tokProg : AccountView}
    {op : UInt8} {amount : UInt64} {buf : Ptr} (bg : CpiScratchBudget s 1208 buf)
    (mems : ∀ a ∈ [dex, vaultPfl, pda, tokAcc, mint, dexVault, tokProg], inAccMem a 88) :
    let L := vtLayout buf dex vaultPfl pda tokAcc mint dexVault tokProg
    ∃ s2 sM sI sX, (storeU8 (buf + 1120) 0 op >>= fun _ => storeU64 (buf + 1120) 1 amount)
        { s with stackSp := buf } = .ok () s2 ∧
      writeMetasList (buf + 40) L.entries s2 = .ok () sM ∧ writeInfosList (buf + 280) L.views sM = .ok () sI ∧
      writeInstruction buf percProg.keyPtr (buf + 40) 7 (buf + 1120) 9 sI = .ok () sX ∧
      CpiInvokeSpec s sX L.call percProg ⟨buf + 1120, 9⟩ L.entries L.views ∧
      CpiScratchFrame buf s.stackSp s sX ∧ CfgKept s sX ∧
      MetasReady sX (buf + 40) L.entries ∧ InfosReady s sX (buf + 280) L.views ∧
      IxHdrReady sX buf percProg.keyPtr (buf + 40) 7 (buf + 1120) 9 ∧
      BytesReady sX (buf + 1120) ([op] ++ u64ToLeBytes amount) ∧
      ∀ x, ¬ inSpanNat buf 1120 x → sX.mem x = s2.mem x := by
  exact CpiStaging.stageWord (L := vtLayout buf dex vaultPfl pda tokAcc mint dexVault tokProg)
    (km := 40) (ki := 280) (kd := 1120) percProg op amount bg
    (vt_fits bg dex vaultPfl pda tokAcc mint dexVault tokProg) mems rfl rfl rfl
    (by decide) (by simp [vtLayout, vtEntries]) (by simp [vtLayout]) (by decide)

/-- Committed mode copies every byte of a writable account's original data window, whatever its owner. -/
theorem committed_addr_writable {mem prop : Ptr → UInt8} {inv : CpiInvocation} {info : CpiAccountInfo} {x : Ptr}
    (hMem : info ∈ inv.infos) (hWrt : cpiMetaAllowsWrite mem inv info = true)
    (nw : info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (hLenMax : info.dataLen ≤ MAX_ACCOUNT_DATA_LEN) (hIn : x - info.dataPtr < info.dataLen) :
    cpiAddrWritable mem prop inv x .committed = true := by
  have _ := nw
  exact CpiCommitted.committed_addr_writable hMem hWrt hLenMax hIn

/-- The marshalled `WithdrawCollateral` layout at caller state `s`. -/
abbrev VL (s : SvmState) (dex vaultPfl pda tokAcc mint dexVault tokProg : AccountView) : CpiBufLayout :=
  vtLayout (s.stackSp - 1208) dex vaultPfl pda tokAcc mint dexVault tokProg

/-- All withdrawal CPIs use the same committed transfer contract.
    Only the physical layout and the choice of equivalent gate differ. -/
def Payment (gate : (Ptr → UInt64) → Ptr → Prop) (s : SvmState)
    (program portfolio dest vault : AccountView) (L : CpiBufLayout) (amount : UInt64) : Prop :=
  ∀ u, u.txDataAllocated = s.txDataAllocated →
    CpiInvokeSpec s u L.call program ⟨s.stackSp - 1208 + 1120, 9⟩ L.entries L.views →
    memReadBytes u.mem (L.call.inv u).dataPtr 9 = [IxOp.withdrawCollateral] ++ u64ToLeBytes amount →
    cpiPrivilegesValid u.mem (L.call.inv u) = true →
    ∃ prop, cpiDataLensValid u.mem prop (L.call.inv u) (L.call.inv u).infos = true ∧
      s.cpiHandler u.mem (L.call.inv u) = (0, prop) ∧
      (cpiModeOf u (L.call.inv u) == .committed → cpiCommittedWritebackOk u.mem prop (L.call.inv u) = true) ∧
      s.txDataAllocated ≤ s.txDataAllocated + cpiTotalDataIncrease u.mem prop (L.call.inv u) (L.call.inv u).infos ∧
      s.txDataAllocated + cpiTotalDataIncrease u.mem prop (L.call.inv u) (L.call.inv u).infos ≤ MAX_TX_DATA_ALLOC ∧
      memReadU64 prop (dest.dataPtr + SPL_TOKEN_AMOUNT_OFF) =
        memReadU64 u.mem (dest.dataPtr + SPL_TOKEN_AMOUNT_OFF) + amount ∧
      memReadU64 prop (vault.dataPtr + SPL_TOKEN_AMOUNT_OFF) =
        memReadU64 u.mem (vault.dataPtr + SPL_TOKEN_AMOUNT_OFF) - amount ∧
      (memReadU64 u.mem (dest.dataPtr + SPL_TOKEN_AMOUNT_OFF)).toNat + amount.toNat < 2 ^ 64 ∧
      amount.toNat ≤ (memReadU64 u.mem (vault.dataPtr + SPL_TOKEN_AMOUNT_OFF)).toNat ∧
      gate (memReadU64 prop) portfolio.dataPtr

def CoreVaultWithdrawPaymentContract (s : SvmState) (percProg dex vaultPfl pda destTok mint dexVault tokProg :
    AccountView) (amount : UInt64) : Prop :=
  Payment GateWords s percProg vaultPfl destTok dexVault
    (VL s dex vaultPfl pda destTok mint dexVault tokProg) amount

/-- Account geometry of the seven CPI accounts at the caller state. -/
structure VtGeom (s : SvmState) (dex vaultPfl pda destTok mint dexVault tokProg : AccountView) : Prop where
  span : ∀ a ∈ [dex, vaultPfl, pda, destTok, mint, dexVault, tokProg],
    a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64
  lenMax : ∀ a ∈ [vaultPfl, destTok, dexVault], s.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN
  pFit : PflOff.size.toNat ≤ (s.readU64 (vaultPfl + ABI.accDataLenOffset)).toNat
  dFit : SPL_TOKEN_AMOUNT_OFF.toNat + 8 ≤ (s.readU64 (destTok + ABI.accDataLenOffset)).toNat
  vFit : SPL_TOKEN_AMOUNT_OFF.toNat + 8 ≤ (s.readU64 (dexVault + ABI.accDataLenOffset)).toNat

/-- PDA 3-seed signature validity for `writePvPdaSeeds` at `buf + 1136`. -/
theorem vt_pda_signed {s sS : SvmState} {buf vk : Ptr} {pda : AccountView} {bump : UInt8}
    (bn : buf.toNat + 1208 = s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (scS : CpiScratchFrame buf s.stackSp s sS) (mPda : inAccMem pda 88)
    (vkHi : STACK_MEM_HI.toNat ≤ vk.toNat) (vkNW : vk.toNat + 32 ≤ 2 ^ 64)
    (callerLen : s.callerProgramId.length = 32)
    (pb : SplTokenSpecs.Pda3BufAt sS (buf + 1136) TAG_PV_AUTH vk bump)
    (pdaEq : pdaDerive (pda3SeedsBytes TAG_PV_AUTH (readPubkey s vk) bump) s.callerProgramId =
      pubkeyToBytes (accKey s pda))
    (offCurve : ConcreteIsOffCurvePda (accKey s pda)) :
    cpiSignedBySeeds sS.mem sS.callerProgramId (AccountView.keyPtr pda) (buf + 1136 + 56) 1 = true := by
  have hLim : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have b1104 : (buf + 1104).toNat = buf.toNat + 1104 := u64_add_toNat_noWrap (by
    have : (1104 : UInt64).toNat = 1104 := rfl
    omega)
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := pb
  have h := ConstructiveAuto.pda3_signedBySeeds_ok s sS sS vk pda TAG_PV_AUTH bump (buf + 1104) callerLen
    scS.caller (by omega) (by omega) vkHi vkNW (Nat.le_trans (by decide) mPda.1)
    (by have := mPda.2
        omega) (fun _ _ => rfl) (fun x hx => scS.agreeAbove x (by omega))
    (by simpa only [u64_add_assoc, UInt64.reduceAdd, u64_add_0] using t0)
    (by simpa only [u64_add_assoc, UInt64.reduceAdd, u64_add_0] using t1)
    (by simpa only [u64_add_assoc, UInt64.reduceAdd, u64_add_0] using t2)
    (by simpa only [u64_add_assoc, UInt64.reduceAdd, u64_add_0] using t3)
    (by simpa only [u64_add_assoc, UInt64.reduceAdd, u64_add_0] using t4)
    (by simpa only [u64_add_assoc, UInt64.reduceAdd, u64_add_0] using t5)
    (by simpa only [u64_add_assoc, UInt64.reduceAdd, u64_add_0] using t6)
    (by simpa only [u64_add_assoc, UInt64.reduceAdd, u64_add_0] using t7)
    (by simpa only [u64_add_assoc, UInt64.reduceAdd, u64_add_0] using t8)
    (by simpa only [u64_add_assoc, UInt64.reduceAdd, u64_add_0] using t9) pdaEq offCurve
  simpa only [u64_add_assoc, UInt64.reduceAdd] using h

/-- Linked `percProg` resolves to `.committed` mode after scratch staging. -/
theorem vt_cpiMode_committed {s sS : SvmState} {call : CpiCallArgs} {percProg : AccountView}
    {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    (wireS : CpiInvokeSpec s sS call percProg ix entries views)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (mProg : inAccMem percProg 88)
    (hLk : sS.linkedCalleeProgs = s.linkedCalleeProgs)
    (link : s.linkedCalleeProgs.contains (pubkeyToBytes (accKey s percProg)) = true) :
    cpiModeOf sS (call.inv sS) = .committed := by
  unfold cpiModeOf
  have kb : memReadBytes sS.mem (call.inv sS).progKeyPtr 32 = pubkeyToBytes (accKey s percProg) := by
    rw [wireS.programPtr]
    refine (memReadBytes_32_eq_pubkeyToBytes ..).trans (congrArg pubkeyToBytes ?_)
    have a8 : percProg.keyPtr.toNat = percProg.toNat + 8 := u64_add_ofNat_toNat_noWrap (k := 8) (by
      have := mProg.2
      omega)
    exact readPubkey_eq_of_memEqRange (by have := mProg.2
                                          omega) fun x hx =>
      wireS.above x (by
        have := mProg.1
        have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        have := hx.1
        omega)
  rw [hLk, kb, link]
  rfl

/-- Committed-mode post-state readbacks (`destTok`, `dexVault`, `GateWords`) for a vault withdraw CPI. -/
theorem vt_committed_post {s sS t : SvmState} {call : CpiCallArgs}
    {percProg vaultPfl destTok dexVault : AccountView} {ix : LeanSVM.ByteSlice}
    {entries : List MetaEntry} {views : List AccountView} {prop : Ptr → UInt8} {amount : UInt64}
    (spec : CpiForwardSpec s sS t call percProg ix entries views 1208)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (mems : ∀ a ∈ views, inAccMem a 88) (nodup : (views.map (accKey s)).Nodup)
    (com : cpiModeOf sS (call.inv sS) = .committed) (hprop : proposal call sS = prop)
    (hSp : ∀ a ∈ views, a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (hLM : ∀ a ∈ [vaultPfl, destTok, dexVault], s.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN)
    (memVOf : ∀ b ∈ [vaultPfl, destTok, dexVault], b ∈ views)
    (hIdx1 : (expectedCpiMetasList entries)[1]? = some (expectedCpiMeta vaultPfl 1 0))
    (hIdx3 : (expectedCpiMetasList entries)[3]? = some (expectedCpiMeta destTok 1 0))
    (hIdx5 : (expectedCpiMetasList entries)[5]? = some (expectedCpiMeta dexVault 1 0))
    (pFit : PflOff.size.toNat ≤ (s.readU64 (vaultPfl + ABI.accDataLenOffset)).toNat)
    (dFit : SPL_TOKEN_AMOUNT_OFF.toNat + 8 ≤ (s.readU64 (destTok + ABI.accDataLenOffset)).toNat)
    (vFit : SPL_TOKEN_AMOUNT_OFF.toNat + 8 ≤ (s.readU64 (dexVault + ABI.accDataLenOffset)).toNat)
    (c6 : memReadU64 prop (AccountView.dataPtr destTok + SPL_TOKEN_AMOUNT_OFF) =
      memReadU64 sS.mem (AccountView.dataPtr destTok + SPL_TOKEN_AMOUNT_OFF) + amount)
    (c7 : memReadU64 prop (AccountView.dataPtr dexVault + SPL_TOKEN_AMOUNT_OFF) =
      memReadU64 sS.mem (AccountView.dataPtr dexVault + SPL_TOKEN_AMOUNT_OFF) - amount)
    (c6b : (memReadU64 sS.mem (AccountView.dataPtr destTok + SPL_TOKEN_AMOUNT_OFF)).toNat + amount.toNat < 2 ^ 64)
    (c7b : amount.toNat ≤ (memReadU64 sS.mem (AccountView.dataPtr dexVault + SPL_TOKEN_AMOUNT_OFF)).toNat)
    (c8 : GateWords (memReadU64 prop) (AccountView.dataPtr vaultPfl)) :
    splBalance t destTok = splBalance s destTok + amount ∧
    splBalance t dexVault = splBalance s dexVault - amount ∧
    (splBalance s destTok).toNat + amount.toNat < 2 ^ 64 ∧
    amount.toNat ≤ (splBalance s dexVault).toNat ∧
    GateWords t.readU64 (AccountView.dataPtr vaultPfl) := by
  have rdU : ∀ x, inAccMem x 8 → memReadU64 sS.mem x = s.readU64 x := fun x hx => by
    rw [memReadU64_eq_readU64 sS]
    exact readU64_eq_of_memEqRange (by have := hx.2
                                       omega) fun y hy => spec.wire.above y (by
      unfold inSpan at hy
      have := hx.1
      omega)
  have inAcc (b : AccountView) (off : UInt64) (hb : b ∈ [destTok, dexVault])
      (fit : off.toNat + 8 ≤ (s.readU64 (b + ABI.accDataLenOffset)).toNat) : inAccMem (b.dataPtr + off) 8 := by
    have memV := memVOf b (List.mem_cons_of_mem _ hb)
    have ge := inAccMem_dataPtr_ge (mems b memV)
    have hsp := hSp b memV
    have := u64_add_toNat_noWrap (a := b.dataPtr) (b := off) (by omega)
    exact ⟨by omega, by omega⟩
  have windows : ∀ v ∈ views, AccWindow v := fun v hv => AccWindow.of_inAccMem88 (mems v hv)
  have cv (b : AccountView) (off : UInt64) (i : Nat) (hb : b ∈ [vaultPfl, destTok, dexVault])
      (idx : (expectedCpiMetasList entries)[i]? = some (expectedCpiMeta b 1 0))
      (fit : off.toNat + 8 ≤ (s.readU64 (b + ABI.accDataLenOffset)).toNat) :
      t.readU64 (b.dataPtr + off) = memReadU64 prop (b.dataPtr + off) := by
    have memV := memVOf b hb
    obtain ⟨q, found⟩ := resolve_mem views call.infosPtr nodup (a := b) memV
    rw [← hprop]
    exact CpiCommitted.committed_view_u64 spec hi (windows b memV) windows idx found (by decide) com (hLM b hb) fit
  have gF (off : UInt64) (fit : off.toNat + 8 ≤ PflOff.size.toNat) :
      t.readU64 (AccountView.dataPtr vaultPfl + off) = memReadU64 prop (AccountView.dataPtr vaultPfl + off) :=
    cv vaultPfl off 1 (by simp) hIdx1 (Nat.le_trans fit pFit)
  have hDest := rdU _ (inAcc destTok _ (by simp) dFit)
  have hVault := rdU _ (inAcc dexVault _ (by simp) vFit)
  refine ⟨by unfold splBalance
             rw [cv destTok _ 3 (by simp) hIdx3 dFit, c6, hDest],
    by unfold splBalance
       rw [cv dexVault _ 5 (by simp) hIdx5 vFit, c7, hVault],
    by unfold splBalance
       rw [← hDest]
       exact c6b,
    by unfold splBalance
       rw [← hVault]
       exact c7b, ?_⟩
  unfold GateWords at c8 ⊢
  simp only [gF PflOff.totalIm (by decide), gF PflOff.capital (by decide), gF PflOff.totalLockedMm (by decide)]
  exact c8

end Percolator.Verify.TypedVaultWithdrawCpi

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultWithdrawCpi."
