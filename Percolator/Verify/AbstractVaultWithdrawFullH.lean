import Percolator.Verify.AbstractVaultWithdrawFullG
namespace Percolator.Verify.AbstractVaultWithdrawFull
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open Percolator Percolator.PercolatorVault LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem inAccMem_sub)
open Percolator.Verify.AbstractReduceOnlySeq
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultWithdrawCpi
open Percolator.Verify.AbstractVaultWithdrawFinal
open Percolator.Verify.AbstractVaultWithdrawMarket
/-- Generalized forward existence of PDA-signed `cpiVaultTransfer7` (`WithdrawCollateral`) for
    `0 ≤ k ≤ 8` trailing read-only market accounts (`7 + k` CPI accounts via `appendTrailReadonlyLoop`),
    with committed-mode economic readback (`destTok`, `dexVault`, `GateWords`). -/
theorem cpiVaultTransfer7_trail_committed_exists {s : SvmState}
    {percProg dex vaultPfl pda destTok mint dexVault tokProg : AccountView}
    {mkts : List AccountView} {accs7 vk : Ptr} {amount : UInt64} {bump : UInt8}
    (table : s.readU64 (accs7 + 0) = dex ∧ s.readU64 (accs7 + 8) = vaultPfl ∧ s.readU64 (accs7 + 16) = pda ∧
      s.readU64 (accs7 + 24) = destTok ∧ s.readU64 (accs7 + 32) = mint ∧ s.readU64 (accs7 + 40) = dexVault ∧
      s.readU64 (accs7 + 48) = tokProg)
    (hlen : mkts.length ≤ 8)
    (room : StackRoom s 1208) (bufNz : (1208 : UInt64) < s.stackSp)
    (mems : ∀ a ∈ vtViewsTrail dex vaultPfl pda destTok mint dexVault tokProg mkts, inAccMem a 88)
    (mProg : inAccMem percProg 88)
    (callerSlots : ∀ a ∈ vtViewsTrail dex vaultPfl pda destTok mint dexVault tokProg mkts, CallerAccount s a)
    (nodup : ((vtViewsTrail dex vaultPfl pda destTok mint dexVault tokProg mkts).map (accKey s)).Nodup)
    (wDex : SplTokenSpecs.accCallerWritable s dex = true)
    (wPfl : SplTokenSpecs.accCallerWritable s vaultPfl = true)
    (wDest : SplTokenSpecs.accCallerWritable s destTok = true)
    (wDexV : SplTokenSpecs.accCallerWritable s dexVault = true)
    (hnd : ∀ m ∈ mkts, s.readU8 m = ABI.nonDupMarker)
    (hc : TrailCursors (trailStartOf mkts) mkts s)
    (vkHi : STACK_MEM_HI.toNat ≤ vk.toNat) (vkNW : vk.toNat + 32 ≤ 2 ^ 64)
    (callerLen : s.callerProgramId.length = 32)
    (pdaEq : pdaDerive (pda3SeedsBytes TAG_PV_AUTH (readPubkey s vk) bump) s.callerProgramId =
      pubkeyToBytes (accKey s pda))
    (offCurve : ConcreteIsOffCurvePda (accKey s pda))
    (noBase : s.cpiBaselineMem = none)
    (link : s.linkedCalleeProgs.contains (pubkeyToBytes (accKey s percProg)) = true)
    (G : VtGeomTrail s dex vaultPfl pda destTok mint dexVault tokProg mkts)
    (C : CoreVaultWithdrawTrailPaymentContract s percProg dex vaultPfl pda destTok mint dexVault tokProg
      mkts amount) :
    ∃ sPost, cpiVaultTransfer7 percProg accs7 IxOp.withdrawCollateral amount vk bump 1
        (trailStartOf mkts) (UInt64.ofNat mkts.length) s = .ok () sPost ∧
      splBalance sPost destTok = splBalance s destTok + amount ∧
      splBalance sPost dexVault = splBalance s dexVault - amount ∧
      (splBalance s destTok).toNat + amount.toNat < 2 ^ 64 ∧
      amount.toNat ≤ (splBalance s dexVault).toNat ∧
      GateWords sPost.readU64 (AccountView.dataPtr vaultPfl) ∧
      MemStackOr s sPost (CpiFoot s (vtViewsTrail dex vaultPfl pda destTok mint dexVault tokProg mkts)) ∧
      ∃ u, u.txDataAllocated = s.txDataAllocated ∧
        memReadBytes u.mem ((VLTrail s dex vaultPfl pda destTok mint dexVault tokProg mkts).call.inv u).dataPtr 9 =
          [IxOp.withdrawCollateral] ++ u64ToLeBytes amount ∧
        CpiForwardSpec s u sPost (VLTrail s dex vaultPfl pda destTok mint dexVault tokProg mkts).call
          percProg ⟨s.stackSp - 1208 + 1120, 9⟩
          (VLTrail s dex vaultPfl pda destTok mint dexVault tokProg mkts).entries
          (VLTrail s dex vaultPfl pda destTok mint dexVault tokProg mkts).views 1208 := by
  unfold CoreVaultWithdrawTrailPaymentContract Payment VLTrail at C
  generalize hbuf : s.stackSp - 1208 = buf at C
  have bg : CpiScratchBudget s 1208 buf := hbuf ▸ CpiScratchBudget.of_room room bufNz
  obtain ⟨hAlloc, -, -⟩ := CpiScratchBudget.alloc_frame_eq (reserve := 1208) rfl room bufNz hbuf
  obtain ⟨s2, sM, sI, sT, sX, hOp, hM, hI, hT, hX, scX, cfgX, metasR, infosR, hdrR, bytesR⟩ :=
    marshal_trail_stage (percProg := percProg) (op := IxOp.withdrawCollateral) (amount := amount)
      bg hlen mems hnd hc
  have bn := buf1208_nat bg
  have hi := room.2
  have hLim : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have b40 : (buf + 40).toNat = buf.toNat + 40 := buf1208_off bg 40 (by decide)
  have b280 : (buf + 280).toNat = buf.toNat + 280 := buf1208_off bg 280 (by decide)
  have sb : (buf + 1136).toNat = buf.toNat + 1136 := buf1208_off bg 1136 (by decide)
  obtain ⟨sS, hS, cfgS, trS, prS, spS, hdS, cpS, txS, slS, pb, fr⟩ :=
    seeds_run (buf + 1136) vk bump sX (by omega)
  have scS : CpiScratchFrame buf s.stackSp s sS :=
    ⟨spS.trans scX.sp, hdS.trans scX.handler, cpS.trans scX.caller, txS.trans scX.txAlloc,
      slS.trans scX.slot, trS.trans scX.trace, prS.trans scX.privileges, fun x hx =>
      (fr x (by unfold inSpanNat
                have : (72 : UInt64).toNat = 72 := rfl
                omega)).trans (scX.outside x hx)⟩
  have signed := vt_pda_signed bn hi scS (mems pda (by simp [vtViewsTrail])) vkHi vkNW callerLen pb pdaEq offCurve
  have gnz : buf + 1136 + 56 ≠ 0 := by
    rw [u64_add_assoc]
    exact bg.off_ne_zero (k := 1136 + 56) (by decide)
  have eL1 := vtEntriesTrail_len dex vaultPfl pda destTok mint dexVault tokProg mkts
  have eL2 := vtViewsTrail_len dex vaultPfl pda destTok mint dexVault tokProg mkts
  have metasS := metasR.preserve (W := inSpanNat (buf + 1136) 72) fr fun x hx => by
    dsimp only [vtLayoutTrail] at hx
    unfold inSpanNat at hx ⊢
    omega
  have infosS := infosR.preserve (W := inSpanNat (buf + 1136) 72) fr fun x hx => by
    dsimp only [vtLayoutTrail] at hx
    unfold inSpanNat at hx ⊢
    omega
  have hdrS := hdrR.preserve (W := inSpanNat (buf + 1136) 72) fr fun x hx => by
    unfold inSpanNat at hx ⊢
    svm_frame_arith
  have hlen9 : ([IxOp.withdrawCollateral] ++ u64ToLeBytes amount).length = 9 := by simp [u64ToLeBytes]
  have bytesS := bytesR.preserveSpan bg (k2 := 1136) (w2 := 72) (by decide) (by decide) hlen9 (by decide) fr
  have wireS := CpiInvokeSpec.of_slices (ix := ⟨buf + 1120, 9⟩)
    (L := vtLayoutTrail buf dex vaultPfl pda destTok mint dexVault tokProg mkts) scS metasS infosS hdrS
  have entWin : ∀ e ∈ (vtLayoutTrail buf dex vaultPfl pda destTok mint dexVault tokProg mkts).entries,
      AccWindow e.1 := fun e he => by
    simp only [vtLayoutTrail, vtEntriesTrail, vtEntries, trailEntries, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_map] at he
    rcases he with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨m, hm, rfl⟩
    all_goals exact AccWindow.of_inAccMem88 (mems _ (by simp [vtViewsTrail, *]))
  have priv : ∀ e ∈ (vtLayoutTrail buf dex vaultPfl pda destTok mint dexVault tokProg mkts).entries,
      ∃ v ∈ (vtLayoutTrail buf dex vaultPfl pda destTok mint dexVault tokProg mkts).views,
      accKey s v = accKey s e.1 ∧
      (e.2.1 ≠ 0 → SplTokenSpecs.accCallerWritable s v = true) ∧
      (e.2.2 ≠ 0 → SplTokenSpecs.accCallerSigner s v = true ∨
        cpiSignedBySeeds sS.mem sS.callerProgramId v.keyPtr
          (vtLayoutTrail buf dex vaultPfl pda destTok mint dexVault tokProg mkts).groups
          (vtLayoutTrail buf dex vaultPfl pda destTok mint dexVault tokProg mkts).count = true) := fun e he => by
    simp only [vtLayoutTrail, vtEntriesTrail, vtEntries, trailEntries, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_map] at he
    rcases he with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨m, hm, rfl⟩
    · exact ⟨dex, by simp [vtLayoutTrail, vtViewsTrail], rfl, fun _ => wDex, fun h => absurd rfl h⟩
    · exact ⟨vaultPfl, by simp [vtLayoutTrail, vtViewsTrail], rfl, fun _ => wPfl, fun h => absurd rfl h⟩
    · exact ⟨pda, by simp [vtLayoutTrail, vtViewsTrail], rfl, fun h => absurd rfl h, fun _ => Or.inr signed⟩
    · exact ⟨destTok, by simp [vtLayoutTrail, vtViewsTrail], rfl, fun _ => wDest, fun h => absurd rfl h⟩
    · exact ⟨mint, by simp [vtLayoutTrail, vtViewsTrail], rfl, fun h => absurd rfl h, fun h => absurd rfl h⟩
    · exact ⟨dexVault, by simp [vtLayoutTrail, vtViewsTrail], rfl, fun _ => wDexV, fun h => absurd rfl h⟩
    · exact ⟨tokProg, by simp [vtLayoutTrail, vtViewsTrail], rfl, fun h => absurd rfl h, fun h => absurd rfl h⟩
    · exact ⟨m, by simp [vtLayoutTrail, vtViewsTrail, hm], rfl, fun h => absurd rfl h, fun h => absurd rfl h⟩
  obtain ⟨t, hSys, spec⟩ := CpiMarshalForward.of_slices_forward (err := id) (reserve := 1208) (program := percProg)
    (ix := ⟨buf + 1120, 9⟩) (vt_fits_trail bg dex vaultPfl pda destTok mint dexVault tokProg mkts hlen)
    scS metasS infosS hdrS (by omega) bg.nz0 (fun _ => bg.off_ne_zero (k := 40) (by decide))
    (fun _ => bg.off_ne_zero (k := 280) (by decide)) (by decide : (1 : UInt64) ≤ MAX_CPI_SIGNERS) (fun _ => gnz)
    entWin (fun a ha => AccWindow.of_inAccMem88 (mems a ha)) nodup priv
    (fun h => by rw [(cfgS.1.trans cfgX.1).trans noBase] at h
                 cases h)
    (fun hPriv => by
      obtain ⟨prop, c1, c2, c3, c4, c5, -⟩ := C sS scS.txAlloc wireS (wireS.bytes_of_ready_len bytesS hlen9) hPriv
      exact ⟨prop, c1, c2, c3, c4, c5⟩) callerSlots
  obtain ⟨prop, -, c2, -, -, -, c6, c7, c6b, c7b, c8⟩ :=
    C sS scS.txAlloc wireS (wireS.bytes_of_ready_len bytesS hlen9) spec.ok.privileges
  obtain ⟨p1, p2, p3, p4, p5⟩ := vt_committed_post spec hi mems nodup
    (vt_cpiMode_committed wireS hi mProg (cfgS.2.2.trans cfgX.2.2) link) (spec.handler_prop c2) G.span G.lenMax
    (fun b hb => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      all_goals simp [vtLayoutTrail, vtViewsTrail])
    (by simp [vtLayoutTrail, vtEntriesTrail, vtEntries, expectedCpiMetasList])
    (by simp [vtLayoutTrail, vtEntriesTrail, vtEntries, expectedCpiMetasList])
    (by simp [vtLayoutTrail, vtEntriesTrail, vtEntries, expectedCpiMetasList])
    G.pFit G.dFit G.vFit c6 c7 c6b c7b c8
  refine ⟨t, ?_, p1, p2, p3, p4, p5, fun x hx => ?_, ⟨sS, scS.txAlloc,
    by simpa only [VLTrail, hbuf] using wireS.bytes_of_ready_len bytesS hlen9,
    by simpa only [VLTrail, hbuf] using spec⟩⟩
  · unfold cpiVaultTransfer7
    have hle : decide (UInt64.ofNat mkts.length ≤ MAX_LEGS) = true := decide_eq_true (UInt64.le_iff_toNat_le.mpr (by
      change (UInt64.ofNat mkts.length).toNat ≤ 8
      rw [u64_ofNat_toNat_lt (by omega)]
      exact hlen))
    have ldT : ∀ {o v : UInt64}, s.readU64 (accs7 + o) = v → loadU64 accs7 o s = .ok v s := fun {o v} h => by
      change SvmStep.ok (s.readU64 (accs7 + o)) s = SvmStep.ok v s
      rw [h]
    rw [bind_okV (require_succeeds _ _ s hle), bind_okV (ldT table.1), bind_okV (ldT table.2.1),
      bind_okV (ldT table.2.2.1), bind_okV (ldT table.2.2.2.1), bind_okV (ldT table.2.2.2.2.1),
      bind_okV (ldT table.2.2.2.2.2.1), bind_okV (ldT table.2.2.2.2.2.2)]
    refine (bind_ok_iff ..).mpr ⟨buf, _, hAlloc, op_run hOp (metas7_run hM (infos7_run hI ?_))⟩
    have eCallInv : (7 + UInt64.ofNat mkts.length) =
        (vtLayoutTrail buf dex vaultPfl pda destTok mint dexVault tokProg mkts).call.infosLen :=
      ((congrArg UInt64.ofNat eL2).trans (UInt64.ofNat_add ..)).symm
    have afterTrail : (do
        let nAccs := 7 + UInt64.ofNat mkts.length
        writeInstruction buf percProg.keyPtr (buf + 40) nAccs (buf + 1120) 9
        let rc ← if (1 : UInt8) != 0 then do
            let signersArr ← writePvPdaSeeds (buf + 1136) vk bump
            sysInvokeSignedC buf (buf + 280) nAccs signersArr 1
          else sysInvokeSignedC buf (buf + 280) nAccs 0 0
        SolanaM.require (rc == 0) rc) sT = .ok () t := by
      rw [bind_okV hX]
      simp only [show ((1 : UInt8) != 0) = true from rfl, ↓reduceIte]
      rw [bind_okV hS, eCallInv]
      exact hSys
    cases hmk : mkts with
    | nil =>
      have hn0 : ¬ (UInt64.ofNat ([] : List AccountView).length > 0) := by decide
      simp only [hmk, hn0, ↓reduceIte, pure] at hT
      cases hT
      simpa only [hmk, hn0, ↓reduceIte] using afterTrail
    | cons m0 rest =>
      have hnPos := u64_ofNat_pos_cons (hmk ▸ hlen)
      simp only [hmk, hnPos, ↓reduceIte] at hT afterTrail ⊢
      rw [bind_okV hT]
      exact afterTrail
  · simp only [stackOrRegion, not_or, Nat.not_lt] at hx
    exact CpiCommitted.preserve_outside_cpiFoot spec.wire spec.frame hi hx.1 mems G.span hx.2
/-! ### 5. Full `PercolatorVault.handleWithdrawVault`: Delayed Queue + `0 ≤ k ≤ 8` Open LP Legs -/
/-- Live pro-rata payout word before queue capping: `0` when `cap = 0`, else `floor (burn * cap / totalShares)`. -/
def livePayoutOf (a : Accs) (ix : LeanSVM.ByteSlice) (s : SvmState) : UInt64 :=
  if capOf a s == 0 then 0
  else UInt64.ofNat (floorMulDiv (s.readU64 (ix.ptr + 1)).toNat (capOf a s).toNat
    (s.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)).toNat)
theorem livePayoutOf_eq_payoutOf (a : Accs) (ix : LeanSVM.ByteSlice) (s : SvmState) :
    livePayoutOf a ix s = payoutOf a ix s := by
  unfold livePayoutOf payoutOf
  split
  · simp [beq_iff_eq.mp ‹_›, floorMulDiv]
  · rfl
/-- Queue-capped payout word: `live` when `withdrawDelaySlots == 0`, else
    `min (live, floor (burn * exitCapPayout / pendingWithdrawShares))`. -/
def expectedPayoutOf (a : Accs) (ix : LeanSVM.ByteSlice) (live : UInt64) (s : SvmState) : UInt64 :=
  if s.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots) == 0 then live
  else
    let capLim := UInt64.ofNat (floorMulDiv (s.readU64 (ix.ptr + 1)).toNat
      (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout)).toNat
      (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)).toNat)
    if live ≤ capLim then live else capLim
/-- Expected payout of `PercolatorVault.handleWithdrawVault` combining live pro-rata NAV and request-time cap. -/
def payoutOfFull (a : Accs) (ix : LeanSVM.ByteSlice) (s : SvmState) : UInt64 :=
  expectedPayoutOf a ix (livePayoutOf a ix s) s
def quoteAt (a : Accs) (ix : LeanSVM.ByteSlice) (s : SvmState) : AbstractVaultWithdrawPricing.Quote :=
  ⟨s.readU64 (ix.ptr + 1), s.readU64 (a.vault.dataPtr + PvOff.totalShares), capOf a s,
    s.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares),
    s.readU64 (a.receipt.dataPtr + PvRecOff.exitCapPayout), s.readU64 (a.vault.dataPtr + PvOff.withdrawDelaySlots)⟩
theorem quote_eq (a : Accs) (ix : LeanSVM.ByteSlice) (s : SvmState) :
    payoutOfFull a ix s = (quoteAt a ix s).payout := by
  rw [payoutOfFull, livePayoutOf_eq_payoutOf]
  rfl
theorem payoutOfFull_flat_eq (a : Accs) (ix : LeanSVM.ByteSlice) (s : SvmState)
    (hdel : s.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots) = 0) :
    payoutOfFull a ix s = payoutOf a ix s := by
  exact (quote_eq a ix s).trans (AbstractVaultWithdrawPricing.Quote.immediate hdel)
theorem payoutOfFull_delayed_eq (a : Accs) (ix : LeanSVM.ByteSlice) (s : SvmState)
    (hdel : s.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots) > 0) :
    payoutOfFull a ix s =
      let live := payoutOf a ix s
      let capLim := UInt64.ofNat (floorMulDiv (s.readU64 (ix.ptr + 1)).toNat
        (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout)).toNat
        (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)).toNat)
      if live ≤ capLim then live else capLim := by
  exact (quote_eq a ix s).trans (AbstractVaultWithdrawPricing.Quote.delayed hdel)
theorem payoutOfFull_delayed_full_drain (a : Accs) (ix : LeanSVM.ByteSlice) (s : SvmState)
    (hdel : s.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots) > 0)
    (hpend : s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) > 0)
    (hfull : s.readU64 (ix.ptr + 1) = s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)) :
    payoutOfFull a ix s =
      let live := payoutOf a ix s
      let exitCap := s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout)
      if live ≤ exitCap then live else exitCap := by
  exact (quote_eq a ix s).trans (AbstractVaultWithdrawPricing.Quote.drain hdel hpend hfull)
/-- Queued-withdrawal maturity hypotheses when `withdrawDelaySlots > 0` (vacuously satisfied when `delay = 0`). -/
structure QueueHyp (a : Accs) (ix : LeanSVM.ByteSlice) (curSlot : UInt64) (s : SvmState) : Prop where
  pendPos : s.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots) > 0 →
    s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) > 0
  burnLe : s.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots) > 0 →
    s.readU64 (ix.ptr + 1) ≤ s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
  matured : s.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots) > 0 →
    s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) ≤ curSlot
theorem QueueHyp.of_eq {a : Accs} {ix : LeanSVM.ByteSlice} {cs : UInt64} {s t : SvmState}
    (e1 : t.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots) =
      s.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots))
    (e2 : t.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) =
      s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares))
    (e3 : t.readU64 (ix.ptr + 1) = s.readU64 (ix.ptr + 1))
    (e4 : t.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) =
      s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawUnlockSlot))
    (h : QueueHyp a ix cs s) : QueueHyp a ix cs t :=
  ⟨fun hd => e2.symm ▸ h.pendPos (e1 ▸ hd), fun hd => e3.symm ▸ e2.symm ▸ h.burnLe (e1 ▸ hd),
    fun hd => e4.symm ▸ h.matured (e1 ▸ hd)⟩
theorem avRecPend_of_lay {a : Accs} {ix : LeanSVM.ByteSlice} (lay : Lay a ix) {off : Ptr}
    (ho : off.toNat + 8 ≤ 152) :
    CpiBufAuto.Avoids (AccountView.dataPtr a.receipt + off) 8
      (fun x => inSpan (AccountView.dataPtr a.vault + PvOff.totalPendingShares) 8 x) :=
  av_data lay.mHr lay.mR (by
    simpa only [u64_add_0] using av_disj_sub_symm (inAccMem_rec240 lay.mHr lay.mR) lay.mV lay.dVR (o1 := 0)
      (w1 := 240) (o2 := PvOff.totalPendingShares) (w2 := 8) (by decide) (by decide)) ho
theorem QueueHyp.stk {a : Accs} {ix : LeanSVM.ByteSlice} {cs : UInt64} {s t : SvmState} (lay : Lay a ix)
    (f : MemStackOr s t (fun _ => False)) (h : QueueHyp a ix cs s) : QueueHyp a ix cs t :=
  QueueHyp.of_eq (rd64_sub f lay.mV av_false (by decide)) (rd64_sub (sz := 152) f lay.mR av_false (by decide))
    (rd64_sub (sz := 9) f lay.mI av_false (by decide)) (rd64_sub (sz := 152) f lay.mR av_false (by decide)) h
end Percolator.Verify.AbstractVaultWithdrawFull
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultWithdrawFull."
