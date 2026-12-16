import Percolator.Verify.AbstractVaultPackOpenWdPre
import Percolator.Verify.AbstractVaultPackImFixture
import LeanSVM.Verify.Hygiene
/-! Collapsed 14-account nonzero-IM immediate withdrawal witness under `vaultLinkedPre` (#150, #171). -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractVaultPackImWithdraw
open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.CpiInvokeAuto Percolator Percolator.PercolatorVault TypedChainComposition
open AbstractVaultWithdrawExists AbstractVaultWithdrawCpi AbstractVaultWithdrawFinal AbstractVaultWithdrawFull
open AbstractVaultOpenTrailBase AbstractVaultOpenDispatch AbstractVaultOpenTrailAccess AbstractVaultOpenTrailGeom
open TypedVaultSpotAlignedSufficiency AbstractShareLedgerTrace AbstractVaultLpNavMath AbstractVaultLpReceiptNi
open AbstractVaultLpDelta AbstractVaultLpWithdrawPre AbstractVaultLpStep AbstractVaultLpFlatWdBridge
open AbstractVaultLpWitnessFixture AbstractCpiWitnessKit AbstractVaultPackCompiled
open AbstractVaultPackOpenWdBridge AbstractVaultPackOpenWdPre AbstractVaultPackLpWithdraw AbstractVaultPackImFixture

private abbrev A := sampleWdrAccs
private abbrev S0 := wdrImS0
private abbrev wdrImAt0 : SvmState := withSlot0Handler S0 A.percProg defaultCpiHandler
private abbrev r64_0 (p : Ptr) := S0.readU64 p
private abbrev WV := WViews A [sampleOpenMkt]

private theorem wdrIm_general_core :
    accOwner S0 A.dex = accKey S0 A.percProg ∧ r64_0 (A.dex + ABI.accDataLenOffset) = DexOff.size ∧
    S0.readU32 (A.dex.dataPtr + DexOff.magic) = MAGIC_DEX ∧ accOwner S0 A.vaultPfl = accKey S0 A.percProg ∧
    r64_0 (A.vaultPfl + ABI.accDataLenOffset) = PflOff.size ∧
    S0.readU32 (A.vaultPfl.dataPtr + PflOff.magic) = MAGIC_PORTFOLIO ∧
    accKey S0 A.dex = readPubkey S0 (A.vaultPfl.dataPtr + PflOff.dex) ∧
    accKey S0 A.vaultAuthPda = readPubkey S0 (A.vaultPfl.dataPtr + PflOff.owner) ∧
    (200000 : UInt64).toNat ≤ (r64_0 (A.vaultPfl.dataPtr + PflOff.capital)).toNat ∧
    (200000 : UInt64).toNat ≤ (r64_0 (A.dex.dataPtr + DexOff.totalCapital)).toNat ∧
    (200000 : UInt64).toNat ≤ (r64_0 (A.dex.dataPtr + DexOff.vaultBalance)).toNat ∧
    (r64_0 (A.vaultPfl.dataPtr + PflOff.capital)).toNat - (200000 : UInt64).toNat +
      (r64_0 (A.vaultPfl.dataPtr + PflOff.totalLockedMm)).toNat < 2 ^ 64 ∧
    5 * (r64_0 (A.vaultPfl.dataPtr + PflOff.totalIm)).toNat ≤
      (r64_0 (A.vaultPfl.dataPtr + PflOff.capital)).toNat - (200000 : UInt64).toNat +
        (r64_0 (A.vaultPfl.dataPtr + PflOff.totalLockedMm)).toNat ∧
    r64_0 (sampleOpenMkt + ABI.accDataLenOffset) = Market.size ∧
    (∀ k : Fin 8, (Leg.read S0 (Core.Kernels.legPtrAt A.vaultPfl.dataPtr (UInt64.ofNat k.val))).active = 0) := by
  decide +kernel

private theorem withSlot0_eq (s : SvmState) (p : AccountView) (fb : VerifyCpiHandler) :
    let u := withSlot0Handler s p fb
    u.mem = s.mem ∧ u.stackSp = s.stackSp ∧ (∀ q, accKey u q = accKey s q) ∧ u.cpiHandler =
      calleeLinkedProgramCpiHandler (accKey u p) (coreDispatchAtSlot u.slot) fb := by
  cases s
  exact ⟨rfl, rfl, fun _ => rfl, rfl⟩

private theorem wdrIm_ser_pw : ∀ a b : Fin 8, a.val ≠ b.val →
    (WV[a.val].toNat + 88 + (r64_0 (WV[a.val] + ABI.accDataLenOffset)).toNat ≤ WV[b.val].toNat ∨
     WV[b.val].toNat + 88 + (r64_0 (WV[b.val] + ABI.accDataLenOffset)).toNat ≤ WV[a.val].toNat) := by
  decide +kernel

private theorem wdrIm_general_ser : SerializedTrail S0 WV := by
  have h1 : (∀ a ∈ WV, inAccMem a 88) ∧ List.Nodup (WV.map (accKey S0)) ∧
      (∀ a ∈ WV, a.dataPtr.toNat + (r64_0 (a + ABI.accDataLenOffset)).toNat < 2 ^ 64) ∧
      (∀ a ∈ WV, r64_0 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN) := by
    dsimp only [WV, WViews, vtViewsTrail]
    simp only [List.cons_append, List.nil_append, List.forall_mem_cons, List.mem_nil_iff, false_implies,
      implies_true, and_true]
    decide +kernel
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, fun i j hi hj hne => wdrIm_ser_pw ⟨i, hi⟩ ⟨j, hj⟩ hne⟩

private theorem wdrIm_general : GeneralOp7TrailHyps wdrImAt0 A [sampleOpenMkt] 200000 := by
  obtain ⟨hM, hSp, hKeyQ, hCpi⟩ := withSlot0_eq S0 A.percProg defaultCpiHandler
  have hR8 (p : Ptr) : wdrImAt0.readU8 p = S0.readU8 p := by simp only [SvmState.readU8, hM]
  have hR32 (p : Ptr) : wdrImAt0.readU32 p = S0.readU32 p := by simp only [SvmState.readU32, hM]
  have hR64 (p : Ptr) : wdrImAt0.readU64 p = r64_0 p := by simp only [SvmState.readU64, hR32]
  have hPk (p : Ptr) : readPubkey wdrImAt0 p = readPubkey S0 p := by simp only [readPubkey, hR64]
  have hKey : accKey wdrImAt0 = accKey S0 := funext fun v => by simp only [accKey, hPk]
  have hOwn (v : AccountView) : accOwner wdrImAt0 v = accOwner S0 v := by simp only [accOwner, hPk]
  have ⟨s1, s2, s3, s4, s5⟩ := wdrIm_general_ser
  have hSer : SerializedTrail wdrImAt0 WV :=
    ⟨s1, by simpa only [hKey] using s2, fun a ha => by simpa only [hR64] using s3 a ha,
      fun a ha => by simpa only [hR64] using s4 a ha, fun i j hi hj hne => by simpa only [hR64] using s5 i j hi hj hne⟩
  have hR0 : StackRoom S0 2000 := ⟨by decide, by decide⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15⟩ := wdrIm_general_core
  refine ⟨by decide, by decide, ⟨defaultCpiHandler, hCpi⟩, ⟨hSp ▸ hR0.1, hSp ▸ hR0.2⟩, hSer, by decide,
    sampleOpen_headerClear, fun v hv => by
      have hS : ∀ x ∈ WV,
          spansDisjoint x.dataPtr (r64_0 (x + ABI.accDataLenOffset)) A.receipt 240 ∧
          spansDisjoint x.dataPtr (r64_0 (x + ABI.accDataLenOffset)) A.owner 88 ∧
          spansDisjoint x.dataPtr (r64_0 (x + ABI.accDataLenOffset)) (A.vault.dataPtr + PvOff.totalShares) 8 ∧
          spansDisjoint x.dataPtr (r64_0 (x + ABI.accDataLenOffset))
            (A.vault.dataPtr + PvOff.totalPendingShares) 8 := by
        dsimp only [WV, WViews, vtViewsTrail]
        simp only [List.cons_append, List.nil_append, List.forall_mem_cons, List.mem_nil_iff, false_implies,
          implies_true, and_true]
        decide +kernel
      obtain ⟨r, o, t, q⟩ := hS v hv
      simpa only [hR64] using avoids_wall r o t q,
    by rw [hKeyQ]
       exact wdrIm_spl,
    by decide, by simpa only [hOwn, hKey] using c1, by simpa only [hR64] using c2, by simpa only [hR32] using c3,
    by simpa only [hOwn, hKey] using c4, by simpa only [hR64] using c5, by simpa only [hR32] using c6,
    by simpa only [hKey, hPk] using c7, by simpa only [hKey, hPk] using c8, by simpa only [hR64] using c9,
    by simpa only [hR64] using c10, by simpa only [hR64] using c11, by simpa only [hR64] using c12,
    by simpa only [hR64] using c13, fun m hm => by simpa only [hR64] using (List.mem_singleton.mp hm) ▸ c14,
    fun j hj => Or.inl (by simpa only [Leg.read, hR8, UInt64.ofNat_toNat] using c15 ⟨j.toNat, hj⟩)⟩

private abbrev pPend : Ptr := AccountView.dataPtr A.vault + PvOff.totalPendingShares
private abbrev PendW : Ptr → Prop := fun x => inSpan pPend 8 x
private theorem pr8 {w : SvmState} (h : MemStackOr S0 w PendW) (p : Ptr) (m : inAccMem p 1 := by decide)
    (d : spansDisjoint pPend 8 p 1 := by decide) : w.readU8 p = S0.readU8 p :=
  readU8_outside_writes h ⟨m.1, m.2⟩ fun _ hx hw => not_inSpan_of_spansDisjoint d hx hw
private theorem pr32 {w : SvmState} (h : MemStackOr S0 w PendW) (p : Ptr) (m : inAccMem p 4 := by decide)
    (d : spansDisjoint pPend 8 p 4 := by decide) : w.readU32 p = S0.readU32 p :=
  readU32_outside_writes h ⟨m.1, m.2⟩ fun _ hx hw => not_inSpan_of_spansDisjoint d hx hw
private theorem pr64 {w : SvmState} (h : MemStackOr S0 w PendW) (p : Ptr) (m : inAccMem p 8 := by decide)
    (d : spansDisjoint pPend 8 p 8 := by decide) : w.readU64 p = r64_0 p :=
  readU64_outside_writes h ⟨m.1, m.2⟩ fun _ hx hw => not_inSpan_of_spansDisjoint d hx hw
private theorem prKey {w : SvmState} (h : MemStackOr S0 w PendW) (p : Ptr) (m : inAccMem p 32 := by decide)
    (d : spansDisjoint pPend 8 p 32 := by decide) : readPubkey w p = readPubkey S0 p :=
  readPubkey_outside_writes h ⟨m.1, m.2⟩ fun _ hx hw => not_inSpan_of_spansDisjoint d hx hw
private theorem wdrIm_next {w : SvmState} (h : MemStackOr S0 w PendW) (v nxt sz : UInt64)
    (nd : S0.readU8 v = ABI.nonDupMarker := by decide +kernel)
    (len : r64_0 (v + ABI.accDataLenOffset) = sz := by decide +kernel)
    (eqN : v + ((sz + ABI.accStrideRoundAdd) &&& ABI.align8Mask) = nxt := by decide) (m8 : inAccMem v 1 := by decide)
    (d8 : spansDisjoint pPend 8 v 1 := by decide) (m64 : inAccMem (v + ABI.accDataLenOffset) 8 := by decide)
    (d64 : spansDisjoint pPend 8 (v + ABI.accDataLenOffset) 8 := by decide) :
    AccountView.nextCursor v w = .ok nxt w := by
  have n := (pr8 h v m8 d8).trans nd
  have l := (pr64 h (v + ABI.accDataLenOffset) m64 d64).trans len
  simp only [AccountView.nextCursor, rawLoadU8, rawLoadU64, Bind.bind, SolanaM.bind, n, l, beq_self_eq_true,
    ↓reduceIte, Pure.pure, SolanaM.pure, eqN]

private theorem wdrIm_spot_hdr {w : SvmState} (h : MemStackOr S0 w PendW) :
    OpenHeader (AccountView.dataPtr A.vault) A.vaultPfl sampleOpenAmm w := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pr64 h (A.vaultPfl.dataPtr + PflOff.totalIm)]
    decide +kernel
  · rw [pr8 h sampleOpenAmm]
    decide +kernel
  · rw [prKey h sampleOpenAmm.keyPtr, prKey h (A.vaultPfl.dataPtr + PflOff.matcherCtx)]
    decide +kernel
  · rw [prKey h sampleOpenAmm.ownerPtr, prKey h (A.vault.dataPtr + PvOff.allowedMatcherProg)]
    decide +kernel
  · rw [pr64 h (sampleOpenAmm + ABI.accDataLenOffset)]
    decide +kernel
  · rw [pr32 h sampleOpenAmm.dataPtr]
    decide +kernel

private theorem wdrIm_spot_term {t : SvmState} (fr : MemStackOr S0 t PendW) :
    Terminal (AccountView.dataPtr A.vault) A.percProg sampleOpenMkt t := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, Or.inl ?_⟩
  · rw [pr8 fr sampleOpenMkt]
    decide +kernel
  · rw [prKey fr sampleOpenMkt.ownerPtr, prKey fr A.percProg.keyPtr]
    decide +kernel
  · rw [pr64 fr (sampleOpenMkt + ABI.accDataLenOffset)]
    decide +kernel
  · rw [pr32 fr (sampleOpenMkt.dataPtr + MktOff.magic)]
    decide +kernel
  · rw [prKey fr (sampleOpenMkt.dataPtr + 16), prKey fr (A.vault.dataPtr + PvOff.dex)]
    decide +kernel
  · rw [pr8 fr (sampleOpenMkt.dataPtr + 4)]
    decide +kernel

private theorem wdrIm_spot :
    SpotAlignedReads A [sampleOpenMkt] [sampleOpenFeed] 14 sampleOpenAmm sampleOpenFeed S0 :=
  ⟨by decide, by decide, rfl, by decide, fun _ h => wdrIm_spot_hdr h,
    fun _ h => by
      rw [prKey h A.vaultPfl.keyPtr, prKey h (A.vault.dataPtr + PvOff.vaultPortfolio)]
      decide +kernel,
    fun _ h => (pr64 h (A.vaultPfl + ABI.accDataLenOffset)).trans (by decide +kernel),
    fun _ h => ⟨rfl, by decide, sampleOpenAmm, wdrIm_next h sampleOpenMkt sampleOpenAmm 464, rfl⟩,
    fun _ h => wdrIm_next h sampleOpenAmm sampleOpenFeed OracleAmmMatcher.AmmOff.size,
    fun _ h => ⟨rfl, by decide, sampleOpenFeed + ((64 + ABI.accStrideRoundAdd) &&& ABI.align8Mask),
      wdrIm_next h sampleOpenFeed _ 64, trivial⟩,
    fun _ h _ _ _ loc => ⟨Or.inr ⟨rfl, wdrIm_spot_term (h.trans_same (loc.frame.weaken (fun _ bad => bad.elim)))⟩,
      trivial⟩⟩

private theorem wdrIm_fh : FreshHypN A.vault A.vaultPfl A.percProg A.percProg [sampleOpenMkt] S0.slot 0 S0 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide,
    ⟨wdrIm_next0 A.percProg sampleOpenMkt, rfl⟩,
    by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
       decide +kernel,
    fun j hj hAct => absurd (by
      have hAll : ∀ k : Fin 8, S0.readU8 (A.vaultPfl.dataPtr + PflOff.headerSize +
          UInt64.ofNat k.val * PflOff.legStride + LegOff.active) = 0 := by decide +kernel
      simpa only [UInt64.ofNat_toNat] using hAll ⟨j.toNat, hj⟩) hAct,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem wdrIm_run_ok :
    ∃ a mk uB2 tPv, pvWithdrawPreCpi ACC_MEM_LO S0 = .ok (a, (200000 : UInt64), mk, (1 : UInt64)) uB2 ∧
      mk = accPtr ACC_MEM_LO (txAccSpecs (sampleDbIm 100000) wdrImMetas wdrImSigners) 11 ∧
      1265 ≤ uB2.stackSp.toNat ∧ hwCpi a 200000 mk 1 uB2 = .ok () tPv := by
  obtain ⟨hk, hp, hOp, hOp0, hIm0, hNav0, hBurn0, hTot0, hDel0, hMk11⟩ :
      accKey S0 A.percProg = sampleVaultLpConfig.w.progId ∧ payoutOfFull A sampleOpenIxS S0 = 200000 ∧
      S0.readU8 sampleOpenIxS.ptr = 3 ∧ S0.readU8 (sampleOpenIxS.ptr + 0) = 3 ∧
      r64_0 (A.vaultPfl.dataPtr + PflOff.totalIm) ≠ 0 ∧
      (r64_0 (A.vaultPfl.dataPtr + PflOff.capital)).toNat + (r64_0 (A.vaultPfl.dataPtr + PflOff.totalLockedMm)).toNat =
        1000000 ∧
      r64_0 (sampleOpenIxS.ptr + 1) = 200000 ∧ r64_0 (A.vault.dataPtr + PvOff.totalShares) = 1000000 ∧
      r64_0 (A.vault.dataPtr + PvOff.withdrawDelaySlots) = 0 ∧
      sampleOpenMkt = accPtr ACC_MEM_LO (txAccSpecs (sampleDbIm 100000) wdrImMetas wdrImSigners) 11 := by
    decide +kernel
  have hHdl : S0.cpiHandler = calleeLinkedProgramCpiHandler (accKey S0 A.percProg) Core.dispatch defaultCpiHandler :=
    hk ▸ rfl
  obtain ⟨tPv, hDisp, _, _⟩ := vault_withdraw_open_lp_dispatch_core0 ACC_MEM_LO A [sampleOpenMkt]
    sampleOpenIxS sampleOpenPid S0 ⟨by decide, by decide⟩ wdrIm_spot.withdrawSafety wdrIm_hdr
    ⟨by decide, by decide⟩ (by decide) sampleOpen_lay ⟨by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel⟩ wdrIm_fh ⟨by decide +kernel, fun _ => by decide +kernel, by decide +kernel⟩
    ⟨fun h => absurd h (by decide +kernel), fun h => absurd h (by decide +kernel),
      fun h => absurd h (by decide +kernel)⟩ sampleWdr_bal (fun _ => wdrIm_pay) defaultCpiHandler
    (fun _ => hp ▸ wdrIm_general) hHdl (by decide : (0 : UInt64) ≤ MAX_TX_DATA_ALLOC) hOp
  obtain ⟨uB2, hPre, hSp, hCpi⟩ := open_wd_dispatch_to_pre_cpi hDisp wdrIm_hdr (by decide) hOp0 rfl
    ⟨by decide, by decide⟩ (fun _ h => (pr64 h (A.vaultPfl.dataPtr + PflOff.totalIm)).symm ▸ hIm0)
    (fun _ h => by unfold AbstractVaultDeposit.vaultNavNat
                   rw [pr64 h (A.vaultPfl.dataPtr + PflOff.capital),
                     pr64 h (A.vaultPfl.dataPtr + PflOff.totalLockedMm)]
                   exact hNav0)
    (fun _ h => wdrIm_next h A.percProg sampleOpenMkt 0)
    (fun _ h => ⟨(pr64 h (sampleOpenIxS.ptr + 1)).trans hBurn0,
      (pr64 h (A.vault.dataPtr + PvOff.totalShares)).trans hTot0,
      (pr64 h (A.vault.dataPtr + PvOff.withdrawDelaySlots)).trans hDel0⟩)
  exact ⟨A, sampleOpenMkt, uB2, tPv, hPre, hMk11, hSp, hCpi⟩

/-- Closed atomic linked-CPI `VaultLpStep.vaultWithdrawCpi` witness with nonzero IM (`100000 ≤ 160000`). -/
theorem witness_nonzero_im_withdraw_pass :
    ∃ c' postPfl,
      VaultLpStep sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner .capitalFlow (sampleDbIm 100000) c' ∧
      vaultTotalShares c' sampleVaultKey = 800000 ∧ c'.accts sampleLpPflKey = some postPfl ∧
      VaultRealizedEquity postPfl = 800000 ∧ (pflOf postPfl).totalIm.toNat = 100000 ∧
      0 < (pflOf postPfl).totalIm.toNat ∧ (pflOf postPfl).totalIm.toNat ≤ VaultRealizedEquity postPfl / 5 := by
  obtain ⟨a, mk, uB2, tPv, hPre, hMk, hRoom, hCpi⟩ := wdrIm_run_ok
  let pflIm := wAcct sampleLpPflKey concreteTypedWorld.progId 1000000 (samplePflDataWithIm 100000)
  have hPflLk : (sampleDbIm 100000).accts sampleLpPflKey = some pflIm := by
    change (sampleAcctsIm 100000).find? (fun a => a.key == sampleLpPflKey) = _
    unfold sampleAcctsIm
    apply List.find?_cons_of_pos
    decide +kernel
  have hVltLk : (sampleDbIm 100000).accts sampleVaultKey = some sampleVaultAcct := by
    change (sampleAcctsIm 100000).find? (fun a => a.key == sampleVaultKey) = _
    unfold sampleAcctsIm
    rw [List.find?_cons_of_neg (by decide +kernel)]
    apply List.find?_cons_of_pos
    decide +kernel
  have hTot0 : vaultTotalShares (sampleDbIm 100000) sampleVaultKey = 1000000 := by
    unfold vaultTotalShares Chain.acctOrEmpty
    rw [hVltLk]
    decide +kernel
  obtain ⟨postPfl, hStep, hTot, hPfl, hReal, hImEq⟩ := withdraw_cpi_auth_step wdrIm_bounds (by decide) rfl rfl
    (ro_of_all (by decide +kernel : wdrImMetas.all (fun m => !m.isWritable || m.key != sampleOtherRecKey) = true))
    (by decide +kernel) ⟨⟨sampleVaultAcct, hVltLk, rfl, by decide +kernel, by decide +kernel⟩,
      hTot0.symm ▸ by decide⟩
    hPflLk rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) hTot0 hRoom (by decide) (by decide)
    (fun _ => hMk) hPre hCpi
  have hIm100k : (pflOf postPfl).totalIm.toNat = 100000 := (congrArg UInt64.toNat hImEq).trans (by decide +kernel)
  exact ⟨_, postPfl, hStep, hTot, hPfl, hReal, hIm100k, by omega, by omega⟩

end Percolator.Verify.AbstractVaultPackImWithdraw
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultPackImWithdraw."