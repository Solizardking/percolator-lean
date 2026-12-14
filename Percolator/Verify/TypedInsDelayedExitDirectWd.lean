import Percolator.Verify.TypedInsDelayedExitDirectHyps
import LeanSVM.Verify.Hygiene

/-!
# Committed-CPI `InsuranceModule.dispatch` Op 2 Execution & 5-Account Readback (Issue #148)

Combines `direct_wdHyps_and_cp`, `handleWithdrawK_exists`, and `direct_withdraw_accounts_readback`
into `direct_withdraw_exec_and_readback` taking flat initial-state hypotheses on `s` (with linked
Core callee) and returning `post` with `InsuranceModule.dispatch ACC_MEM_LO s = .ok () post` plus
exact 5-account readback on `pool`, `dex`, `mkt`, `vault`, and `destTok`.
-/
set_option autoImplicit false
namespace Percolator.Verify.TypedInsDelayedExitDirectWd

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
  LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)
open Percolator Percolator.Core Percolator.InsuranceModule
  Percolator.Verify.TypedInsCpiForward Percolator.Verify.TypedInsWithdrawExists
  Percolator.Verify.TypedInsWithdrawPayment Percolator.Verify.TypedCoreCpiDischarge
  Percolator.Verify.TypedInsDelayedExitDirectAccounts
  Percolator.Verify.TypedInsDelayedExitDirectMono
  Percolator.Verify.TypedInsDelayedExitDirectHyps

private theorem memKeep_of_accMemUnchanged {s t : SvmState} {p : Ptr} {n : Nat} (hn : n < 2 ^ 64)
    (h : AccMemUnchanged s t p (UInt64.ofNat n)) : MemKeep s t p n := fun x hx => by
  have hU64 : UInt64.size = 2 ^ 64 := rfl
  have hN : (UInt64.ofNat n).toNat = n := UInt64.toNat_ofNat_of_lt (by omega)
  exact (h x (by
    unfold inSpanNat at hx
    unfold inSpan
    omega)).symm

/-- Constructive `.committed`-mode Insurance Op 2 execution with exact 5-account readback (`pool`,
    `dex`, `mkt`, `vault` debited by `payout`, `destTok` credited by `payout`). -/
theorem direct_withdraw_exec_and_readback {s : SvmState} {n : UInt64}
    {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView}
    {progId : Ptr} {ix : LeanSVM.ByteSlice} {ins payout : UInt64} {fallback : VerifyCpiHandler}
    (H : DirectWdFlatHyps s n pool receipt owner dex mkt destTok mint vault tokProg percProg
      progId ix ins payout fallback) :
    ∃ sPost : SvmState,
      InsuranceModule.dispatch ACC_MEM_LO s = .ok () sPost ∧
      handleWithdraw ACC_MEM_LO s = .ok () sPost ∧
      (accOwner sPost pool = accOwner s pool ∧
        sPost.readU64 (pool + ABI.accLamportsOffset) = s.readU64 (pool + ABI.accLamportsOffset) ∧
        sPost.readU64 (pool + ABI.accDataLenOffset) = 168 ∧
        sPost.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) =
          s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) - s.readU64 (ix.ptr + 1) ∧
        (∀ off < 168, ¬ (16 ≤ off ∧ off < 24) →
          sPost.mem (AccountView.dataPtr pool + UInt64.ofNat off) =
            s.mem (AccountView.dataPtr pool + UInt64.ofNat off))) ∧
      (accOwner sPost dex = accOwner s dex ∧
        sPost.readU64 (dex + ABI.accLamportsOffset) = s.readU64 (dex + ABI.accLamportsOffset) ∧
        sPost.readU64 (dex + ABI.accDataLenOffset) = 136 ∧
        sPost.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance) =
          s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance) - payout ∧
        sPost.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) =
          s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - payout ∧
        (∀ off < 136, ¬ (DexOff.totalInsurance.toNat ≤ off ∧ off < DexOff.totalInsurance.toNat + 8) →
          ¬ (DexOff.vaultBalance.toNat ≤ off ∧ off < DexOff.vaultBalance.toNat + 8) →
          sPost.mem (AccountView.dataPtr dex + UInt64.ofNat off) =
            s.mem (AccountView.dataPtr dex + UInt64.ofNat off))) ∧
      (accOwner sPost mkt = accOwner s mkt ∧
        sPost.readU64 (mkt + ABI.accLamportsOffset) = s.readU64 (mkt + ABI.accLamportsOffset) ∧
        sPost.readU64 (mkt + ABI.accDataLenOffset) = 464 ∧
        sPost.readU64 (AccountView.dataPtr mkt + MktOff.insurance) =
          s.readU64 (AccountView.dataPtr mkt + MktOff.insurance) - payout ∧
        (∀ off < 464, ¬ (MktOff.insurance.toNat ≤ off ∧ off < MktOff.insurance.toNat + 8) →
          sPost.mem (AccountView.dataPtr mkt + UInt64.ofNat off) =
            s.mem (AccountView.dataPtr mkt + UInt64.ofNat off))) ∧
      (accOwner sPost vault = accOwner s vault ∧
        sPost.readU64 (vault + ABI.accLamportsOffset) = s.readU64 (vault + ABI.accLamportsOffset) ∧
        sPost.readU64 (vault + ABI.accDataLenOffset) = 165 ∧
        splBalance sPost vault = splBalance s vault - payout ∧
        (∀ off < 165, ¬ (64 ≤ off ∧ off < 72) →
          sPost.mem (AccountView.dataPtr vault + UInt64.ofNat off) =
            s.mem (AccountView.dataPtr vault + UInt64.ofNat off))) ∧
      (accOwner sPost destTok = accOwner s destTok ∧
        sPost.readU64 (destTok + ABI.accLamportsOffset) = s.readU64 (destTok + ABI.accLamportsOffset) ∧
        sPost.readU64 (destTok + ABI.accDataLenOffset) = 165 ∧
        splBalance sPost destTok = splBalance s destTok + payout ∧
        (∀ off < 165, ¬ (64 ≤ off ∧ off < 72) →
          sPost.mem (AccountView.dataPtr destTok + UInt64.ofNat off) =
            s.mem (AccountView.dataPtr destTok + UInt64.ofNat off))) := by
  obtain ⟨hWd, hPoolSub, hCPOf⟩ := direct_wdHyps_and_cp H
  obtain ⟨tE, sPost, hRun, K, _, hTot, _, _, hPos⟩ := handleWithdrawK_exists (poolWithdrawOp 0) rfl hWd
  obtain ⟨p', u, t, hp', hMemPost, spec, bytes, lk, _⟩ := hPos (H.payEq.symm ▸ H.payPos)
  have hpEq : p' = payout := UInt64.toNat_inj.mp (hp'.trans H.payEq)
  subst p'
  obtain ⟨hSPHi, hHP, uPerc, uPool, uAcc6, CP, _⟩ := hCPOf K
  have hLinkU : u.linkedCalleeProgs.contains
      (pubkeyToBytes (accKey (payPre tE dex mkt pool destTok mint vault tokProg) percProg)) = true := by
    have hEqL : u.linkedCalleeProgs = s.linkedCalleeProgs := lk.trans K.1.linked
    have hPk : accKey (payPre tE dex mkt pool destTok mint vault tokProg) percProg =
        accKey s percProg := rdPk_u uPerc H.percMem.2 (off := ABI.accKeyOffset) (by decide)
    rw [hEqL, hPk]
    exact H.linked
  have hL7P : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg],
      (payPre tE dex mkt pool destTok mint vault tokProg).readU64 (a + ABI.accDataLenOffset) =
        s.readU64 (a + ABI.accDataLenOffset) := fun a ha => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    case inr.inr.inl => exact rd64_u uPool H.poolHdr.2 (off := ABI.accDataLenOffset) (by decide)
    all_goals
      exact rd64_u (fun x hx => uAcc6 a (by simp) x ⟨hx.1, Nat.lt_of_lt_of_le hx.2 (by omega)⟩)
        (H.coreCpi.mems a (by simp)).2 (off := ABI.accDataLenOffset) (by decide)
  have hMP : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have hVltNW : (AccountView.dataPtr vault).toNat + 165 < 2 ^ 64 := by
    have hL := (H.coreCpi.lens vault (by simp)).1
    rw [H.coreCpi.vaultSz] at hL
    have : (165 : UInt64).toNat = 165 := rfl
    omega
  have hVltUnch : MemKeep s (payPre tE dex mkt pool destTok mint vault tokProg)
      (AccountView.dataPtr vault) 165 := fun x hx => by
    unfold inSpanNat at hx
    have hMV := H.coreCpi.mems vault (by simp)
    have hDV := dataPtr_toNat_of_lt (a := vault) hMV.2
    have hVL := H.coreCpi.vaultSz
    exact uAcc6 vault (by simp) x ⟨by omega, by
      rw [hVL]
      have : (165 : UInt64).toNat = 165 := rfl
      omega⟩
  obtain ⟨hPKeepA, ⟨hDO, hDLam, hDDL, hDTot, hDVlt, hDB⟩, ⟨hMO, hMLam, hMDL, hMIns, hMB⟩,
      ⟨hVO, hVLam, hVDL, hVBal, hVB⟩, ⟨hTO, hTLam, hTDL, hTBal, hTB⟩⟩ :=
    direct_withdraw_accounts_readback spec bytes hSPHi H.percMem hLinkU hHP CP.mems CP.nodup CP.lens
      CP.slotsDisj CP.tokId CP.dexLen CP.mktLen CP.destSz CP.mintSz CP.vaultSz
      (fun a ha => by
        rw [hL7P a (by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha ⊢
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
          all_goals simp)]
        exact H.poolOut a ha)
      ((rd32_u hVltUnch hVltNW (off := 72) (by decide)).trans H.vaultDel0) CP.vaultNN
  have hPKeep : MemKeep (payPre tE dex mkt pool destTok mint vault tokProg) t pool 256 :=
    memKeep_of_accMemUnchanged (by decide) hPKeepA
  have hWdRun : handleWithdraw ACC_MEM_LO s = .ok () sPost := by
    have hn : n ≥ 1 := by
      have h := H.parsed.ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact UInt64.le_trans (by decide : (1 : UInt64) ≤ 10) h.1
    have hPl : s.readU64 (pool + ABI.accDataLenOffset) > InsPoolOff.poolKind := by
      rw [H.poolLen]
      decide
    have hPeek : peekPoolKind ACC_MEM_LO s = .ok 0 s := by
      unfold peekPoolKind
      rw [bind_run H.parsed.parse]
      simp only [AccountView.dataLen, rawLoadU64, bind, SolanaM.bind, hn, hPl, decide_true,
        Bool.true_and, ↓reduceIte, loadU8, rawLoadU8, H.kind0]
    unfold handleWithdraw
    exact bind_step hPeek hRun
  have hDisp : InsuranceModule.dispatch ACC_MEM_LO s = .ok () sPost := by
    have hIx1 : ix.len ≥ 1 := by
      have h := H.parsed.ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact UInt64.le_trans (by decide : (1 : UInt64) ≤ 9) h.2
    unfold InsuranceModule.dispatch
    rw [bind_run H.parsed.parse]
    simp only [SolanaM.require, hIx1, decide_true, ↓reduceIte, bind, SolanaM.bind, SolanaM.pure,
      loadU8, rawLoadU8, SvmState.readU8, UInt64.add_zero, H.ixOp]
    exact hWdRun
  have hSpM : ∀ p, sPost.mem p = t.mem p := fun p => congrFun hMemPost p
  have hSp64 : ∀ p, sPost.readU64 p = t.readU64 p := fun p =>
    congrArg (fun m => memReadU64 m p) hMemPost
  have hSpOwn : ∀ v, accOwner sPost v = accOwner t v := fun v => by
    unfold accOwner readPubkey
    simp only [hSp64]
  have hDPool := dataPtr_toNat_of_lt (a := pool) H.poolHdr.2
  have hPoolNW : pool.toNat + 256 < 2 ^ 64 := by
    have := H.poolMem.2
    omega
  have hRoomE : StackRoom tE (56 + 736 + 1) := K.2.2.room_after (H.room.mono (by omega))
  obtain ⟨_, memP⟩ := payPre_frame tE dex mkt pool destTok mint vault tokProg (hRoomE.mono (by omega))
  have hPoolP : MemKeep tE (payPre tE dex mkt pool destTok mint vault tokProg) pool 256 :=
    memKeep_of_clear memP (⟨⟨H.poolHdr.1, hPoolNW⟩, fun _ _ h => h⟩ : Clear (fun _ => False) pool 256)
  have hPool256 : MemKeep tE sPost pool 256 := fun x hx =>
    (hSpM x).trans ((hPKeep x hx).trans (hPoolP x hx))
  have hDsz : DexOff.size.toNat = 136 := rfl
  have hMsz : MktOff.size.toNat = 464 := rfl
  have hDexNW : dex.toNat + 88 + 136 < 2 ^ 64 := by
    have hD := dataPtr_toNat_of_lt (a := dex) (H.coreCpi.mems dex (by simp)).2
    have hL := (H.coreCpi.lens dex (by simp)).1
    rw [H.coreCpi.dexLen] at hL
    omega
  have hMktNW : mkt.toNat + 88 + 464 < 2 ^ 64 := by
    have hD := dataPtr_toNat_of_lt (a := mkt) (H.coreCpi.mems mkt (by simp)).2
    have hL := (H.coreCpi.lens mkt (by simp)).1
    rw [H.coreCpi.mktLen] at hL
    omega
  have hU64 : UInt64.size = 2 ^ 64 := rfl
  have hP104 : pool + (88 + InsPoolOff.totalShares) = AccountView.dataPtr pool + InsPoolOff.totalShares := by
    change pool + (88 + InsPoolOff.totalShares) = pool + 88 + InsPoolOff.totalShares
    rw [UInt64.add_assoc]
  have hD104 : dex + (88 + DexOff.totalInsurance) = AccountView.dataPtr dex + DexOff.totalInsurance := by
    change dex + (88 + DexOff.totalInsurance) = dex + 88 + DexOff.totalInsurance
    rw [UInt64.add_assoc]
  have hD88 : dex + (88 + DexOff.vaultBalance) = AccountView.dataPtr dex + DexOff.vaultBalance := by
    change dex + (88 + DexOff.vaultBalance) = dex + 88 + DexOff.vaultBalance
    rw [UInt64.add_assoc]
  have hMInsP : mkt + (88 + MktOff.insurance) = AccountView.dataPtr mkt + MktOff.insurance := by
    change mkt + (88 + MktOff.insurance) = mkt + 88 + MktOff.insurance
    rw [UInt64.add_assoc]
  have uDex := uAcc6 dex (by simp)
  rw [H.coreCpi.dexLen, hDsz] at uDex
  have uMkt := uAcc6 mkt (by simp)
  rw [H.coreCpi.mktLen, hMsz] at uMkt
  have uVlt := uAcc6 vault (by simp)
  rw [H.coreCpi.vaultSz, show (165 : UInt64).toNat = 165 from rfl] at uVlt
  have uDst := uAcc6 destTok (by simp)
  rw [H.coreCpi.destSz, show (165 : UInt64).toNat = 165 from rfl] at uDst
  have hVNW : vault.toNat + 88 + 165 < 2 ^ 64 := by
    have hD := dataPtr_toNat_of_lt (a := vault) (H.coreCpi.mems vault (by simp)).2
    omega
  have hDNW : destTok.toNat + 88 + 165 < 2 ^ 64 := by
    have hD := dataPtr_toNat_of_lt (a := destTok) (H.coreCpi.mems destTok (by simp)).2
    have hL := (H.coreCpi.lens destTok (by simp)).1
    rw [H.coreCpi.destSz] at hL
    have : (165 : UInt64).toNat = 165 := rfl
    omega
  have hV64 : vault + 152 = AccountView.dataPtr vault + 64 := by
    change vault + 152 = vault + 88 + 64
    rw [UInt64.add_assoc]
    rfl
  have hD64 : destTok + 152 = AccountView.dataPtr destTok + 64 := by
    change destTok + 152 = destTok + 88 + 64
    rw [UInt64.add_assoc]
    rfl
  refine ⟨sPost, hDisp, hWdRun,
    ⟨(hSpOwn pool).trans ((rdPk_u hPKeep hPoolNW (off := ABI.accOwnerOffset) (by decide)).trans
        (rdPk_u uPool H.poolHdr.2 (off := ABI.accOwnerOffset) (by decide))),
      (hSp64 _).trans ((rd64_u hPKeep hPoolNW (off := ABI.accLamportsOffset) (by decide)).trans
        (rd64_u uPool H.poolHdr.2 (off := ABI.accLamportsOffset) (by decide))),
      (hSp64 _).trans ((rd64_u hPKeep hPoolNW (off := ABI.accDataLenOffset) (by decide)).trans
        ((rd64_u uPool H.poolHdr.2 (off := ABI.accDataLenOffset) (by decide)).trans H.poolLen)),
      (hSp64 _).trans (by
        rw [← hP104, rd64_u hPKeep hPoolNW (off := 88 + InsPoolOff.totalShares) (by decide),
          rd64_u hPoolP hPoolNW (off := 88 + InsPoolOff.totalShares) (by decide), hP104]
        exact hTot),
      fun off hoff hno => by
        have hO : (AccountView.dataPtr pool + UInt64.ofNat off).toNat = pool.toNat + 88 + off :=
          (u64_add_ofNat_toNat_noWrap (by omega)).trans (by omega)
        have hOffN : (UInt64.ofNat off).toNat = off := UInt64.toNat_ofNat_of_lt (by omega)
        have hSub := memKeep_of_clear K.2.1 (hPoolSub (UInt64.ofNat off) 1 (by omega) (by omega))
        exact (hPool256 _ ⟨by omega, by omega⟩).trans (hSub _ ⟨Nat.le_refl _, by omega⟩)⟩,
    ⟨(hSpOwn dex).trans (hDO.trans (rdPk_u uDex hDexNW (off := ABI.accOwnerOffset) (by decide))),
      (hSp64 _).trans (hDLam.trans (rd64_u uDex hDexNW (off := ABI.accLamportsOffset) (by decide))),
      (hSp64 _).trans hDDL,
      (hSp64 _).trans (hDTot.trans (congrArg (· - payout) (by
        rw [← hD104, rd64_u uDex hDexNW (off := 88 + DexOff.totalInsurance) (by decide)]))),
      (hSp64 _).trans (hDVlt.trans (congrArg (· - payout) (by
        rw [← hD88, rd64_u uDex hDexNW (off := 88 + DexOff.vaultBalance) (by decide)]))),
      fun off hoff hnt hnv => (hSpM _).trans ((hDB off hoff hnt hnv).trans (by
        have hD := dataPtr_toNat_of_lt (a := dex) (H.coreCpi.mems dex (by simp)).2
        have hO : (AccountView.dataPtr dex + UInt64.ofNat off).toNat = dex.toNat + 88 + off :=
          (u64_add_ofNat_toNat_noWrap (by omega)).trans (by omega)
        exact uDex _ ⟨by omega, by omega⟩))⟩,
    ⟨(hSpOwn mkt).trans (hMO.trans (rdPk_u uMkt hMktNW (off := ABI.accOwnerOffset) (by decide))),
      (hSp64 _).trans (hMLam.trans (rd64_u uMkt hMktNW (off := ABI.accLamportsOffset) (by decide))),
      (hSp64 _).trans hMDL,
      (hSp64 _).trans (hMIns.trans (congrArg (· - payout) (by
        rw [← hMInsP, rd64_u uMkt hMktNW (off := 88 + MktOff.insurance) (by decide)]))),
      fun off hoff hnm => (hSpM _).trans ((hMB off hoff hnm).trans (by
        have hD := dataPtr_toNat_of_lt (a := mkt) (H.coreCpi.mems mkt (by simp)).2
        have hO : (AccountView.dataPtr mkt + UInt64.ofNat off).toNat = mkt.toNat + 88 + off :=
          (u64_add_ofNat_toNat_noWrap (by omega)).trans (by omega)
        exact uMkt _ ⟨by omega, by omega⟩))⟩,
    ⟨(hSpOwn vault).trans (hVO.trans (rdPk_u uVlt hVNW (off := ABI.accOwnerOffset) (by decide))),
      (hSp64 _).trans (hVLam.trans (rd64_u uVlt hVNW (off := ABI.accLamportsOffset) (by decide))),
      (hSp64 _).trans hVDL,
      (hSp64 _).trans (hVBal.trans (congrArg (· - payout)
        (show (payPre ..).readU64 (AccountView.dataPtr vault + 64) =
            s.readU64 (AccountView.dataPtr vault + 64) from
          hV64 ▸ rd64_u uVlt hVNW (off := 152) (by decide)))),
      fun off hoff hno => (hSpM _).trans ((hVB off hoff hno).trans (hVltUnch _ (by
        have hO : (AccountView.dataPtr vault + UInt64.ofNat off).toNat =
            (AccountView.dataPtr vault).toNat + off := u64_add_ofNat_toNat_noWrap (by omega)
        exact ⟨by omega, by omega⟩)))⟩,
    ⟨(hSpOwn destTok).trans (hTO.trans (rdPk_u uDst hDNW (off := ABI.accOwnerOffset) (by decide))),
      (hSp64 _).trans (hTLam.trans (rd64_u uDst hDNW (off := ABI.accLamportsOffset) (by decide))),
      (hSp64 _).trans hTDL,
      (hSp64 _).trans (hTBal.trans (congrArg (· + payout)
        (show (payPre ..).readU64 (AccountView.dataPtr destTok + 64) =
            s.readU64 (AccountView.dataPtr destTok + 64) from
          hD64 ▸ rd64_u uDst hDNW (off := 152) (by decide)))),
      fun off hoff hno => (hSpM _).trans ((hTB off hoff hno).trans (by
        have hD := dataPtr_toNat_of_lt (a := destTok) (H.coreCpi.mems destTok (by simp)).2
        have hO : (AccountView.dataPtr destTok + UInt64.ofNat off).toNat = destTok.toNat + 88 + off :=
          (u64_add_ofNat_toNat_noWrap (by omega)).trans (by omega)
        exact uDst _ ⟨by omega, by omega⟩))⟩⟩

#print axioms direct_withdraw_exec_and_readback

end Percolator.Verify.TypedInsDelayedExitDirectWd

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsDelayedExitDirectWd."
