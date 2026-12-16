import Percolator.Verify.TypedBufDelayedExitWitnessLpB
import LeanSVM.Verify.Hygiene

/-!
# Concrete Multi-User Buffer Step B: LP B Op 2 Withdraw + 2,800-Slot Tick (Issue #167)

Executes LP B's compiled committed-CPI Op 2 `Withdraw(100)` on `fBufPool` (`kind = 1`) -> Core
Op 25 -> SPL `TransferChecked(200)` via `CompiledInsBufQueueStep.bufLiquidityLinked`, followed by
a 2,800-slot clock tick `2900 -> 5700`, and derives `BufWdInputs` on `snap3.chain` for Bob's final
`Withdraw(400)`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedBufDelayedExitWitnessStepB

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.InsuranceModule
  Percolator.Verify.TypedChainComposition Percolator.Verify.TypedInsuranceSpecs
  Percolator.Verify.TypedInsWithdrawExists Percolator.Verify.TypedCoreCpiDischarge
  Percolator.Verify.TypedCorePoolNavComplete Percolator.Verify.TypedCorePoolHistoryProjection
  Percolator.Verify.TypedWithdrawQueueNiAgave Percolator.Verify.TypedQueueNiMath
  Percolator.Verify.AbstractInsQueueNiOpp Percolator.Verify.AbstractInsQueueNiTrace
  Percolator.Verify.AbstractAuthenticModulePoolWorld
  Percolator.Verify.AbstractAuthenticModuleDepositExec Percolator.Verify.AbstractAuthenticModuleExec
  Percolator.Verify.TypedInsDelayedExitBridge
  Percolator.Verify.TypedInsDelayedExitFixture Percolator.Verify.TypedInsDelayedExitStepsA
  Percolator.Verify.TypedBufDelayedExitFixture Percolator.Verify.TypedBufDelayedExitWdSlots
  Percolator.Verify.TypedBufDelayedExitWdEnd Percolator.Verify.TypedBufDelayedExitWitnessLpB

private theorem bob_rec_dest_f :
    let d := fTokData fOwnerA 100
    (bRecAReqData.size = 136 ∧ byteArrayReadU32 bRecAReqData InsRecOff.magic.toNat = MAGIC_INS_RECPT ∧
      byteArrayReadPubkey bRecAReqData InsRecOff.pool.toNat = fBufPool ∧
      byteArrayReadPubkey bRecAReqData InsRecOff.owner.toNat = fOwnerA ∧
      byteArrayReadU64 bRecAReqData InsRecOff.shares.toNat = 400 ∧
      byteArrayReadU64 bRecAReqData InsRecOff.pendingWithdrawShares.toNat = 400 ∧
      byteArrayReadU64 bRecAReqData InsRecOff.withdrawUnlockSlot.toNat = 5700 ∧
      byteArrayReadU64 bRecAReqData InsRecOff.exitCapPayout.toNat = 800) ∧
    (d.size = 165 ∧ byteArrayReadPubkey d 0 = fMintKey ∧ byteArrayReadU64 d 64 = 100 ∧
      byteArrayRead d 108 = 1 ∧ byteArrayReadU32 d 109 = 0) := by decide +kernel

private theorem dex0_fields :
    let dx := dexOf (wAcct fDexKey fCoreProg (bDexData 6000 4000))
    dx.decimals = 6 ∧ dx.quoteMint = fMintKey ∧ dx.vaultPda = fVaultKey ∧
    dx.vaultBump = 255 ∧ dx.totalBuffer = 4000 ∧ dx.vaultBalance = 6000 := by decide +kernel

private theorem dex_fields_of_eq {d0 d2 : ChainAcct}
    (hEq : dexOf d2 = { dexOf d0 with
      totalBuffer := (dexOf d0).totalBuffer - 200
      vaultBalance := (dexOf d0).vaultBalance - 200 })
    (h0 : (dexOf d0).decimals = 6 ∧ (dexOf d0).quoteMint = fMintKey ∧
      (dexOf d0).vaultPda = fVaultKey ∧ (dexOf d0).vaultBump = 255 ∧
      (dexOf d0).totalBuffer = 4000 ∧ (dexOf d0).vaultBalance = 6000) :
    byteArrayRead d2.data DexOff.decimals.toNat = 6 ∧
    byteArrayReadPubkey d2.data DexOff.quoteMint.toNat = fMintKey ∧
    byteArrayReadPubkey d2.data DexOff.vaultPda.toNat = fVaultKey ∧
    byteArrayRead d2.data DexOff.vaultBump.toNat = 255 ∧
    byteArrayReadU64 d2.data DexOff.totalBuffer.toNat = 3800 ∧
    byteArrayReadU64 d2.data DexOff.vaultBalance.toNat = 5800 :=
  ⟨(congrArg Dex.decimals hEq).trans h0.1,
   (congrArg Dex.quoteMint hEq).trans h0.2.1,
   (congrArg Dex.vaultPda hEq).trans h0.2.2.1,
   (congrArg Dex.vaultBump hEq).trans h0.2.2.2.1,
   (congrArg Dex.totalBuffer hEq).trans ((congrArg (· - 200) h0.2.2.2.2.1).trans (by decide)),
   (congrArg Dex.vaultBalance hEq).trans ((congrArg (· - 200) h0.2.2.2.2.2).trans (by decide))⟩

theorem lpB_step_and_tick :
    ∃ snap2 snap3 : Snapshot fTrack,
      CompiledInsBufQueueTrace fTrack bProtInsRec fRecA bSnap1
        [(bSnap1, snap2), (snap2, snap3)] snap3 ∧
      snap3.chain.slot = 5700 ∧
      snap3.nav.buffer.cumCharged = bSnap1.nav.buffer.cumCharged ∧
      fieldNat (bSnap1.chain.acctOrEmpty fBufPool) InsPoolOff.totalShares = 2000 ∧
      fieldNat (snap3.chain.acctOrEmpty fBufPool) InsPoolOff.totalShares = 1900 ∧
      fieldNat (bSnap1.chain.acctOrEmpty fMktKey) MktOff.buffer = 4000 ∧
      fieldNat (snap3.chain.acctOrEmpty fMktKey) MktOff.buffer = 3800 ∧
      fieldNat (bSnap1.chain.acctOrEmpty fVaultKey) 64 = 10000 ∧
      fieldNat (snap3.chain.acctOrEmpty fVaultKey) 64 = 9800 ∧
      Nonempty (BufWdInputs snap3.chain bMetasW bSgW bIxW fRecA fOwnerA fDestA
        3800 1900 3800 5800 100 9800 400 400 400 5700 800 800) := by
  have hB := bufWd_endToEnd lpB_bufWdInputs
  obtain ⟨postB, hDispB, _, hTotB, _, hPayB⟩ := ins_withdraw_dispatch_end_to_end hB.1 hB.2.2.1 hB.2.1
  have hPayBPos : 0 < wdPayNat (serializeLinkedInsTx bChain1 bMetasB bSgB bIxB fModProg fCoreProg)
      ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs bChain1 bMetasB bSgB) + 8, 9⟩
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs bChain1 bMetasB bSgB) 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs bChain1 bMetasB bSgB) 1)) 4000 :=
    hB.2.2.2.2.1.symm ▸ by decide
  obtain ⟨payB, hPayBNat, _, hVltBPost, hMktBPost⟩ := hPayB hPayBPos
  have hPayBEq : payB = 200 := UInt64.toNat_inj.mp (hPayBNat.trans hB.2.2.2.2.1)
  subst hPayBEq
  have hAuthB : AuthenticCpi concreteTypedWorld fAuthCpi := rfl
  have hRetainB : ∀ p, bSnap1.chain.accts fTrack.bufPool = some p →
      (byteArrayReadU64 bIxB 1).toNat < (byteArrayReadU64 p.data InsPoolOff.totalShares.toNat).toNat := by
    intro p hp
    have hEq := Option.some.inj (hp.symm.trans lpB_bufWdInputs.a0)
    subst hEq
    decide +kernel
  have hStateBEq : serializeLinkedInsTx bChain1 bMetasB bSgB bIxB fModProg fCoreProg =
      TypedAuthenticCoreReplayPrims.serializeLinkedCoreTx concreteTypedWorld.progId
        bSnap1.chain bMetasB bSgB bIxB fTrack.moduleId fAuthCpi := by
    unfold serializeLinkedInsTx TypedAuthenticCoreReplayPrims.serializeLinkedCoreTx
    rfl
  obtain ⟨hInv2, _, snap2, hCh2, hDex2, _, _, hExtra2⟩ :=
    authentic_linked_withdraw_step true bSnap1 bEnv bChain1_inv (by decide +kernel) bNav0_good
      bBoundsB0 hAuthB (by decide) (by decide +kernel) rfl hRetainB (hStateBEq ▸ hDispB)
  obtain ⟨_, hChg2, hDexPost2, hPoolFr2, hVltNn2⟩ := hExtra2.2 rfl
  let execB : LinkedBufWithdrawExec fTrack bSnap1 snap2 :=
    { metas := bMetasB, sg := bSgB, ix := bIxB, hCpi := fAuthCpi, post := postB
      env := bEnv, hInv := bChain1_inv, hDex := by decide +kernel, bounds := bBoundsB0
      authentic := hAuthB, hLen := by decide, hOp := by decide +kernel, hPool0 := rfl
      hRetain := hRetainB, hDisp := hStateBEq ▸ hDispB, commit := hCh2, hChg := hChg2 }
  let c3 : Chain := { snap2.chain with slot := 5700 }
  let snap3 : Snapshot fTrack :=
    ⟨c3, snap2.nav, ⟨snap2.bound.market, snap2.bound.live, snap2.bound.marketId,
      snap2.bound.insuranceAuthority, snap2.bound.bufferAuthority, snap2.bound.cap,
      snap2.bound.insurancePool, snap2.bound.bufferPool, snap2.bound.cash⟩⟩
  have hSl2 : snap2.chain.slot = 2900 := hCh2.symm ▸ rfl
  have hTr : CompiledInsBufQueueTrace fTrack bProtInsRec fRecA bSnap1
      [(bSnap1, snap2), (snap2, snap3)] snap3 :=
    CompiledInsBufQueueTrace.snoc
      (CompiledInsBufQueueTrace.snoc (.refl bSnap1) (.bufLiquidityLinked execB bBothProtRO_B))
      (.slotTick (by rw [hSl2]
                     change (2900 : UInt64) ≤ 5700
                     decide) rfl ⟨rfl, rfl, rfl⟩)
  obtain ⟨p2, hp2, hP2Own, _, hP2Mag, hP2Kind, hP2Mkt, hP2MId, _⟩ := snap2.bound.bufferPool
  have hp2' : snap2.chain.accts fBufPool = some p2 := hp2
  have hm2' : snap2.chain.accts fMktKey = some snap2.nav.market := snap2.bound.market
  have hA0 : bChain1.accts (bMetasB[0]'(by decide)).key = some lpB_bufWdInputs.p0 := lpB_bufWdInputs.a0
  have hA4 : bChain1.accts (bMetasB[4]'(by decide)).key = some lpB_bufWdInputs.p4 := lpB_bufWdInputs.a4
  have hA7 : bChain1.accts (bMetasB[7]'(by decide)).key = some lpB_bufWdInputs.p7 := lpB_bufWdInputs.a7
  obtain ⟨hP2SzEq, hP2Fr⟩ := hPoolFr2 _ p2 lpB_bufWdInputs.a0 hp2
  have hP2Sz168 : p2.data.size = 168 := hP2SzEq.trans lpB_bufWdInputs.p0Sz
  have hP2Tot : byteArrayReadU64 p2.data InsPoolOff.totalShares.toNat = 1900 := by
    have hIn0 := bwd_inAcc lpB_bufWdInputs (s := serializeLinkedInsTx bChain1 bMetasB bSgB bIxB
      fModProg fCoreProg) rfl 0 (by decide)
    have h16 : InsPoolOff.totalShares.toNat = 16 := rfl
    have h168 : (UInt64.ofNat 168).toNat = 168 := rfl
    have hRd := commitTx_slot_readU64 bChain1 bMetasB bSgB postB (j := 0) (by decide) rfl
      (bwd_nd lpB_bufWdInputs 0 (by decide)) (by decide +kernel) (hCh2 ▸ hp2')
      InsPoolOff.totalShares.toNat (by omega) (by
        have hL := hIn0.2.1
        rw [bwd_slotLen lpB_bufWdInputs (s := serializeLinkedInsTx bChain1 bMetasB bSgB bIxB
          fModProg fCoreProg) rfl 0 (by decide), bAcctOrEmpty hA0, lpB_bufWdInputs.p0Sz] at hL
        omega)
    have hT0 := bwd_rd64 lpB_bufWdInputs (s := serializeLinkedInsTx bChain1 bMetasB bSgB bIxB
      fModProg fCoreProg) rfl 0 (by decide) lpB_bufWdInputs.a0 InsPoolOff.totalShares (by decide +kernel)
    rw [hRd, show UInt64.ofNat InsPoolOff.totalShares.toNat = InsPoolOff.totalShares from rfl,
      hTotB, hT0, lpB_bufWdInputs.p0Tot, hB.2.2.2.1]
    decide
  have hM2Buf : byteArrayReadU64 snap2.nav.market.data MktOff.buffer.toNat = 3800 := by
    have hIn4 := bwd_inAcc lpB_bufWdInputs (s := serializeLinkedInsTx bChain1 bMetasB bSgB bIxB
      fModProg fCoreProg) rfl 4 (by decide)
    have hMB : MktOff.buffer.toNat + 8 ≤ 464 := by decide
    have h464 : (UInt64.ofNat 464).toNat = 464 := rfl
    have hS := snap2.bound.live.2.1
    change snap2.nav.market.data.size = 464 at hS
    have hRd := commitTx_slot_readU64 bChain1 bMetasB bSgB postB (j := 4) (by decide) rfl
      (bwd_nd lpB_bufWdInputs 4 (by decide)) (by decide +kernel) (hCh2 ▸ hm2')
      MktOff.buffer.toNat (by omega) (by
        have hL := hIn4.2.1
        rw [bwd_slotLen lpB_bufWdInputs (s := serializeLinkedInsTx bChain1 bMetasB bSgB bIxB
          fModProg fCoreProg) rfl 4 (by decide), bAcctOrEmpty hA4, lpB_bufWdInputs.p4Sz] at hL
        omega)
    have hB0 := bwd_rd64 lpB_bufWdInputs (s := serializeLinkedInsTx bChain1 bMetasB bSgB bIxB
      fModProg fCoreProg) rfl 4 (by decide) lpB_bufWdInputs.a4 MktOff.buffer (by decide +kernel)
    rw [hRd, show UInt64.ofNat MktOff.buffer.toNat = poolCashOff 1 from rfl,
      hMktBPost, show poolCashOff 1 = MktOff.buffer from rfl, hB0, lpB_bufWdInputs.p4Buf]
    decide
  obtain ⟨d2, v2, hd2, hD2Inv, _, _, hv2, hV2Inv, hV2Mint, hV2Own, hV2Del, _, _, _⟩ := hInv2
  have hd2' : snap2.chain.accts fDexKey = some d2 := hCh2.symm ▸ hd2
  have hv2' : snap2.chain.accts fVaultKey = some v2 := hCh2.symm ▸ hv2
  have hD2Eq := hDexPost2 _ d2 lpB_bufWdInputs.a3 hd2'
  have hSub200 : (mktOf bSnap1.nav.market).buffer - (mktOf snap2.nav.market).buffer = 200 := by
    change byteArrayReadU64 (bMktData 4000) MktOff.buffer.toNat -
      byteArrayReadU64 snap2.nav.market.data MktOff.buffer.toNat = 200
    rw [hM2Buf]
    decide +kernel
  rw [hSub200] at hD2Eq
  have hD2F := dex_fields_of_eq hD2Eq dex0_fields
  have hV2Nn : byteArrayReadU32 v2.data 109 = 0 :=
    (hVltNn2 _ v2 lpB_bufWdInputs.a7 hv2' hV2Inv.2.1).trans lpB_bufWdInputs.p7NN
  have hV2Bal : byteArrayReadU64 v2.data 64 = 9800 := by
    have hIn7 := bwd_inAcc lpB_bufWdInputs (s := serializeLinkedInsTx bChain1 bMetasB bSgB bIxB
      fModProg fCoreProg) rfl 7 (by decide)
    have h165 : (UInt64.ofNat 165).toNat = 165 := rfl
    have hVS := hV2Inv.2.1
    have hRd := commitTx_slot_readU64 bChain1 bMetasB bSgB postB (j := 7) (by decide) rfl
      (bwd_nd lpB_bufWdInputs 7 (by decide)) (by decide +kernel) hv2 64 (by omega)
      (by have hL := hIn7.2.1
          rw [bwd_slotLen lpB_bufWdInputs (s := serializeLinkedInsTx bChain1 bMetasB bSgB bIxB
            fModProg fCoreProg) rfl 7 (by decide), bAcctOrEmpty hA7, lpB_bufWdInputs.p7Sz] at hL
          omega)
    change byteArrayReadU64 v2.data 64 = _
    rw [hRd]
    exact hVltBPost.trans (by rw [hB.2.2.2.2.2]
                              decide)
  have hRO (k : Pubkey) (h : metaIsWritable bMetasB k = false) :
      snap3.chain.accts k = bChain1.accts k :=
    (congrArg (fun c => c.accts k) hCh2).trans (commitTx_readOnly_eq bChain1 bMetasB bSgB postB h)
  have hRecA3 : snap3.chain.accts fRecA = some (wAcct fRecA fModProg bRecAReqData) :=
    (hRO fRecA (by decide +kernel)).trans (acctEqB_eq (by decide +kernel))
  have hOwnA3 : snap3.chain.accts fOwnerA = some (wAcct fOwnerA systemProgId .empty) :=
    (hRO fOwnerA (by decide +kernel)).trans (acctEqB_eq (by decide +kernel))
  have hDestA3 : snap3.chain.accts fDestA = some (wAcct fDestA splTokenProgId (fTokData fOwnerA 100)) :=
    (hRO fDestA (by decide +kernel)).trans (acctEqB_eq (by decide +kernel))
  have hMint3 : snap3.chain.accts fMintKey = some (wAcct fMintKey splTokenProgId fMintData) :=
    (hRO fMintKey (by decide +kernel)).trans lpB_bufWdInputs.a6
  have hTok3 : snap3.chain.accts splTokenProgId = some (wAcct splTokenProgId systemProgId .empty) :=
    (hRO splTokenProgId (by decide +kernel)).trans lpB_bufWdInputs.a8
  have hCore3 : snap3.chain.accts fCoreProg = some (wAcct fCoreProg systemProgId .empty) :=
    (hRO fCoreProg (by decide +kernel)).trans lpB_bufWdInputs.a9
  have hBnd3 : AgaveTxBounds snap3.chain bMetasW bSgW bIxW := bSnap3_bounds_of_sizes (by
    intro m hm
    simp only [bMetasW, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (snap2.chain.acctOrEmpty fBufPool).data.size = (bChain1.acctOrEmpty fBufPool).data.size
      rw [bAcctOrEmpty hp2', hP2Sz168, bAcctOrEmpty lpB_bufWdInputs.a0, lpB_bufWdInputs.p0Sz]
    · simp only [Chain.acctOrEmpty, hRO fRecA (by decide +kernel)]
    · simp only [Chain.acctOrEmpty, hRO fOwnerA (by decide +kernel)]
    · change (snap2.chain.acctOrEmpty fDexKey).data.size = (bChain1.acctOrEmpty fDexKey).data.size
      rw [bAcctOrEmpty hd2', hD2Inv.2.1, bAcctOrEmpty lpB_bufWdInputs.a3, lpB_bufWdInputs.p3Sz]
      rfl
    · change (snap2.chain.acctOrEmpty fMktKey).data.size = (bChain1.acctOrEmpty fMktKey).data.size
      rw [bAcctOrEmpty hm2', snap2.bound.live.2.1, bAcctOrEmpty lpB_bufWdInputs.a4, lpB_bufWdInputs.p4Sz]
      rfl
    · simp only [Chain.acctOrEmpty, hRO fDestA (by decide +kernel)]
    · simp only [Chain.acctOrEmpty, hRO fMintKey (by decide +kernel)]
    · change (snap2.chain.acctOrEmpty fVaultKey).data.size = (bChain1.acctOrEmpty fVaultKey).data.size
      rw [bAcctOrEmpty hv2', hV2Inv.2.1, bAcctOrEmpty lpB_bufWdInputs.a7, lpB_bufWdInputs.p7Sz]
    · simp only [Chain.acctOrEmpty, hRO splTokenProgId (by decide +kernel)]
    · simp only [Chain.acctOrEmpty, hRO fCoreProg (by decide +kernel)])
  refine ⟨snap2, snap3, hTr, rfl, hChg2,
    by change fieldNat (bChain1.acctOrEmpty fBufPool) InsPoolOff.totalShares = 2000
       rw [bAcctOrEmpty lpB_bufWdInputs.a0]
       decide +kernel,
    by unfold fieldNat
       change (byteArrayReadU64 (snap2.chain.acctOrEmpty fBufPool).data InsPoolOff.totalShares.toNat).toNat = 1900
       rw [bAcctOrEmpty hp2', hP2Tot]
       rfl,
    by change fieldNat (bChain1.acctOrEmpty fMktKey) MktOff.buffer = 4000
       rw [bAcctOrEmpty lpB_bufWdInputs.a4]
       decide +kernel,
    by unfold fieldNat
       change (byteArrayReadU64 (snap2.chain.acctOrEmpty fMktKey).data MktOff.buffer.toNat).toNat = 3800
       rw [bAcctOrEmpty hm2', hM2Buf]
       rfl,
    by change fieldNat (bChain1.acctOrEmpty fVaultKey) 64 = 10000
       rw [bAcctOrEmpty lpB_bufWdInputs.a7]
       decide +kernel,
    by unfold fieldNat
       change (byteArrayReadU64 (snap2.chain.acctOrEmpty fVaultKey).data (UInt64.toNat 64)).toNat = 9800
       rw [bAcctOrEmpty hv2', show UInt64.toNat 64 = 64 from rfl, hV2Bal]
       rfl,
    ⟨{ bounds := hBnd3, metasEq := rfl, sgEq := rfl, ixEq := rfl, keysNodup := by decide +kernel
       p0 := p2, p1 := wAcct fRecA fModProg bRecAReqData, p2 := wAcct fOwnerA systemProgId .empty
       p3 := d2, p4 := snap2.nav.market, p5 := wAcct fDestA splTokenProgId (fTokData fOwnerA 100)
       p6 := wAcct fMintKey splTokenProgId fMintData, p7 := v2
       p8 := wAcct splTokenProgId systemProgId .empty, p9 := wAcct fCoreProg systemProgId .empty
       a0 := hp2', a1 := hRecA3, a2 := hOwnA3, a3 := hd2', a4 := hm2', a5 := hDestA3
       a6 := hMint3, a7 := hv2', a8 := hTok3, a9 := hCore3
       p0Own := hP2Own, p0Sz := hP2Sz168, p0Mag := hP2Mag, p0Kind := hP2Kind
       p0Bump := (hP2Fr InsPoolOff.bump.toNat (by decide) (Or.inl (by decide))).trans lpB_bufWdInputs.p0Bump
       p0Cd := (rdU64_eq_of_frame (by decide) (Or.inl (by decide)) hP2Fr).trans lpB_bufWdInputs.p0Cd
       p0Tot := hP2Tot
       p0Core := (rdPk_eq_of_frame (by decide) (by decide) hP2Fr).trans lpB_bufWdInputs.p0Core
       p0Dex := (rdPk_eq_of_frame (by decide) (by decide) hP2Fr).trans lpB_bufWdInputs.p0Dex
       p0Mkt := hP2Mkt
       p0Mint := (rdPk_eq_of_frame (by decide) (by decide) hP2Fr).trans lpB_bufWdInputs.p0Mint
       p0Delay := (rdU64_eq_of_frame (by decide) (Or.inr (by decide)) hP2Fr).trans lpB_bufWdInputs.p0Delay
       p0MId := hP2MId.trans snap2.bound.marketId
       p1Own := rfl, p1Sz := bob_rec_dest_f.1.1, p1Mag := bob_rec_dest_f.1.2.1
       p1Pool := bob_rec_dest_f.1.2.2.1, p1Owner := bob_rec_dest_f.1.2.2.2.1
       p1Sh := bob_rec_dest_f.1.2.2.2.2.1, p1Pend := bob_rec_dest_f.1.2.2.2.2.2.1
       p1Unl := bob_rec_dest_f.1.2.2.2.2.2.2.1, p1Cap := bob_rec_dest_f.1.2.2.2.2.2.2.2, p2Sz := rfl
       p3Own := hD2Inv.1, p3Sz := hD2Inv.2.1, p3Mag := hD2Inv.2.2
       p3Dec := hD2F.1, p3Mint := hD2F.2.1, p3Vlt := hD2F.2.2.1, p3VBump := hD2F.2.2.2.1
       p3Buf := hD2F.2.2.2.2.1, p3VBal := hD2F.2.2.2.2.2
       p4Own := snap2.bound.live.1, p4Sz := snap2.bound.live.2.1, p4Mag := snap2.bound.live.2.2
       p4MId := snap2.bound.marketId, p4Dex := hDex2, p4Buf := hM2Buf
       p4Auth := snap2.bound.bufferAuthority
       p5Own := rfl, p5Sz := bob_rec_dest_f.2.1, p5Mint := bob_rec_dest_f.2.2.1
       p5Bal := bob_rec_dest_f.2.2.2.1, p5Init := bob_rec_dest_f.2.2.2.2.1
       p5NN := bob_rec_dest_f.2.2.2.2.2, p6Eq := rfl
       p7Own := hV2Inv.1, p7Sz := hV2Inv.2.1, p7Mint := hV2Mint.trans hD2F.2.1
       p7Auth := hV2Own, p7Bal := hV2Bal, p7Del := hV2Del, p7Init := hV2Inv.2.2, p7NN := hV2Nn
       p8Sz := rfl, p9Sz := rfl
       burnOk := Or.inr rfl, burnPos := by decide, burnLeCur := by decide, curLeTot := by decide
       totPos := by decide, pendPos := by decide, burnLePend := by decide, matured := UInt64.le_refl 5700
       payEq := by decide, payPos := by decide, payLeCash := by decide, payLeDexBuf := by decide
       payLeDexVlt := by decide, payLeVlt := by decide, destNoWrap := by decide }⟩⟩

#print axioms lpB_step_and_tick

end Percolator.Verify.TypedBufDelayedExitWitnessStepB

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedBufDelayedExitWitnessStepB."
