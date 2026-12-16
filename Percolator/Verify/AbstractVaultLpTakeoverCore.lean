import Percolator.Verify.AbstractVaultLpTakeoverCert
import Percolator.Verify.AbstractLiqFeeCpi

/-! Compiled Core Op 12 (`handleLiquidate`) takeover-keeper delta and foreign-account frame (Issue #131). -/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultLpTakeoverCore

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractKernelInvPfl Percolator.Verify.AbstractTradeWire1
open Percolator.Verify.AbstractTradeWire2 Percolator.Verify.TypedLiqPhases
open Percolator.Verify.AbstractLiqMode1Base Percolator.Verify.TypedLiqId Percolator.Verify.TypedLiqEnv4
open Percolator.Verify.AbstractVaultLpMode1Pres Percolator.Verify.AbstractOpenOwnerBase
open Percolator.Verify.AbstractOpenOwnerKernelRules
open Percolator.Verify.AbstractVaultLpTakeoverCert
open LeanSVM.Verify.AgaveAuto (acctOrEmpty_eq_of_lookup)
open LeanSVM.Verify.TxCommitFrame (readback_of_header)

private theorem mode1KeeperReadback {w : TypedWorld} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {ownerKey lpPflKey : Pubkey} {pre : ChainAcct} {cpi : VerifyCpiHandler}
    {sFee post : SvmState} {b : TxSlotBundle c metas signers ix w.progId 7}
    {b8 : TxSlotBundle c metas signers ix w.progId 8}
    (liveP : IsPflAcct w.progId pre) (dexP : (pflOf pre).dex = w.dexKey)
    (ownP : (pflOf pre).owner = ownerKey) (hIs7 : lpPflKey = b8.key 7)
    (eQ : c.accts (b8.key 7) = some pre) (ts : TakerSlots b8 sFee)
    (hdrQ : pflOf pre = PortfolioHeader.read sFee (b8.dataPtr 7))
    (hDM7 : DMId sFee post (b.dataPtr 0) (b.dataPtr 1) (b8.dataPtr 7))
    (hOM7 : PflOwnerMatcherKept (b8.dataPtr 7) sFee post)
    (hIm7 : (PortfolioHeader.read post (b8.dataPtr 7)).totalIm.toNat ≤
      (PortfolioHeader.read post (b8.dataPtr 7)).capital.toNat +
      (PortfolioHeader.read post (b8.dataPtr 7)).totalLockedMm.toNat)
    (agree6 : ∀ x, (b.slotPtr 6).toNat ≤ x.toNat → sFee.mem x = (b.sPreCpi cpi).mem x)
    (hTailF : MemStackOr sFee post (DirtyData b ([0, 1, 2] ++ [7]))) :
    ∃ after, (commitTx c metas signers post).accts lpPflKey = some after ∧
      OpenPortfolioAt w.progId w.dexKey ownerKey (commitTx c metas signers post) lpPflKey ∧
      (pflOf after).matcherCtx = (pflOf pre).matcherCtx ∧
      (pflOf after).totalIm.toNat ≤ (pflOf after).capital.toNat + (pflOf after).totalLockedMm.toNat := by
  have h8 := b8.hLen
  have hdrFee7 : AccMemUnchanged b.sPre sFee (b8.slotPtr 7) 88 := fun x hx =>
    (agree6 x (Nat.le_trans (slotPtr_mono b (by decide : 6 ≤ 7) (by omega)) hx.1)).symm
  have hdrTail7 : AccMemUnchanged sFee post (b8.slotPtr 7) 88 := fun x hx =>
    (mem_clean (ds1 := []) (hTailF.weaken fun _ => Or.inl ∘ Or.inl)
      (by omega) (b8.hNonDup 7 ts.canonical) nofun (Or.inr rfl) (Nat.le_add_right _ _) hx).symm
  have rb7 := (readback_of_header (b := b8) (i := 7) ⟨ts.canonical, ts.writable⟩
    (fun x hx => (hdrFee7 x hx).trans (hdrTail7 x hx))).1
  have hOrig7 : b8.acct 7 = pre := acctOrEmpty_eq_of_lookup eQ
  obtain ⟨read7, _⟩ := rb7.readArray portfolioLayout
    (Nat.le_of_eq ((congrArg (·.data.size) hOrig7).trans liveP.2.1).symm)
  let after := (commitTx c metas signers post).acctOrEmpty (b8.key 7)
  have hRd : pflOf after = PortfolioHeader.read post (b8.dataPtr 7) := read7
  have hLk : (commitTx c metas signers post).accts lpPflKey = some after := hIs7 ▸ rb7.lookup
  have hOwn : (pflOf after).owner = ownerKey :=
    (congrArg PortfolioHeader.owner hRd).trans (hOM7.1.trans ((congrArg PortfolioHeader.owner hdrQ.symm).trans ownP))
  have hCtx : (pflOf after).matcherCtx = (pflOf pre).matcherCtx :=
    (congrArg PortfolioHeader.matcherCtx hRd).trans (hOM7.2.trans (congrArg PortfolioHeader.matcherCtx hdrQ.symm))
  have hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey (commitTx c metas signers post) lpPflKey :=
    ⟨after, hLk, ⟨rb7.owner_eq.trans (hOrig7.symm ▸ liveP.1), rb7.data_size_eq.trans (hOrig7.symm ▸ liveP.2.1),
      (congrArg PortfolioHeader.magic hRd).trans
        (hDM7.2.2.2.1.trans ((congrArg PortfolioHeader.magic hdrQ.symm).trans liveP.2.2))⟩,
      (congrArg PortfolioHeader.dex hRd).trans
        (hDM7.2.2.2.2.trans ((congrArg PortfolioHeader.dex hdrQ.symm).trans dexP)), hOwn⟩
  exact ⟨after, hLk, hOpen, hCtx, hRd.symm ▸ hIm7⟩

/-- `commitTx` preserves `owner` and `data` of any non-token account outside slots `[0, 1, 2] ++ ex`,
given the fee-stage frame, the liquidation-tail frame and the fee-stage keep fact of slots 3 and 5. -/
private theorem commitDataClean {w : TypedWorld} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {b : TxSlotBundle c metas signers ix w.progId 7} {cpi : VerifyCpiHandler}
    {sFee post : SvmState} {ex : List Nat} {k : Pubkey} {a : ChainAcct}
    (hFoot : MemStackOr (b.sPreCpi cpi) sFee
      (fun x => (DirtyData b [0, 1, 2] x ∨ b.inDirtySlots [5, 3] x) ∨ x.toNat < ACC_MEM_LO.toNat))
    (hTailF : MemStackOr sFee post (DirtyData b ([0, 1, 2] ++ ex)))
    (fKeep : ∀ j : Fin 7, j = 3 ∨ j = 5 →
      (b.acct j).owner ≠ splTokenProgId → (b.acct j).owner ≠ splToken2022ProgId →
      ∀ x, (inSpan (AccountView.ownerPtr (b.slotPtr j.val)) 32 x ∨
          inSpanNat (b.slotPtr j.val + ABI.accDataLenOffset) (8 + (b.acct j).data.size) x) →
        sFee.mem x = b.sPre.mem x)
    (hk : c.accts k = some a) (hS : a.owner ≠ splTokenProgId) (h2 : a.owner ≠ splToken2022ProgId)
    (n012 : k ≠ b.key 0 ∧ k ≠ b.key 1 ∧ k ≠ b.key 2)
    (nEx : ∀ j (hj : j < metas.length), j ∈ ex → (metas[j]'hj).key ≠ k) :
    ∃ a', (commitTx c metas signers post).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data := by
  obtain ⟨a', ha', ho, hd, _⟩ := commitTx_data_unchanged_of_mem_agree
    c metas signers ix w.progId post k a b.hB hk (by
      intro j hj key nd
      have orig : c.acctOrEmpty (metas[j]'hj).key = a := acctOrEmpty_eq_of_lookup (key ▸ hk)
      have info := serializeTx_slot_info c metas signers ix w.progId b.hB hj nd
      have hBnd : (b.slotPtr j).toNat + 88 + a.data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
        orig ▸ info.2.1
      have h012 : j ∉ [0, 1, 2] := fun m => by
        rcases (by simpa using m : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
        · exact n012.1 key.symm
        · exact n012.2.1 key.symm
        · exact n012.2.2 key.symm
      have all (x : Ptr) (hx : inSlotHeaderOrData (b.slotPtr j) a.data.size x) :
          post.mem x = (serializeTx c metas signers ix w.progId).mem x := by
        have full : inSlotFull (b.slotPtr j) (c.acctOrEmpty (metas[j]'hj).key).data.size x :=
          orig ▸ inSlotHeaderOrData_sub_inSlotFull hBnd hx
        have stk : ¬ x.toNat < STACK_MEM_HI.toNat := Nat.not_lt_of_ge
          (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) (Nat.le_trans info.1 full.1))
        refine (hTailF x (not_or.mpr ⟨stk, fun hd => slot_avoid b (ds1 := []) hj nd nofun full
          (Or.inl fun m => (List.mem_append.mp m).elim h012 fun m => nEx j hj m key)
          (Or.inl (Or.inl hd))⟩)).trans ?_
        by_cases h35 : j = 3 ∨ j = 5
        · have hLt7 : j < 7 := by omega
          have hEqJ : b.acct ⟨j, hLt7⟩ = a := orig
          have hLt (d : UInt64) (hd : d.toNat ≤ 88) : (b.slotPtr j + d).toNat = (b.slotPtr j).toNat + d.toNat :=
            u64_add_toNat_noWrap (by omega)
          have h80 : (b.slotPtr j + 80).toNat = (b.slotPtr j).toNat + 80 := hLt 80 (by decide)
          have h88 := dataPtr_toNat_of_lt (a := b.slotPtr j) (by omega)
          have span : inSpan (AccountView.ownerPtr (b.slotPtr j)) 32 x ∨
              inSpanNat (b.slotPtr j + ABI.accDataLenOffset) (8 + a.data.size) x := by
            rcases hx with hO | hL | hD
            · exact Or.inl hO
            · exact Or.inr ⟨hL.1, Nat.lt_of_lt_of_le hL.2 (Nat.add_le_add_left (Nat.le_add_right 8 _) _)⟩
            · refine Or.inr ?_
              change inSpanNat (b.slotPtr j + 80) (8 + a.data.size) x
              unfold inSpanNat at hD ⊢
              omega
          exact fKeep ⟨j, hLt7⟩ (h35.imp Fin.ext Fin.ext) (hEqJ.symm ▸ hS) (hEqJ.symm ▸ h2) x
            (hEqJ.symm ▸ span)
        · exact hFoot x (not_or.mpr ⟨stk, slot_avoid b hj nd
            (fun m => h35 (by simpa using m : j = 5 ∨ j = 3).symm) full (Or.inl h012)⟩)
      exact ⟨fun x hx => all x (Or.inl hx), fun x hx => all x (Or.inr (Or.inl hx)),
        fun x hx => all x (Or.inr (Or.inr hx))⟩)
  exact ⟨a', ha', ho, hd⟩

/-- Compiled Core Op 12 (`handleLiquidate`) with `lpPflKey ≠ victim`: explicitly ALLOWS
`ownerKey = vaultAuthPda ∈ signers` and `lpPflKey` writable in slot 7, WITHOUT assuming `w.Inv`,
`ExtendedSignerOk`, `VaultSeedScope`, or `Token2022NoOwnerEscalation`! Proves either data/owner
stutter or `TakeoverKeeperDelta` on `lpPflKey`, AND `owner`/`data` preservation of every
foreign-program account (`owner ∉ {w.progId, splTokenProgId, splToken2022ProgId}`) (Issue #150). -/
theorem core_liquidate_takeover_keeper_delta
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey lpPflKey : Pubkey} {pre : ChainAcct}
    {cpi : VerifyCpiHandler} {post : SvmState}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c lpPflKey)
    (lookup : c.accts lpPflKey = some pre) (bounds : AgaveTxBounds c metas signers ix)
    (policy : CpiPolicyAgave w.progId cpi)
    (hProgNeSpl : w.progId ≠ splTokenProgId)
    (run : handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId cpi) = .ok () post)
    (hNotVictim : ∀ b : TxSlotBundle c metas signers ix w.progId 7, lpPflKey ≠ b.key 2) :
    let c' := commitTx c metas signers post
    (∃ after, c'.accts lpPflKey = some after ∧
      ((after.owner = pre.owner ∧ after.data = pre.data) ∨
        TakeoverKeeperDelta w ownerKey lpPflKey c c' pre after)) ∧
    (∀ fk fa, c.accts fk = some fa →
      fa.owner ≠ w.progId → fa.owner ≠ splTokenProgId → fa.owner ≠ splToken2022ProgId →
      ∃ fa', c'.accts fk = some fa' ∧ fa'.owner = fa.owner ∧ fa'.data = fa.data) := by
  have hSp0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId cpi
    (k := 2048) (by omega)
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB,
    slotIdx, curSlot, mid, sf, freshCtx, sIn, sSettle, sFresh, hP⟩ := liq_prefix_state hSp0
      (fun _ _ _ _ _ _ _ _ _ hu hc hm hp =>
        (liquidation_accounts bounds cpi hu hc hm hp).choose_spec.choose_spec.1) run
  obtain ⟨hU, hN, hDMP, hMD, hPD, hVM, _, _, hi, _, _, _, hIn, hLoc, hSettle, hFr, hStAll, _,
    liqFee, sFeeIn, sFee, hSt, hMP, hLe, _, hFeeBlk, hTail⟩ := hP
  obtain ⟨b, P, pf, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ :=
    liquidation_accounts bounds cpi hU hDMP hMD hPD
  have hSpIn : StackRoom sIn 56 := StackStep.room_after (need := 56) (k := 40) (hSp0.mono (by omega)) hIn.2
  have hA := (findLegLoop_spec (h := hLoc)).2.elim (·.2.2.1.1) fun h => absurd (h.1 ▸ hi) (by decide)
  obtain ⟨c2, _, hact⟩ := o13_settle_cert pf hi hSpIn hA hSettle
  have hMem : MemStackOr sSettle sFeeIn (fun _ => False) := MemStackOr.trans_same hFr.1 hSt.2.1
  obtain ⟨hHdr, hLeg⟩ := pfl_read_frame pf hMem (fun _ _ bad => bad)
  have cert := ((o13_stack_cert pf hIn.1).trans c2).trans (o13_stack_cert pf hMem)
  have roomFee : StackRoom sFeeIn 904 :=
    StackStep.room_after (k := 336 + 56) (hSp0.mono (by omega)) (hStAll.trans hSt.1)
  have hCap2 := congrArg PortfolioHeader.capital hHdr
  have hLk2 := congrArg Leg.lockedMm (hLeg slotIdx hi)
  have fee := AbstractLiqFeeCpi.liqFeeBlock_dmp_preserve b P pf hnd policy w.hProgNe2022 hVM hi hCap2 hLk2 hLe
    (cert.1.weaken fun _ => pflFoot_inDirty b hnd P) hMP roomFee hFeeBlk
  have hFoot := fee.feeFoot
  have hRoomFee := fee.roomFee
  have agree6 := AbstractLiqFeeCpi.agree6_of_feeFoot hnd (fun j hj => (by simpa using hj : j = 5 ∨ j = 3).symm) hFoot
  have fKeep := feeBlock_foreign_keep P pf hnd policy hi roomFee cert hCap2 hLk2 hMP hLe hVM hFeeBlk
  have ne012 {k : Pubkey} {a : ChainAcct} (hk : c.accts k = some a) (ho : a.owner ≠ w.progId) :
      k ≠ b.key 0 ∧ k ≠ b.key 1 ∧ k ≠ b.key 2 :=
    ⟨fun eq => ho (Option.some.inj ((eq ▸ hk).symm.trans P.hD) ▸ P.ownD),
     fun eq => ho (Option.some.inj ((eq ▸ hk).symm.trans P.hM) ▸ P.ownM),
     fun eq => ho (Option.some.inj ((eq ▸ hk).symm.trans P.hP) ▸ P.ownP)⟩
  obtain ⟨oldP, oldLk, liveP, dexP, ownP⟩ := id hOpen
  cases Option.some.inj (oldLk.symm.trans lookup)
  have lpNe : lpPflKey ≠ b.key 0 ∧ lpPflKey ≠ b.key 1 ∧ lpPflKey ≠ b.key 2 :=
    ⟨fun eq => (by decide : MAGIC_DEX ≠ MAGIC_PORTFOLIO)
      (P.magD.symm.trans (Option.some.inj ((eq ▸ lookup).symm.trans P.hD) ▸ liveP.2.2)),
     fun eq => (by decide : MAGIC_MARKET ≠ MAGIC_PORTFOLIO)
      (P.magM.symm.trans (Option.some.inj ((eq ▸ lookup).symm.trans P.hM) ▸ liveP.2.2)), hNotVictim b⟩
  have lpSpl : pre.owner ≠ splTokenProgId := liveP.1 ▸ hProgNeSpl
  have lp22 : pre.owner ≠ splToken2022ProgId := liveP.1 ▸ w.hProgNe2022
  by_cases hm1 : mode = 1
  · subst hm1
    obtain ⟨hn9, lq, lo, hlq, _, hG, oi, rest⟩ := liqTail_mode1_split _ _ _ _ _ _ _ _ _ _ _ _ _ hTail
    have h0NotDs : 0 ∉ ([5, 3] : List Nat) := by decide
    have feeHdr0 : AccMemUnchanged b.sPre sFee (b.slotPtr 0) 88 := fun _ hx =>
      (mem_clean hFoot (Nat.lt_of_lt_of_le (by decide) b.hLen) (b.hNonDup 0 (hnd 0))
        h0NotDs (Or.inr rfl) (Nat.le_add_right _ _) hx).symm
    obtain ⟨b8, rfl, ts⟩ := takeover_accounts bounds cpi b hnd agree6
      (b.slot_hdr_info_of_unchanged (hnd 0) feeHdr0).1 hN hn9 pf (size_le P.hD P.szD)
      (size_le P.hM P.szM) (size_le P.hP P.szP) hlq hG
    obtain ⟨oQ, eQ, typedQ, hdrQ, _⟩ := ts.account
    have zQ : oQ.data.size = PflOff.size.toNat := portfolioLayout_totalSize ▸ typedQ.2.1
    obtain ⟨hU2, _, _, _, _⟩ := mode1_rest pf hi ts.frame hRoomFee rest
    obtain ⟨hOM7, hIm7⟩ := mode1Rest_keeper_owner_matcher_im pf hi ts.frame hRoomFee rest
    have victimF {x : Ptr} (h : PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x) :
        DirtyData b [0, 1, 2, 7] x :=
      let ⟨j, hj, m, nj, span⟩ := dirty_lift (pflFoot_inDirty b hnd P h)
      ⟨j, hj, List.mem_append_left [7] m, nj, span⟩
    have hTailF : MemStackOr sFee post (DirtyData b ([0, 1, 2] ++ [7])) :=
      hU2.2.2.2.weaken fun x hx => hx.elim victimF fun h =>
        h.elim (victimF ∘ .inl) fun h => h.elim (victimF ∘ .inr ∘ .inl)
          (span7_dirty b8 ts.canonical (acctOrEmpty_eq_of_lookup eQ ▸ zQ))
    refine ⟨?_, fun fk fa hfk hNeP hNeS hNe22 =>
      commitDataClean hFoot hTailF fKeep hfk hNeS hNe22 (ne012 hfk hNeP) fun j _ m eq => by
        cases List.mem_singleton.mp m
        exact hNeP (Option.some.inj ((eq.symm ▸ hfk).symm.trans eQ) ▸ typedQ.1)⟩
    by_cases hIs7 : lpPflKey = b8.key 7
    · have hPreQ : pre = oQ := Option.some.inj ((hIs7 ▸ lookup).symm.trans eQ)
      subst hPreQ
      obtain ⟨after, hLkA, hOpenPost, hCtxA, hImA⟩ :=
        mode1KeeperReadback liveP dexP ownP hIs7 eQ ts hdrQ hU2.2.1 hOM7 hIm7 agree6 hTailF
      obtain ⟨d0, m0, v0, l0, mi0, va0, tp0, sl0, p0, mo0, si0, nn0, rq0, rb0, idx0, slt0, md0,
        sf0, fc0, sI0, sSe0, sD0, sFr0, hHd0, _, hTr0, hFee0⟩ :=
        liquidation_trigger_fee_and_bound hSp0 (fun _ _ _ _ _ _ _ _ _ hu _ => by
          cases hU.symm.trans hu
          exact pf) run
      exact ⟨after, hLkA, Or.inr (.mk lookup hLkA hOpenPost hCtxA hImA metas signers ix cpi post rfl
        (.mk b lpNe.2.2.symm run d0 m0 v0 l0 mi0 va0 tp0 sl0 p0 mo0 si0 nn0 rq0 rb0
          idx0 slt0 md0 sf0 fc0 sI0 sSe0 sD0 sFr0 hHd0 hTr0 (liquidation_exact_fee_bounded _ _ _ _)))⟩
    · obtain ⟨a', ha', ho, hd⟩ := commitDataClean hFoot hTailF fKeep lookup lpSpl lp22 lpNe fun j _ m eq => by
        cases List.mem_singleton.mp m
        exact hIs7 eq.symm
      exact ⟨a', ha', Or.inl ⟨ho, hd⟩⟩
  · rw [liqTail_mode0 _ _ _ _ _ _ _ mode _ _ _ _ _ slotIdx hm1] at hTail
    obtain ⟨_, _, tMem, _, _⟩ := mode0_id_frame_gsum pf hi side _ curSlot (hRoomFee.mono (by omega)) hTail
    have hTailF : MemStackOr sFee post (DirtyData b ([0, 1, 2] ++ [])) :=
      tMem.weaken fun _ h => dirty_lift (pflFoot_inDirty b hnd P h)
    obtain ⟨a', ha', ho, hd⟩ := commitDataClean hFoot hTailF fKeep lookup lpSpl lp22 lpNe nofun
    exact ⟨⟨a', ha', Or.inl ⟨ho, hd⟩⟩, fun fk fa hfk hNeP hNeS hNe22 =>
      commitDataClean hFoot hTailF fKeep hfk hNeS hNe22 (ne012 hfk hNeP) nofun⟩

#print axioms core_liquidate_takeover_keeper_delta

end Percolator.Verify.AbstractVaultLpTakeoverCore

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLpTakeoverCore."
