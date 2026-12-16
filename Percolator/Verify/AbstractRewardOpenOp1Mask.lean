import Percolator.Verify.AbstractRewardOpenOp1Prefix

/-!
Combines `linkedStartPrefix`, `op1_pull_branch`, and `startEpochTail_tight_any` into
`mask1_and_obs1_linked`: every successful linked `op1` (`handleStartEpoch`) yields
`Frame c d (edits1Linked L c e)` and `D1Linked L c d e`.
-/
namespace Percolator.Verify.AbstractRewardOpenOp1Mask

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.CPI
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward LeanSVM.Verify.SvmPeel
open Percolator Percolator.RewardModule
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountTrace
open Percolator.Verify.AbstractRewardAccountComplete
open Percolator.Verify.AbstractRewardTraceInv
open Percolator.Verify.AbstractRewardFullTrace
open Percolator.Verify.AbstractRewardDbWorld
open Percolator.Verify.AbstractRewardDbLocal
open Percolator.Verify.AbstractRewardDbSlots
open Percolator.Verify.AbstractRewardDbOp1
open Percolator.Verify.AbstractRewardOpenDefs
open Percolator.Verify.AbstractRewardOpenCpiEq
open Percolator.Verify.AbstractRewardOpenCpiEq2
open Percolator.Verify.AbstractRewardOpenKeySafe
open Percolator.Verify.AbstractRewardOpenCoreHelpers
open Percolator.Verify.AbstractRewardOpenOp1Slots
open Percolator.Verify.AbstractRewardOpenOp1Prefix

theorem mask1_and_obs1_linked {a e coreProgId : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    {t : RewardDbTxn} {u : SvmState}
    (inv : CompleteRewardDbInv a L c) (hDist : CoreProgramIdsDistinct L coreProgId)
    (hb : t.Bound L c) (ho : byteArrayRead t.ix 0 = 1) (ep : AtKey t 1 e)
    (ok : RewardModule.dispatch ACC_MEM_LO (serializeLinked t L coreProgId c) = .ok () u)
    (eq : d = commitTx c t.metas t.signers u) :
    Frame c d (edits1Linked L c e) ∧ D1Linked L c d e := by
  have sl := op1_linked_slots inv hb ho ep ok
  obtain ⟨j⟩ := entryLinked hb ho ok
  have hRoom0 : MathSpecs.StackRoom (serializeLinked t L coreProgId c) 745 :=
    ⟨by change 745 ≤ STACK_MEM_HI.toNat
        decide, Nat.le_refl _⟩
  obtain ⟨ep', dex, mkt, auth, mint, vault, dest, tok, prog, z, pulled, term,
    c1, c2, c3, c4, c5, c6, c7, c8, c9, nds, hLen10, hDestKeyS, tail, branch⟩ :=
    linkedStartPrefix j hRoom0 ok
  have hv := validInput_linked (coreProgId := coreProgId) hb
  have hMem := serializeLinked_mem t L coreProgId c
  have hl : 10 ≤ t.metas.length := by
    have hm := congrArg Prod.fst (SvmStep.ok.inj (j.parse.symm.trans hv.parseIxOnly_valid)).1
    change j.n = UInt64.ofNat _ at hm
    rw [hm, txAccSpecs_length] at hLen10
    have h := UInt64.le_iff_toNat_le.mp hLen10
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hb.bounds.1 (by decide))] at h
    exact h
  have nx (i : Nat) (hi : i < 10) :
      AccountView.nextCursor (V t c i) (serializeLinked t L coreProgId c) =
        .ok (V t c (i + 1)) (serializeLinked t L coreProgId c) :=
    hv.nextCursor_at (txAccSpecs_length c t.metas t.signers ▸ (by omega))
  cases (nx 0 (by decide)).symm.trans c1
  cases (nx 1 (by decide)).symm.trans c2
  cases (nx 2 (by decide)).symm.trans c3
  cases (nx 3 (by decide)).symm.trans c4
  cases (nx 4 (by decide)).symm.trans c5
  cases (nx 5 (by decide)).symm.trans c6
  cases (nx 6 (by decide)).symm.trans c7
  cases (nx 7 (by decide)).symm.trans c8
  cases (nx 8 (by decide)).symm.trans c9
  change startEpochTail (V t c 0) (V t c 1) term pulled z = .ok () u at tail
  change accKey (serializeLinked t L coreProgId c) (V t c 7) =
    readPubkey (serializeLinked t L coreProgId c) ((V t c 0).dataPtr + RewOff.quoteVault) at hDestKeyS
  have hNdAll : ∀ (k : Nat) (hk : k < 10), ((txAccSpecs c t.metas t.signers)[k]'(by
      rw [txAccSpecs_length]
      omega)).isDup = false := by
    intro k hk
    have hCase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
    rcases hCase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact slot_nonDup_linked hb (by omega) (nds _ (by simp))
  have hU64Eq (p : Ptr) : (serializeLinked t L coreProgId c).readU64 p = (t.serialize L c).readU64 p :=
    readU64_eq_of_mem_eq fun _ _ => congrFun hMem _
  have hDestKey : (t.metas[7]'(by omega)).key = L.quoteVaultKey := by
    have hPkEq (p : Ptr) : readPubkey (serializeLinked t L coreProgId c) p = readPubkey (t.serialize L c) p := by
      unfold readPubkey
      rw [hU64Eq, hU64Eq, hU64Eq, hU64Eq]
    have h1 := slot_key hb (by omega) (hNdAll 7 (by decide))
    have hFitQ : RewOff.quoteVault.toNat + 32 ≤ (dbData c (t.metas[0]'sl.j0).key).size := by
      rw [sl.k0, sl.sz0]
      decide
    have h2 := slot_readPubkey (off := RewOff.quoteVault) hb sl.j0 sl.nd0 hFitQ (by decide)
    rw [sl.k0, inv.accounting.binding.quoteKey] at h2
    exact h1.symm.trans (((hPkEq _).symm.trans (hDestKeyS.trans (hPkEq _))).trans h2)
  have hPreZ :
      MathSpecs.StackRoom z 57 ∧
      (∀ x : Ptr, ¬ AllowedByte t c (edits1Pull L c) x → z.mem x = (t.serialize L c).mem x) ∧
      ((pulled = 0 ∧ ∀ x : Ptr, ¬ AllowedByte t c (fun _ _ => False) x → z.mem x = (t.serialize L c).mem x) ∨
        ((dbData c L.quoteVaultKey).size = 165 ∧ metaIsWritable t.metas L.quoteVaultKey = true ∧
          (splBalance z (V t c 7)).toNat = bal c L.quoteVaultKey + pulled.toNat)) := by
    rcases branch with ⟨rfl, rfl⟩ | ⟨prep, tab, amt, bump, hd, priv, st, pmem, eqTab, call, hBalZ⟩
    · exact ⟨hRoom0.mono (by decide), fun x _ => congrFun hMem x, Or.inl ⟨rfl, fun x _ => congrFun hMem x⟩⟩
    · rw [claimBody_eq] at call
      have hCall : claimBody (V t c 9) (V t c 2) (V t c 3) (V t c 4) (V t c 5) (V t c 6) (V t c 7)
          (V t c 8) amt (V t c 0).keyPtr bump prep = .ok () z := by
        simp only [List.cons.injEq, and_true] at eqTab
        obtain ⟨e0, e1, e2, e3, e4, e5, e6⟩ := eqTab
        rw [e0, e1, e2, e3, e4, e5, e6] at call
        exact call
      obtain ⟨hSz7, hW7, hStZ, hZAllow⟩ :=
        op1_pull_branch inv hDist hb hl hNdAll hDestKey hd priv st pmem hCall
      have hBalPre : (splBalance (serializeLinked t L coreProgId c) (V t c 7)).toNat = bal c L.quoteVaultKey := by
        have h1 := hU64Eq ((V t c 7).dataPtr + 64)
        have hFit64 : (64 : UInt64).toNat + 8 ≤ (dbData c (t.metas[7]'(by omega)).key).size := by
          rw [hDestKey, hSz7]
          decide
        have h2 := slot_readU64 (off := 64) hb (by omega) (hNdAll 7 (by decide)) hFit64
        rw [hDestKey] at h2
        exact congrArg UInt64.toNat (h1.trans h2)
      rw [hBalPre] at hBalZ
      exact ⟨hStZ.room_after hRoom0, hZAllow, Or.inr ⟨hSz7, hW7, hBalZ⟩⟩
  obtain ⟨roomZ, hZPull, hBranchQ⟩ := hPreZ
  obtain ⟨hLo0, hHi0⟩ := slot_bounds hb sl.j0 sl.nd0
  obtain ⟨hLo1, hHi1⟩ := slot_bounds hb sl.j1 sl.nd1
  rw [sl.k0, sl.sz0] at hHi0
  rw [sl.k1, sl.sz1] at hHi1
  have hD0 : (V t c 0).dataPtr.toNat = (V t c 0).toNat + 88 := add_nat_of 88 (by omega)
  have hD1 : (V t c 1).dataPtr.toNat = (V t c 1).toNat + 88 := add_nat_of 88 (by omega)
  have hK0 : (V t c 0).keyPtr.toNat = (V t c 0).toNat + 8 := add_nat_of 8 (by omega)
  have hK1 : (V t c 1).keyPtr.toNat = (V t c 1).toNat + 8 := add_nat_of 8 (by omega)
  have disj01 := serializeTx_nonDup_disj_slots c t.metas t.signers t.ix L.progId hb.bounds
    sl.j0 sl.j1 (by decide) sl.nd0 sl.nd1
  rw [sl.k0, sl.k1] at disj01
  change (V t c 0).toNat + 88 + (dbData c L.cfgKey).size + ABI.maxPermittedDataIncrease.toNat ≤ (V t c 1).toNat ∨
    (V t c 1).toNat + 88 + (dbData c e).size + ABI.maxPermittedDataIncrease.toNat ≤ (V t c 0).toNat at disj01
  rw [sl.sz0, sl.sz1] at disj01
  have hLoAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h400 : (400 : UInt64).toNat = 400 := rfl
  have h112 : (112 : UInt64).toNat = 112 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h10240 : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hSD (p1 w1 p2 w2 : UInt64)
      (h : p1.toNat + w1.toNat ≤ p2.toNat ∨ p2.toNat + w2.toNat ≤ p1.toNat) :
      spansDisjoint p1 w1 p2 w2 := h
  obtain ⟨hTailMem, hMg, hEpCfg, hActKey, hCons, hEpRead, hFlag⟩ :=
    startEpochTail_tight_any roomZ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (hSD _ _ _ _ (by omega)) (hSD _ _ _ _ (by omega))
      (hSD _ _ _ _ (by omega)) (hSD _ _ _ _ (by omega)) tail
  have hLoc : Local t c u (edits1Linked L c e) := tail_local_of_pre hb sl hZPull hTailMem
  have hFr : Frame c d (edits1Linked L c e) := eq ▸ liftFrame hLoc
  have hSz0U := (hLoc L.cfgKey (V t c 0) ⟨0, sl.j0, sl.k0, sl.nd0, rfl⟩ sl.w0).2.1
  have hSz1U := (hLoc e (V t c 1) ⟨1, sl.j1, sl.k1, sl.nd1, rfl⟩ sl.w1).2.1
  have hW0 (off : UInt64) (hf : off.toNat + 8 ≤ 400) :
      dbWord d L.cfgKey off = u.readU64 ((V t c 0).dataPtr + off) :=
    eq ▸ commit_dbWord hb sl.j0 sl.k0 sl.nd0 sl.w0 hSz0U (by
      have := sl.sz0
      omega)
  have hW1 (off : UInt64) (hf : off.toNat + 8 ≤ 112) :
      dbWord d e off = u.readU64 ((V t c 1).dataPtr + off) :=
    eq ▸ commit_dbWord hb sl.j1 sl.k1 sl.nd1 sl.w1 hSz1U (by
      have := sl.sz1
      omega)
  have hZKey (idx sz : Nat) (hidx : idx < t.metas.length)
      (ndIdx : ((txAccSpecs c t.metas t.signers)[idx]'(txAccSpecs_length c t.metas t.signers ▸ hidx)).isDup = false)
      (k : Pubkey) (hK : (t.metas[idx]'hidx).key = k)
      (hSz : (dbData c k).size = sz) (hOwn : dbOwner c k = L.progId)
      (hHiK : (V t c idx).toNat + 88 + sz < 2 ^ 64)
      (hKi : (V t c idx).keyPtr.toNat = (V t c idx).toNat + 8) :
      readPubkey z (V t c idx).keyPtr = k := by
    have hOwnIdx : dbOwner c (t.metas[idx]'hidx).key = L.progId := hK ▸ hOwn
    have h1 : readPubkey z (V t c idx).keyPtr = readPubkey (t.serialize L c) (V t c idx).keyPtr :=
      readPubkey_eq_of_mem_agree (by omega) fun x hx =>
        z_agrees_owned inv hb hidx ndIdx hOwnIdx hZPull
          (by unfold inSpanNat at hx
              omega)
          (by unfold inSpanNat at hx
              rw [hK, hSz]
              omega)
          (by unfold inSpanNat at hx
              omega)
    have hSk := slot_key hb hidx ndIdx
    rw [hK] at hSk
    exact h1.trans hSk
  have hZCfgKey := hZKey 0 400 sl.j0 sl.nd0 L.cfgKey sl.k0 sl.sz0 inv.accounting.binding.cfgOwner (by omega) hK0
  have hZEpKey := hZKey 1 112 sl.j1 sl.nd1 e sl.k1 sl.sz1 sl.own1 (by omega) hK1
  have hZRoll : z.readU64 ((V t c 0).dataPtr + RewOff.rolloverQuote) =
      dbWord c L.cfgKey RewOff.rolloverQuote := by
    have h368' : ((V t c 0).dataPtr + RewOff.rolloverQuote).toNat = (V t c 0).dataPtr.toNat + 368 :=
      add_nat_of 368 (by omega)
    have h1 : z.readU64 ((V t c 0).dataPtr + RewOff.rolloverQuote) =
        (t.serialize L c).readU64 ((V t c 0).dataPtr + RewOff.rolloverQuote) :=
      readU64_eq_of_mem_agree (by omega) fun x hx =>
        z_agrees_owned inv hb sl.j0 sl.nd0 (sl.k0 ▸ inv.accounting.binding.cfgOwner) hZPull
          (by unfold inSpanNat at hx
              omega)
          (by unfold inSpanNat at hx
              rw [sl.k0, sl.sz0]
              omega)
          (by unfold inSpanNat at hx
              omega)
    have hFitR : RewOff.rolloverQuote.toNat + 8 ≤ (dbData c (t.metas[0]'sl.j0).key).size := by
      rw [sl.k0, sl.sz0]
      decide
    exact h1.trans (sl.k0 ▸ slot_readU64 (off := RewOff.rolloverQuote) hb sl.j0 sl.nd0 hFitR)
  have hBalPost : bal d L.quoteVaultKey = bal c L.quoteVaultKey + pulled.toNat := by
    rcases hBranchQ with ⟨rfl, hZAll⟩ | ⟨hSz7, hW7, hBalZ⟩
    · have hFrSkip := eq ▸ liftFrame (tail_local_of_pre hb sl hZAll hTailMem)
      have hSame : dbData d L.quoteVaultKey = dbData c L.quoteVaultKey := by
        apply hFrSkip.same
        intro _ hw
        rcases hw with hF | ⟨h1, _⟩ | h1
        · exact False.elim hF
        · exact (inv.accounting.binding.not_vault inv.accounting.binding.cfgOwner).1 h1.symm
        · exact (inv.accounting.binding.not_vault sl.own1).1 h1.symm
      unfold bal N dbWord
      rw [hSame]
      rfl
    · have hSz7U := (hLoc L.quoteVaultKey (V t c 7) ⟨7, by omega, hDestKey, hNdAll 7 (by decide), rfl⟩ hW7).2.1
      have hFit64 : (64 : UInt64).toNat + 8 ≤ (dbData c L.quoteVaultKey).size := by
        rw [hSz7]
        decide
      have hW7U : dbWord d L.quoteVaultKey 64 = u.readU64 ((V t c 7).dataPtr + 64) :=
        eq ▸ commit_dbWord hb (by omega) hDestKey (hNdAll 7 (by decide)) hW7 hSz7U hFit64
      obtain ⟨_, hHi7⟩ := slot_bounds hb (by omega) (hNdAll 7 (by decide))
      rw [hDestKey, hSz7] at hHi7
      have hD7 : (V t c 7).dataPtr.toNat = (V t c 7).toNat + 88 := add_nat_of 88 (by omega)
      have h64' : ((V t c 7).dataPtr + 64).toNat = (V t c 7).dataPtr.toNat + 64 := add_nat_of 64 (by omega)
      have d07 := serializeTx_nonDup_disj_slots c t.metas t.signers t.ix L.progId hb.bounds
        sl.j0 (by omega) (by decide) sl.nd0 (hNdAll 7 (by decide))
      have d17 := serializeTx_nonDup_disj_slots c t.metas t.signers t.ix L.progId hb.bounds
        sl.j1 (by omega) (by decide) sl.nd1 (hNdAll 7 (by decide))
      rw [sl.k0, hDestKey] at d07
      rw [sl.k1, hDestKey] at d17
      change (V t c 0).toNat + 88 + (dbData c L.cfgKey).size + ABI.maxPermittedDataIncrease.toNat ≤ (V t c 7).toNat ∨
        (V t c 7).toNat + 88 + (dbData c L.quoteVaultKey).size +
          ABI.maxPermittedDataIncrease.toNat ≤ (V t c 0).toNat at d07
      change (V t c 1).toNat + 88 + (dbData c e).size + ABI.maxPermittedDataIncrease.toNat ≤ (V t c 7).toNat ∨
        (V t c 7).toNat + 88 + (dbData c L.quoteVaultKey).size +
          ABI.maxPermittedDataIncrease.toNat ≤ (V t c 1).toNat at d17
      rw [sl.sz0, hSz7] at d07
      rw [sl.sz1, hSz7] at d17
      have hTail7 : u.readU64 ((V t c 7).dataPtr + 64) = z.readU64 ((V t c 7).dataPtr + 64) := by
        apply readU64_eq_of_mem_agree (by omega)
        intro x hx
        unfold inSpanNat at hx
        apply hTailMem x
        rintro (hSt | hC | hE)
        · omega
        · unfold inSpan at hC
          have h296' : ((V t c 0).dataPtr + 296).toNat = (V t c 0).dataPtr.toNat + 296 := add_nat_of 296 (by omega)
          simp only [UInt64.reduceToNat] at hC d07
          omega
        · unfold inSpan at hE
          simp only [UInt64.reduceToNat] at hE d17
          omega
      unfold bal N
      rw [show SPL_TOKEN_AMOUNT_OFF = 64 from rfl, hW7U, hTail7]
      exact hBalZ
  refine ⟨hFr, sl.own1, sl.blank1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold magic
    rw [hW1 0 (by decide), readU64_toUInt32]
    exact hMg
  · rw [eq, commit_dbPubkey hb sl.j1 sl.k1 sl.nd1 sl.w1 hSz1U (sl.sz1.symm ▸ by decide) (by decide)]
    exact hEpCfg.trans hZCfgKey
  · rw [eq, commit_dbByte sl.j1 sl.k1 sl.nd1 sl.w1 hSz1U (sl.sz1.symm ▸ by decide)]
    exact hFlag
  · rw [eq, commit_dbPubkey hb sl.j0 sl.k0 sl.nd0 sl.w0 hSz0U (sl.sz0.symm ▸ by decide) (by decide)]
    exact hActKey.trans hZEpKey
  · change (dbWord d e EpochOff.quotePot).toNat = (dbWord d L.cfgKey RewOff.activeQuote).toNat
    rw [hW1 EpochOff.quotePot (by decide), hW0 RewOff.activeQuote (by decide)]
    exact congrArg Epoch.quotePot hEpRead
  · change (dbWord d e EpochOff.totalBids).toNat = 0
    rw [hW1 EpochOff.totalBids (by decide)]
    exact congrArg Epoch.totalBids hEpRead
  · change (dbWord d e EpochOff.claimedBids).toNat = 0
    rw [hW1 EpochOff.claimedBids (by decide)]
    exact congrArg Epoch.claimedBids hEpRead
  · change (dbWord d e EpochOff.claimedQuote).toNat = 0
    rw [hW1 EpochOff.claimedQuote (by decide)]
    exact congrArg Epoch.claimedQuote hEpRead
  · omega
  · have hAR : A L d + R L d = R L c + pulled.toNat := by
      change (dbWord d L.cfgKey RewOff.activeQuote).toNat +
        (dbWord d L.cfgKey RewOff.rolloverQuote).toNat =
        (dbWord c L.cfgKey RewOff.rolloverQuote).toNat + pulled.toNat
      rw [hW0 RewOff.activeQuote (by decide), hW0 RewOff.rolloverQuote (by decide), ← hZRoll]
      exact hCons
    omega

end Percolator.Verify.AbstractRewardOpenOp1Mask

#print axioms Percolator.Verify.AbstractRewardOpenOp1Mask.mask1_and_obs1_linked
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardOpenOp1Mask."
