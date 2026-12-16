import Percolator.Verify.AbstractTradeWire1Kernels
namespace Percolator.Verify.AbstractTradeWire1
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs LeanSVM.Verify.AgaveAuto Percolator.Verify.TypedChainComposition
open Percolator.Core.Kernels.Specs.InvMkt
open Percolator.Verify.AbstractKernelInvPfl (PflFoot DataAgrees subU64At_sp addU64AtErr_sp)
section Prefix
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
/-- **S1 (prefix).** From a successful `DexMarketPortfolioAccs.unpack`, the `checkDexMarketPortfolio` body and the
    two `require_dex` checks run on the entry state `serializeTxWithCpi …`: a three-slot bundle with the full
    `DMPCtx` facts. -/
theorem dmp_prefix (hCpi : VerifyCpiHandler) (hB : AgaveTxBounds c metas signers ix) {dex mkt pfl : AccountView}
    {slice : LeanSVM.ByteSlice} {pid : Ptr} {sP s1 s2 s3 : SvmState} (hParse :
    Core.TradeAndLiqOps.DexMarketPortfolioAccs.unpack ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) =
    .ok (dex, mkt, pfl, slice, pid) sP) (hChk : DMPChecks dex mkt pfl pid sP = .ok () s1) (hR1 : Market.require_dex
    (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch s1 = .ok () s2) (hR2 :
    PortfolioHeader.require_dex (AccountView.dataPtr pfl) (AccountView.keyPtr dex) PErr.dexMismatch s2 = .ok () s3) :
    ∃ u : DMPCtx c metas signers ix progId, dex = u.b.slotPtr 0 ∧ mkt = u.b.slotPtr 1 ∧ pfl = u.b.slotPtr 2 ∧ pid =
    u.b.progIdPtr ∧ sP = serializeTxWithCpi c metas signers ix progId hCpi ∧ s1 = serializeTxWithCpi c metas signers
    ix progId hCpi ∧ s2 = serializeTxWithCpi c metas signers ix progId hCpi ∧ s3 = serializeTxWithCpi c metas signers
    ix progId hCpi := by
  have hv : ValidSerializedInput (serializeTxWithCpi c metas signers ix progId hCpi) ACC_MEM_LO
      (txAccSpecs c metas signers) (UInt64.ofNat ix.size) := by svm_agave_close
  unfold Core.TradeAndLiqOps.DexMarketPortfolioAccs.unpack unpack3 at hParse
  svm_peel_prefix hParse with hv
  simp only [pure_ok_iff, Prod.mk.injEq] at hParse
  obtain ⟨⟨rfl, rfl, rfl, _, rfl⟩, rfl⟩ := hParse
  let b : TxSlotBundle c metas signers ix progId 3 := mkStrictBundle hB (by rwa [txAccSpecs_length] at h_count)
    fun | ⟨0, _⟩ => nonDup_of_marker_on_validInput hv (by omega) h_nd_0
        | ⟨1, _⟩ => nonDup_of_marker_on_validInput hv (by omega) h_nd_1
        | ⟨2, _⟩ => nonDup_of_marker_on_validInput hv (by omega) h_nd_2
  have hnd : ∀ i : Fin 3, b.nonDup i = true := fun _ => rfl
  simp only [DMPChecks, bind_ok_iff] at hChk
  obtain ⟨_, _, hA, _, _, hB', _, _, hC, _, _, hD, _, _, hE, hF⟩ := hChk
  obtain ⟨wD, rfl⟩ := dmp_wr hCpi b 0 (hnd 0) hA
  obtain ⟨wM, rfl⟩ := dmp_wr hCpi b 1 (hnd 1) hB'
  obtain ⟨wP, rfl⟩ := dmp_wr hCpi b 2 (hnd 2) hC
  obtain ⟨rfl, oD, hoD, ownD, szD, magD, svD⟩ := dmp_slot hCpi b 0 (hnd 0) (by decide) rfl hD
  obtain ⟨rfl, oM, hoM, ownM, szM, magM, svM⟩ := dmp_slot hCpi b 1 (hnd 1) (by decide) rfl hE
  obtain ⟨rfl, oP, hoP, ownP, szP, magP, svP⟩ := dmp_slot hCpi b 2 (hnd 2) (by decide) rfl hF
  obtain ⟨hm1, rfl⟩ := (Market.require_dex_ok_iff _ _ _ _ _).mp hR1
  obtain ⟨hp1, rfl⟩ := (PortfolioHeader.require_dex_ok_iff _ _ _ _ _).mp hR2
  obtain rfl := dmp_acct_eq b hoD
  obtain rfl := dmp_acct_eq b hoM
  obtain rfl := dmp_acct_eq b hoP
  have hmem := serializeTxWithCpi_mem c metas signers ix progId hCpi
  rw [dmp_mkt_mem hmem, dmp_rp_mem hmem] at hm1
  rw [dmp_hdr_mem hmem, dmp_rp_mem hmem] at hp1
  have hk0 := b.lift_read_keyPtr (hnd 0)
  have hag : DataAgrees b.sPre (b.dataPtr 2) (b.acct 2) := fun off hoff =>
    ((b.slot_info (hnd 2)).2.2.2.2.2.2.2.2.2 off (szP ▸ hoff)).symm
  exact ⟨⟨b, hnd, _, _, _, hoD, hoM, hoP, ownD, ownM, ownP, szD, szM, szP, magD, magM, magP, wD, wM, wP,
    Dex.readBytes_eq_read_pre b (hnd 0) (Nat.le_of_eq szD.symm),
    Market.readBytes_eq_read_pre b (hnd 1) (Nat.le_of_eq szM.symm),
    PortfolioHeader.readBytes_eq_read_pre b (hnd 2) (Nat.le_trans (by decide) (Nat.le_of_eq szP.symm)), hag,
    hm1.trans hk0, hp1.trans hk0, ⟨svD, svM, svP, dmp_data_disjoint b 0 1 szD szM, dmp_data_disjoint b 0 2 szD szP,
      dmp_data_disjoint b 1 2 szM szP⟩, b.key_ne (by decide) (hnd 0) (hnd 1),
    b.key_ne (by decide) (hnd 0) (hnd 2), b.key_ne (by decide) (hnd 1) (hnd 2)⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
/-! ### S2 helpers: dirty footprint and post-commit accounts -/
/-- Each leading slot's account is at least as large as its typed record. -/
theorem DMPCtx.fit (u : DMPCtx c metas signers ix progId) : Dex.size.toNat ≤ (u.b.acct 0).data.size ∧
    Market.size.toNat ≤ (u.b.acct 1).data.size ∧ PflOff.size.toNat ≤ (u.b.acct 2).data.size := by
  rw [dmp_acct_eq u.b u.hD, dmp_acct_eq u.b u.hM, dmp_acct_eq u.b u.hP, u.szD, u.szM, u.szP]
  exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
theorem dmp_foot_dirty (u : DMPCtx c metas signers ix progId) {x : Ptr} (h : PflFoot (u.b.dataPtr 0) (u.b.dataPtr 1)
    (u.b.dataPtr 2) x) : u.b.inDirtyDataSlots [0, 1, 2] x := by
  rcases h with hd | hm | hp
  · exact WireAuto.in_dirtyData_base (dirty := [0, 1, 2]) (i := 0) (by simp) (u.hnd 0)
      (Nat.le_add_right_of_le u.fit.1) (inFieldSpans_inSpan u.pf.vd (by decide) hd)
  · exact WireAuto.in_dirtyData_base (dirty := [0, 1, 2]) (i := 1) (by simp) (u.hnd 1)
      (Nat.le_add_right_of_le u.fit.2.1) (inFieldSpans_inSpan u.pf.vm (by decide) hm)
  · exact WireAuto.in_dirtyData_base (dirty := [0, 1, 2]) (i := 2) (by simp) (u.hnd 2)
      (Nat.le_add_right_of_le u.fit.2.2) hp
theorem dmp_gsum_of_pflMmExact {a : ChainAcct} {s : SvmState} {p : Ptr} (hH : pflOf a = PortfolioHeader.read s p) (hL
    : ∀ j : Nat, j < 8 → legOf a j = Leg.read s (legPtrAt p (UInt64.ofNat j))) (h : PflMmExact a) : GSum s p := by
  unfold GSum TypedCommitAndSplBridge.svmActiveLegSum PflMmExact Percolator.Verify.TypedChainComposition.legSum at *
  rw [← hH, h, c_max]
  exact congrArg List.sum (List.map_congr_left fun j hj => by rw [hL j (List.mem_range.mp hj)])
end Prefix
/-! ### S2: the shared environment of the three-slot commit -/
/-- Everything the conjunct lemmas of `dmp_stepFacts` use: old/new accounts of the three slots, their typed
    readbacks at `s0` / `sPost`, identity (`DMId`), and untouchedness of every other key. -/
structure Env (progId : Pubkey) (c c' : Chain) (k0 k1 k2 : Pubkey) (oD oM oP aD aM aP : ChainAcct)
    (s0 sPost : SvmState) (d m p : Ptr) : Prop where
  hoD : c.accts k0 = some oD
  hoM : c.accts k1 = some oM
  hoP : c.accts k2 = some oP
  preD : IsDexAcct progId oD
  preM : IsMktAcct progId oM
  preP : IsPflAcct progId oP
  cD : c'.accts k0 = some aD
  cM : c'.accts k1 = some aM
  cP : c'.accts k2 = some aP
  ownD : aD.owner = progId
  ownM : aM.owner = progId
  ownP : aP.owner = progId
  szD : aD.data.size = Dex.size.toNat
  szM : aM.data.size = Market.size.toNat
  szP : aP.data.size = PflOff.size.toNat
  rdD : dexOf aD = Dex.read sPost d
  rdM : mktOf aM = Market.read sPost m
  rdP : pflOf aP = PortfolioHeader.read sPost p
  oldD : dexOf oD = Dex.read s0 d
  oldM : mktOf oM = Market.read s0 m
  oldP : pflOf oP = PortfolioHeader.read s0 p
  mdex : (Market.read s0 m).dex = k0
  pdex : (PortfolioHeader.read s0 p).dex = k0
  oldLeg : ∀ j : Nat, j < 8 → legOf oP j = Leg.read s0 (legPtrAt p (UInt64.ofNat j))
  rdLeg : ∀ j : Nat, j < 8 → legOf aP j = Leg.read sPost (legPtrAt p (UInt64.ofNat j))
  hId : DMId s0 sPost d m p
  k01 : k0 ≠ k1
  k02 : k0 ≠ k2
  k12 : k1 ≠ k2
  untouched : ∀ k a, k ≠ k0 → k ≠ k1 → k ≠ k2 → c.accts k = some a → c'.accts k = some a
section EnvLemmas
variable {progId : Pubkey} {c c' : Chain} {k0 k1 k2 : Pubkey} {oD oM oP aD aM aP : ChainAcct}
  {s0 sPost : SvmState} {d m p : Ptr}
theorem sz_dm : Dex.size.toNat ≠ Market.size.toNat := by decide
theorem sz_dp : Dex.size.toNat ≠ portfolioLayout.totalSize.toNat := portfolioLayout_totalSize ▸ by decide
theorem sz_mp : Market.size.toNat ≠ portfolioLayout.totalSize.toNat := portfolioLayout_totalSize ▸ by decide
theorem Env.postD (E : Env progId c c' k0 k1 k2 oD oM oP aD aM aP s0 sPost d m p) : IsDexAcct progId aD :=
  ⟨E.ownD, E.szD, by simpa only [E.rdD, E.hId.1, ← E.oldD] using E.preD.2.2⟩
theorem Env.postM (E : Env progId c c' k0 k1 k2 oD oM oP aD aM aP s0 sPost d m p) : IsMktAcct progId aM ∧ (mktOf
    aM).dex = (mktOf oM).dex :=
  ⟨⟨E.ownM, E.szM, by simpa only [E.rdM, E.hId.2.1, ← E.oldM] using E.preM.2.2⟩, by rw [E.rdM, E.hId.2.2.1, ← E.oldM]⟩
theorem Env.postP (E : Env progId c c' k0 k1 k2 oD oM oP aD aM aP s0 sPost d m p) : IsPflAcct progId aP ∧ (pflOf
    aP).dex = (pflOf oP).dex :=
  ⟨⟨E.ownP, portfolioLayout_totalSize ▸ E.szP, by simpa only [E.rdP, E.hId.2.2.2.1, ← E.oldP] using E.preP.2.2⟩,
    by rw [E.rdP, E.hId.2.2.2.2, ← E.oldP]⟩
/-- Every pre-account is one of the three slots, or lives at a key distinct from all three. -/
private theorem Env.cases (E : Env progId c c' k0 k1 k2 oD oM oP aD aM aP s0 sPost d m p) {k : Pubkey} {a : ChainAcct}
    (hk : c.accts k = some a) : (k = k0 ∧ a = oD) ∨ (k = k1 ∧ a = oM) ∨ (k = k2 ∧ a = oP) ∨ (k ≠ k0 ∧ k ≠ k1 ∧ k ≠ k2)
    := by
  by_cases e0 : k = k0
  · exact Or.inl ⟨e0, Option.some.inj (hk.symm.trans (e0 ▸ E.hoD))⟩
  by_cases e1 : k = k1
  · exact Or.inr (Or.inl ⟨e1, Option.some.inj (hk.symm.trans (e1 ▸ E.hoM))⟩)
  by_cases e2 : k = k2
  · exact Or.inr (Or.inr (Or.inl ⟨e2, Option.some.inj (hk.symm.trans (e2 ▸ E.hoP))⟩))
  exact Or.inr (Or.inr (Or.inr ⟨e0, e1, e2⟩))
end EnvLemmas
/-! ### S2: conjunct lemmas -/
/-- The universal market/portfolio clauses of `TypedChainGlobalInvAt`, as a per-account predicate. -/
def UPred (w : TypedWorld) (_k : Pubkey) (a : ChainAcct) : Prop :=
  ((IsMktAcct w.progId a ∧ (mktOf a).dex = w.dexKey) → MktGlobalInv (mktOf a)) ∧
  ((IsPflAcct w.progId a ∧ (pflOf a).dex = w.dexKey) → PflMmExact a)
theorem magic_ne_closed : MAGIC_DEX ≠ MAGIC_CLOSED ∧ MAGIC_MARKET ≠ MAGIC_CLOSED ∧ MAGIC_PORTFOLIO ≠ MAGIC_CLOSED := by
  decide
section Conj
variable (w : TypedWorld) {c c' : Chain} {k0 k1 k2 : Pubkey} {oD oM oP aD aM aP : ChainAcct}
  {s0 sPost : SvmState} {d m p : Ptr}
  (E : Env w.progId c c' k0 k1 k2 oD oM oP aD aM aP s0 sPost d m p)
theorem uPred_lam (k : Pubkey) (a : ChainAcct) (lam : UInt64) (h : UPred w k a) : UPred w k { a with lamports := lam }
    := h
theorem uPred_empty (k : Pubkey) (lam : UInt64) : UPred w k (emptyChainAcct k lam) :=
  ⟨fun ⟨h, _⟩ => absurd (show 0 = _ from h.2.1) (by decide), fun ⟨h, _⟩ => absurd (show 0 = _ from h.2.1) (by decide)⟩
theorem uPred_old (hInv : w.Inv c) : ∀ k a, c.accts k = some a → UPred w k a :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, _, hMk, hPf⟩ := hInv
  fun k a hk => ⟨fun ⟨h1, h2⟩ => hMk k a hk h1 h2, fun ⟨h1, h2⟩ => hPf k a hk h1 h2⟩
include E
theorem caseA_pre (hInv : w.Inv c) (hA : k0 = w.dexKey) : MktGlobalInv (Market.read s0 m) ∧ DexBucketsConserved
    (Dex.read s0 d) ∧ GSum s0 p := by
  obtain ⟨dA, -, hdA, -, -, hBk, -, -, -, -, -, -, hMk, hPf⟩ := hInv
  obtain rfl : dA = oD := Option.some.inj (hdA.symm.trans (hA ▸ E.hoD))
  exact ⟨E.oldM ▸ hMk k1 oM E.hoM E.preM (by rw [E.oldM, E.mdex, hA]), E.oldD ▸ hBk,
    dmp_gsum_of_pflMmExact E.oldP E.oldLeg (hPf k2 oP E.hoP E.preP (by rw [E.oldP, E.pdex, hA]))⟩
theorem dexKey_ne {dA : ChainAcct} (hdA : c.accts w.dexKey = some dA) (hDexA : IsDexAcct w.progId dA) : w.dexKey ≠ k1
    ∧ w.dexKey ≠ k2 :=
  ⟨fun h => sz_dm ((Option.some.inj ((h ▸ hdA).symm.trans E.hoM) ▸ hDexA).2.1.symm.trans E.preM.2.1),
    fun h => sz_dp ((Option.some.inj ((h ▸ hdA).symm.trans E.hoP) ▸ hDexA).2.1.symm.trans E.preP.2.1)⟩
theorem dexOut (hInv : w.Inv c) (hK : MktGlobalInv (Market.read s0 m) → DexBucketsConserved (Dex.read s0 d) → KeepsInv
    (Dex.read s0 d) (Market.read s0 m) (Dex.read sPost d) (Market.read sPost m)) {dA : ChainAcct} (hdA : c.accts
    w.dexKey = some dA) (hDexA : IsDexAcct w.progId dA) (hcons : DexBucketsConserved (dexOf dA)) : ∃ dA', c'.accts
    w.dexKey = some dA' ∧ IsDexAcct w.progId dA' ∧ (dexOf dA').quoteMint = (dexOf dA).quoteMint ∧ (dexOf dA').vaultPda
    = (dexOf dA).vaultPda ∧ (dexOf dA').vaultBalance = (dexOf dA).vaultBalance ∧ DexBucketsConserved (dexOf dA') := by
  by_cases hA : k0 = w.dexKey
  · obtain ⟨hM0, hC0, -⟩ := caseA_pre w E hInv hA
    obtain rfl : dA = oD := Option.some.inj (hdA.symm.trans (hA ▸ E.hoD))
    obtain ⟨-, -, hq, hv, hb, hc⟩ := hK hM0 hC0
    rw [← E.oldD, ← E.rdD] at hq hv hb
    exact ⟨aD, hA ▸ E.cD, E.postD, hq, hv, hb, E.rdD ▸ hc⟩
  · obtain ⟨h1, h2⟩ := dexKey_ne w E hdA hDexA
    exact ⟨dA, E.untouched _ _ (Ne.symm hA) h1 h2 hdA, hDexA, rfl, rfl, rfl, hcons⟩
theorem uPred_post (hA : k0 = w.dexKey → MktGlobalInv (Market.read sPost m) ∧ GSum sPost p) : UPred w k0 aD ∧ UPred w
    k1 aM ∧ UPred w k2 aP :=
  ⟨⟨fun ⟨h, _⟩ => absurd (E.szD.symm.trans h.2.1) sz_dm, fun ⟨h, _⟩ => absurd (E.szD.symm.trans h.2.1) sz_dp⟩,
    ⟨fun ⟨_, hd⟩ => E.rdM ▸ (hA (by rwa [(E.postM).2, E.oldM, E.mdex] at hd)).1,
      fun ⟨h, _⟩ => absurd (E.szM.symm.trans h.2.1) sz_mp⟩,
    ⟨fun ⟨h, _⟩ => absurd (E.szP.symm.trans h.2.1) (by decide), fun ⟨_, hd⟩ =>
      TypedCommitAndSplBridge.pflMmExact_of_svmActiveLegSum E.rdP E.rdLeg
        (hA (by rwa [(E.postP).2, E.oldP, E.pdex] at hd)).2⟩⟩
theorem vault_kept {vA : ChainAcct} (hvA : c.accts w.vaultKey = some vA) (hvI : vA.isInitSplTokenV1) : c'.accts
    w.vaultKey = some vA :=
  have distinct {k : Pubkey} {a : ChainAcct} {size : Nat} (old : c.accts k = some a)
      (length : a.data.size = size) (different : size ≠ 165) : w.vaultKey ≠ k := fun hk => different
    (length.symm.trans (congrArg (·.data.size) (Option.some.inj ((hk ▸ old).symm.trans hvA)) |>.trans hvI.2.1))
  E.untouched _ _ (distinct E.hoD E.preD.2.1 (by decide)) (distinct E.hoM E.preM.2.1 (by decide))
    (distinct E.hoP E.preP.2.1 (portfolioLayout_totalSize ▸ by decide)) hvA
theorem frozen_out (hInv : w.Inv c) (hK : MktGlobalInv (Market.read s0 m) → DexBucketsConserved (Dex.read s0 d) →
    KeepsInv (Dex.read s0 d) (Market.read s0 m) (Dex.read sPost d) (Market.read sPost m)) : AuthFrozen w.progId
    w.dexKey c c' := by
  obtain ⟨dA0, -, hdA0, -, -, hBk, -⟩ := id hInv
  refine ⟨fun dA hdA hDex => ?_, fun k a hk hM hd => ?_, fun k a hk hR => ?_⟩
  · obtain ⟨dA', h1, h2, h3, h4, -, -⟩ :=
      dexOut w E hInv hK hdA hDex (Option.some.inj (hdA0.symm.trans hdA) ▸ hBk)
    exact ⟨dA', h1, h2, h3, h4⟩
  · rcases E.cases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨e0, e1, e2⟩
    · exact absurd (E.preD.2.1.symm.trans hM.2.1) sz_dm
    · obtain ⟨hM0, hC0, -⟩ := caseA_pre w E hInv (by rwa [E.oldM, E.mdex] at hd)
      exact ⟨aM, E.cM, Or.inl ⟨E.postM.1, E.postM.2.trans hd, E.rdM ▸ E.oldM ▸ (hK hM0 hC0).2.1⟩⟩
    · exact absurd (hM.2.1.symm.trans E.preP.2.1) sz_mp
    · exact ⟨a, E.untouched k a e0 e1 e2 hk, Or.inl ⟨hM, hd, rfl⟩⟩
  · rcases E.cases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨e0, e1, e2⟩
    · exact absurd (E.preD.2.2.symm.trans hR.2.2) magic_ne_closed.1
    · exact absurd (E.preM.2.2.symm.trans hR.2.2) magic_ne_closed.2.1
    · exact absurd (E.preP.2.2.symm.trans hR.2.2) magic_ne_closed.2.2
    · exact ⟨a, E.untouched k a e0 e1 e2 hk, hR⟩
end Conj
theorem dmp_acctOrEmpty {c : Chain} {k : Pubkey} {a : ChainAcct} (h : c.accts k = some a) : c.acctOrEmpty k = a :=
  acctOrEmpty_eq_of_lookup h
end Percolator.Verify.AbstractTradeWire1
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractTradeWire1."
