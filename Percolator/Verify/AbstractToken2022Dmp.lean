/-
  Percolator.Verify.AbstractToken2022Dmp — Compiled Token-2022 preservation for the 3-slot DMP
  handlers (`refreshLeg`, `clearDeadLeg`, `claimResolved`).
-/
import Percolator.Verify.AbstractToken2022Scope
import Percolator.Verify.AbstractTradeWire1
import Percolator.Verify.AbstractTradeWire3
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractToken2022Dmp

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame
open Percolator Percolator.Core.Kernels.Specs Percolator.Core.Kernels.Specs.InvMkt
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractTradeWire1
open Percolator.Verify.AbstractKernelInvPfl (DataAgrees)
open Percolator.Verify.AbstractToken2022Scope

private theorem env_cases {progId : Pubkey} {c c' : Chain} {k0 k1 k2 : Pubkey} {oD oM oP aD aM aP : ChainAcct}
    {s0 sPost : SvmState} {d m p : Ptr}
    (E : Env progId c c' k0 k1 k2 oD oM oP aD aM aP s0 sPost d m p) {k : Pubkey} {a : ChainAcct}
    (hk : c.accts k = some a) :
    (k = k0 ∧ a = oD) ∨ (k = k1 ∧ a = oM) ∨ (k = k2 ∧ a = oP) ∨ (k ≠ k0 ∧ k ≠ k1 ∧ k ≠ k2) :=
  if e0 : k = k0 then Or.inl ⟨e0, Option.some.inj (hk.symm.trans (e0 ▸ E.hoD))⟩
  else if e1 : k = k1 then Or.inr (Or.inl ⟨e1, Option.some.inj (hk.symm.trans (e1 ▸ E.hoM))⟩)
  else if e2 : k = k2 then Or.inr (Or.inr (Or.inl ⟨e2, Option.some.inj (hk.symm.trans (e2 ▸ E.hoP))⟩))
  else Or.inr (Or.inr (Or.inr ⟨e0, e1, e2⟩))

section Conj
variable (w : TypedWorld) {c c' : Chain} {k0 k1 k2 : Pubkey} {oD oM oP aD aM aP : ChainAcct}
  {s0 sPost : SvmState} {d m p : Ptr}
  (E : Env w.progId c c' k0 k1 k2 oD oM oP aD aM aP s0 sPost d m p)

theorem uPred_old (hInv : Inv w c) : ∀ k a, c.accts k = some a → UPred w k a :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, _, hMk, hPf⟩ := hInv
  fun k a hk => ⟨fun ⟨h1, h2⟩ => hMk k a hk h1 h2, fun ⟨h1, h2⟩ => hPf k a hk h1 h2⟩

include E
theorem caseA_pre (hInv : Inv w c) (hA : k0 = w.dexKey) :
    MktGlobalInv (Market.read s0 m) ∧ DexBucketsConserved (Dex.read s0 d) ∧ GSum s0 p := by
  obtain ⟨dA, -, hdA, -, -, hBk, -, -, -, -, -, -, hMk, hPf⟩ := hInv
  obtain rfl : dA = oD := Option.some.inj (hdA.symm.trans (hA ▸ E.hoD))
  exact ⟨E.oldM ▸ hMk k1 oM E.hoM E.preM (by rw [E.oldM, E.mdex, hA]), E.oldD ▸ hBk,
    dmp_gsum_of_pflMmExact E.oldP E.oldLeg (hPf k2 oP E.hoP E.preP (by rw [E.oldP, E.pdex, hA]))⟩

theorem dexOut (hInv : Inv w c) (hK : MktGlobalInv (Market.read s0 m) → DexBucketsConserved (Dex.read s0 d) →
    KeepsInv (Dex.read s0 d) (Market.read s0 m) (Dex.read sPost d) (Market.read sPost m))
    {dA : ChainAcct} (hdA : c.accts w.dexKey = some dA) (hDexA : IsDexAcct w.progId dA)
    (hcons : DexBucketsConserved (dexOf dA)) :
    ∃ dA', c'.accts w.dexKey = some dA' ∧ IsDexAcct w.progId dA' ∧ (dexOf dA').quoteMint = (dexOf dA).quoteMint ∧
      (dexOf dA').vaultPda = (dexOf dA).vaultPda ∧ (dexOf dA').vaultBalance = (dexOf dA).vaultBalance ∧
      DexBucketsConserved (dexOf dA') := by
  by_cases hA : k0 = w.dexKey
  · obtain ⟨hM0, hC0, -⟩ := caseA_pre w E hInv hA
    obtain rfl : dA = oD := Option.some.inj (hdA.symm.trans (hA ▸ E.hoD))
    obtain ⟨-, -, hq, hv, hb, hc⟩ := hK hM0 hC0
    rw [← E.oldD, ← E.rdD] at hq hv hb
    exact ⟨aD, hA ▸ E.cD, E.postD, hq, hv, hb, E.rdD ▸ hc⟩
  · obtain ⟨h1, h2⟩ := dexKey_ne w E hdA hDexA
    exact ⟨dA, E.untouched _ _ (Ne.symm hA) h1 h2 hdA, hDexA, rfl, rfl, rfl, hcons⟩

theorem vault_kept {vA : ChainAcct} (hvA : c.accts w.vaultKey = some vA)
    (hvI : vA.isCollateralTokenFor splToken2022ProgId) : c'.accts w.vaultKey = some vA :=
  have distinct {k : Pubkey} {a : ChainAcct} {sz : Nat} (old : c.accts k = some a) (len : a.data.size = sz)
      (ne : sz ≠ 165) : w.vaultKey ≠ k := fun hk =>
    ne (len.symm.trans (congrArg (·.data.size) (Option.some.inj ((hk ▸ old).symm.trans hvA)) |>.trans
      ((isCollateralTokenFor_2022_iff vA).mp hvI).2.1))
  E.untouched _ _ (distinct E.hoD E.preD.2.1 (by decide)) (distinct E.hoM E.preM.2.1 (by decide))
    (distinct E.hoP E.preP.2.1 (portfolioLayout_totalSize ▸ by decide)) hvA

theorem frozen_out (hInv : Inv w c) (hK : MktGlobalInv (Market.read s0 m) → DexBucketsConserved (Dex.read s0 d) →
    KeepsInv (Dex.read s0 d) (Market.read s0 m) (Dex.read sPost d) (Market.read sPost m)) :
    AuthFrozen w.progId w.dexKey c c' := by
  obtain ⟨dA0, -, hdA0, -, -, hBk, -⟩ := id hInv
  refine ⟨fun dA hdA hDex => by
      obtain ⟨dA', h1, h2, h3, h4, -, -⟩ :=
        dexOut w E hInv hK hdA hDex (Option.some.inj (hdA0.symm.trans hdA) ▸ hBk)
      exact ⟨dA', h1, h2, h3, h4⟩, fun k a hk hM hd => ?_, fun k a hk hR => ?_⟩
  · rcases env_cases E hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨e0, e1, e2⟩
    · exact absurd (E.preD.2.1.symm.trans hM.2.1) sz_dm
    · obtain ⟨hM0, hC0, -⟩ := caseA_pre w E hInv (by rwa [E.oldM, E.mdex] at hd)
      exact ⟨aM, E.cM, Or.inl ⟨E.postM.1, E.postM.2.trans hd, E.rdM ▸ E.oldM ▸ (hK hM0 hC0).2.1⟩⟩
    · exact absurd (hM.2.1.symm.trans E.preP.2.1) sz_mp
    · exact ⟨a, E.untouched k a e0 e1 e2 hk, Or.inl ⟨hM, hd, rfl⟩⟩
  · rcases env_cases E hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨e0, e1, e2⟩
    · exact absurd (E.preD.2.2.symm.trans hR.2.2) magic_ne_closed.1
    · exact absurd (E.preM.2.2.symm.trans hR.2.2) magic_ne_closed.2.1
    · exact absurd (E.preP.2.2.symm.trans hR.2.2) magic_ne_closed.2.2
    · exact ⟨a, E.untouched k a e0 e1 e2 hk, hR⟩

end Conj

theorem dmp_stepFacts (w : TypedWorld) {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hCpi : VerifyCpiHandler) (hInv : Inv w c) (u : DMPCtx c metas signers ix w.progId) {sPost : SvmState}
    (hCert : TxCert (serializeTxWithCpi c metas signers ix w.progId hCpi) sPost
      (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2)) :
    Inv w (commitTx c metas signers sPost) ∧ w.Frozen c (commitTx c metas signers sPost) := by
  obtain ⟨hFoot, hId, hK, hG⟩ := hCert
  have hFrame : MemStackOr (serializeTxWithCpi c metas signers ix w.progId hCpi) sPost
      (u.b.inDirtyDataSlots [0, 1, 2]) := hFoot.weaken fun _ => dmp_foot_dirty u
  have hs0 := serializeTxWithCpi_mem c metas signers ix w.progId hCpi
  let post := commitTx c metas signers sPost
  let wire : ChainWireEnv c w.progId (fun _ _ => .ok () sPost) metas signers ix 3 post := ⟨u.b, sPost, rfl, rfl⟩
  have effect : CommitEffect wire [0, 1, 2] := ⟨fun x clean => (hFrame x clean).trans (congrFun hs0 x)⟩
  have hDx := commit_mem_to_acct wire effect (u.hnd 0) (Or.inl u.wD)
  have hMx := commit_mem_to_acct wire effect (u.hnd 1) (Or.inl u.wM)
  have eD := dmp_acct_eq u.b u.hD
  have eM := dmp_acct_eq u.b u.hM
  have eP := dmp_acct_eq u.b u.hP
  have rP' := (readback_of_header ⟨u.hnd 2, u.wP⟩ (u.b.hdr_unchanged_of_inDirtyDataSlots effect.frame (u.hnd 2))).1
  obtain ⟨rP, rL⟩ := rP'.readArray portfolioLayout (by
    rw [portfolioLayout_totalSize]
    exact Nat.le_of_eq (eP ▸ u.szP.symm))
  have hag : DataAgrees (serializeTxWithCpi c metas signers ix w.progId hCpi) (u.b.dataPtr 2) u.oP :=
    fun off h => (u.agP off h).trans (congrFun hs0 _).symm
  have hUnt : ∀ k a, k ≠ u.b.key 0 → k ≠ u.b.key 1 → k ≠ u.b.key 2 → c.accts k = some a →
      post.accts k = some a := fun k a h0 h1 h2 hk => by
    have clean : CleanKey u.b [0, 1, 2] k := CleanKey.of_key_ne fun i mem eq => by
      rcases (by simpa using mem : i.val = 0 ∨ i.val = 1 ∨ i.val = 2) with h | h | h
      · exact h0 (eq.symm.trans (congrArg u.b.key (Fin.ext h)))
      · exact h1 (eq.symm.trans (congrArg u.b.key (Fin.ext h)))
      · exact h2 (eq.symm.trans (congrArg u.b.key (Fin.ext h)))
    have same : post.accts k = c.accts k := by svm_commit_wire with wire
    exact same.trans hk
  have E : Env w.progId c post (u.b.key 0) (u.b.key 1) (u.b.key 2) u.oD u.oM u.oP
      (post.acctOrEmpty (u.b.key 0)) (post.acctOrEmpty (u.b.key 1)) (post.acctOrEmpty (u.b.key 2))
      (serializeTxWithCpi c metas signers ix w.progId hCpi) sPost (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) :=
    ⟨u.hD, u.hM, u.hP, ⟨u.ownD, u.szD, u.magD⟩, ⟨u.ownM, u.szM, u.magM⟩,
      ⟨u.ownP, portfolioLayout_totalSize ▸ u.szP, u.magP⟩,
      commit_lookup wire (u.hnd 0) u.wD, commit_lookup wire (u.hnd 1) u.wM, rP'.lookup,
      hDx.owner_eq.trans (eD ▸ u.ownD), hMx.owner_eq.trans (eM ▸ u.ownM), rP'.owner_eq.trans (eP ▸ u.ownP),
      hDx.data_size_eq.trans (eD ▸ u.szD), hMx.data_size_eq.trans (eM ▸ u.szM), rP'.data_size_eq.trans (eP ▸ u.szP),
      hDx.struct (svm_codec Dex) (Nat.le_of_eq (eD ▸ u.szD.symm)),
      hMx.struct (svm_codec Market) (Nat.le_of_eq (eM ▸ u.szM.symm)), rP,
      u.rdD.trans (dmp_dex_mem hs0 _).symm, u.rdM.trans (dmp_mkt_mem hs0 _).symm,
      AbstractKernelInvPfl.chain_hdr_eq_read u.pf.vp hag,
      (congrArg Market.dex (dmp_mkt_mem hs0 _)).trans u.mktDex,
      (congrArg PortfolioHeader.dex (dmp_hdr_mem hs0 _)).trans u.pflDex,
      fun _ hj => AbstractKernelInvPfl.chain_leg_eq_read u.pf.vp hag hj, rL, hId, u.kDM, u.kDP, u.kMP, hUnt⟩
  obtain ⟨pD, pM, pP⟩ := uPred_post w E fun hA =>
    let ⟨hM0, hC0, hG0⟩ := caseA_pre w E hInv hA
    ⟨(hK hM0 hC0).1, hG hG0⟩
  have hU : ∀ k a', post.accts k = some a' → UPred w k a' :=
    AbstractTradeWire3.commitTx_preserves_pred_of_dirtySlots u.b (UPred w) (fun _ _ _ h => h) (uPred_empty w)
      (uPred_old w hInv) (fun x hx => hFrame x (fun h => hx (h.imp_right u.b.inDirtyDataSlots_sub_inDirtySlots)))
      fun ⟨k, hk⟩ _ _ a hc => by
        rcases k with _ | _ | _ | k
        · exact Option.some.inj (E.cD.symm.trans hc) ▸ pD
        · exact Option.some.inj (E.cM.symm.trans hc) ▸ pM
        · exact Option.some.inj (E.cP.symm.trans hc) ▸ pP
        · omega
  obtain ⟨dA, vA, hdA, hDexA, hVk, hBk, hvA, hvI, hvM, hvO, hvDel, hvBal, -, -⟩ := id hInv
  obtain ⟨dA', hc1, hIs, hq, hv, hb, hcons'⟩ := dexOut w E hInv hK hdA hDexA hBk
  exact ⟨⟨dA', vA, hc1, hIs, hv.trans hVk, hcons', vault_kept w E hvA hvI, hvI, hvM.trans hq.symm, hvO, hvDel,
    hb ▸ hvBal, fun k a hk h1 h2 => (hU k a hk).1 ⟨h1, h2⟩, fun k a hk h1 h2 => (hU k a hk).2 ⟨h1, h2⟩⟩,
    frozen_out w E hInv hK⟩

/-- The three-slot DMP handlers reuse their existing executed Core certificates. -/
theorem core {w : TypedWorld} {c : AccountDb} {o : LiveOp}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (covered : o ∈ [.refreshLeg, .clearDeadLeg, .claimResolved])
    (bounds : AgaveTxBounds c metas signers ix)
    (run : o.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () post)
    (inv : Inv w c) :
    Inv w (commitTx c metas signers post) ∧ w.Frozen c (commitTx c metas signers post) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at covered
  rcases covered with rfl | rfl | rfl
  · obtain ⟨u, cert⟩ := handleRefreshLeg_cert w bounds run
    exact dmp_stepFacts w hCpi inv u cert
  · obtain ⟨u, _, _, _, _, cert⟩ := handleClearDeadLeg_core_spec w bounds run
    exact dmp_stepFacts w hCpi inv u cert
  · obtain ⟨u, cert⟩ := handleClaimResolved_cert w bounds run
    exact dmp_stepFacts w hCpi inv u cert

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractToken2022Dmp."
end Percolator.Verify.AbstractToken2022Dmp
