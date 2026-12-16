import Percolator.Verify.TypedCoreMarketIdKernels

/-!
Account-data framing for initialized foreign accounts (`owner ∉ {progId, splToken, splToken2022}`,
non-empty, non-zero magic) and `Market.marketId` preservation on live markets across all
7 Vault Core LiveOps (`depositCollateral`, `withdrawCollateral`, `depositInsurance`,
`withdrawInsurance`, `claimReward`, `depositBuffer`, `withdrawBuffer`).
-/
namespace Percolator.Verify.AbstractCoreLiveFrameVault

open LeanSVM LeanSVM.Verify LeanSVM.Verify.AgaveAuto Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractVaultSpecs Percolator.Verify.AbstractToken2022VaultCpi
  Percolator.Verify.AbstractInsuranceSpecs

/-- Unified framing conclusion for a Core handler run: foreign initialized accounts retain
their `owner` and `data`, and every live market retains its `marketId`. -/
def CoreOpFrames (pid : Pubkey) (c c' : AccountDb) : Prop :=
  (∀ k a, c.accts k = some a → a.owner ≠ pid → a.owner ≠ splTokenProgId →
    a.owner ≠ splToken2022ProgId → 0 < a.data.size → byteArrayReadU32 a.data 0 ≠ 0 →
    ∃ a', c'.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data) ∧
  (∀ k m1 m2, c.accts k = some m1 → c'.accts k = some m2 →
    isLiveMktAcct pid m1 → isLiveMktAcct pid m2 →
    byteArrayReadU64 m2.data MktOff.marketId.toNat =
      byteArrayReadU64 m1.data MktOff.marketId.toNat)

theorem mid_eq_of_data {m1 m2 : ChainAcct} (h : m2.data = m1.data) :
    byteArrayReadU64 m2.data MktOff.marketId.toNat =
      byteArrayReadU64 m1.data MktOff.marketId.toNat :=
  congrArg (fun d => byteArrayReadU64 d MktOff.marketId.toNat) h

theorem frames_of_dirty_owned {pid : Pubkey} {c c' : AccountDb} {D : Pubkey → Prop}
    (hFr : TypedSimpleWire.AccountFrame c c' D)
    (hOwn : ∀ k, D k → ∀ a, c.accts k = some a → a.owner = pid)
    (hMid : ∀ k, D k → ∀ m1 m2, c.accts k = some m1 → c'.accts k = some m2 →
      isLiveMktAcct pid m1 → isLiveMktAcct pid m2 →
      byteArrayReadU64 m2.data MktOff.marketId.toNat =
        byteArrayReadU64 m1.data MktOff.marketId.toNat) :
    CoreOpFrames pid c c' := by
  refine ⟨fun k a ha ho _ _ _ _ => hFr.present k a (fun hd => ho (hOwn k hd a ha)) ha,
    fun k m1 m2 h1 h2 l1 l2 => ?_⟩
  by_cases hd : D k
  · exact hMid k hd m1 m2 h1 h2 l1 l2
  · obtain ⟨a', ha', -, hdata⟩ := hFr.present k m1 hd h1
    cases Option.some.inj (h2.symm.trans ha')
    exact mid_eq_of_data hdata

variable {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {b : Slots c metas sg ix pid} {src dst mint : Fin 7} {amt : UInt64} {du : Dex → Dex} {hCpi : VerifyCpiHandler}
  {post : SvmState}

private theorem postGen_frames {α : Type} {codec : TypedStructCodec α} {sz : UInt64} {mag : UInt32}
    {au : α → α} (hNe22 : pid ≠ splToken2022ProgId)
    (pre : PreGen codec b sz mag) (pg : PostGen codec b src dst mint amt du au hCpi post)
    (hMid1 : ∀ m1 m2, c.accts (b.key 1) = some m1 →
      (commitTx c metas sg post).accts (b.key 1) = some m2 →
      isLiveMktAcct pid m1 → isLiveMktAcct pid m2 →
      byteArrayReadU64 m2.data MktOff.marketId.toNat =
        byteArrayReadU64 m1.data MktOff.marketId.toNat) :
    CoreOpFrames pid c (commitTx c metas sg post) := by
  have keep (k : Pubkey) (a : ChainAcct) (ha : c.accts k = some a)
      (h0 : k ≠ b.key 0) (h1 : k ≠ b.key 1) (hN22 : a.owner ≠ splToken2022ProgId)
      (hNSpl : a.owner ≠ splTokenProgId ∨ a.data.size ≠ 165) :
      ∃ a', (commitTx c metas sg post).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data := by
    have tok {i : Fin 7} (hi : i = src ∨ i = dst) (e : k = b.key i) (hS : b.key 6 = splTokenProgId →
        (b.acct i).owner = splTokenProgId ∧ (b.acct i).data.size = 165) :
        ∃ a', (commitTx c metas sg post).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data := by
      subst e
      have hEq : b.acct i = a := acctOrEmpty_eq_of_lookup ha
      rcases pg.tokProg with hTok | h22
      · exact hNSpl.elim (absurd (hEq ▸ (hS hTok).1)) (absurd (hEq ▸ (hS hTok).2))
      · exact (pg.tok22Keep h22 i hi fun he => hN22 ((congrArg ChainAcct.owner hEq).symm.trans he)).1 a ha
    by_cases hs : k = b.key src
    · exact tok (.inl rfl) hs fun h => ⟨(pg.spl h).srcOwner, (pg.spl h).srcSize⟩
    · by_cases hd : k = b.key dst
      · exact tok (.inr rfl) hd fun h => ⟨(pg.spl h).dstOwner, (pg.spl h).dstSize⟩
      · exact pg.others k a h0 h1 hs hd ha
  refine ⟨fun k a ha ho hNSpl hN22 _ _ => ?_, fun k m1 m2 h1 h2 l1 l2 => ?_⟩
  · exact keep k a ha (fun e => ho (acctOrEmpty_eq_of_lookup (e ▸ ha) ▸ pre.dexOwner))
      (fun e => ho (acctOrEmpty_eq_of_lookup (e ▸ ha) ▸ pre.stOwner)) hN22 (Or.inl hNSpl)
  · by_cases e1 : k = b.key 1
    · exact hMid1 m1 m2 (e1 ▸ h1) (e1 ▸ h2) l1 l2
    · have h0 : k ≠ b.key 0 := fun e => absurd (l1.2.1.symm.trans
        ((show b.acct 0 = m1 from acctOrEmpty_eq_of_lookup (e ▸ h1)) ▸ pre.dexSize)) (by decide)
      obtain ⟨a', ha', -, hdata⟩ := keep k m1 h1 h0 e1 (l1.1 ▸ hNe22) (Or.inr (l1.2.1 ▸ by decide))
      cases Option.some.inj (h2.symm.trans ha')
      exact mid_eq_of_data hdata

private theorem postGen_mkt_frames {mu : Market → Market} (hNe22 : pid ≠ splToken2022ProgId)
    (pre : PreGen (svm_codec Market) b Market.size MAGIC_MARKET)
    (pg : PostGen (svm_codec Market) b src dst mint amt du mu hCpi post)
    (hMu : ∀ m, (mu m).marketId = m.marketId) :
    CoreOpFrames pid c (commitTx c metas sg post) :=
  postGen_frames hNe22 pre pg fun m1 m2 h1 h2 _ _ => by
    obtain ⟨a', ha', -, -, hR⟩ := pg.stateCommit
    cases Option.some.inj (h2.symm.trans ha')
    exact (congrArg Market.marketId hR).trans ((hMu _).trans (congrArg (fun a : ChainAcct =>
      (Market.readBytes a.data).marketId) (acctOrEmpty_eq_of_lookup h1)))

private theorem postGen_pfl_frames {pu : PortfolioHeader → PortfolioHeader} (hNe22 : pid ≠ splToken2022ProgId)
    (pre : PreGen (svm_codec PortfolioHeader) b portfolioLayout.totalSize MAGIC_PORTFOLIO)
    (pg : PostGen (svm_codec PortfolioHeader) b src dst mint amt du pu hCpi post) :
    CoreOpFrames pid c (commitTx c metas sg post) :=
  postGen_frames hNe22 pre pg fun m1 _ h1 _ l1 _ => by
    exact absurd (l1.2.1.symm.trans ((show b.acct 1 = m1 from acctOrEmpty_eq_of_lookup h1) ▸ pre.stSize)) (by decide)

/-- All 7 Vault Core LiveOps satisfy `CoreOpFrames`. -/
theorem vaultOps_coreOpFrames (op : LiveOp)
    (hScope : op ∈ [.depositCollateral, .withdrawCollateral, .depositInsurance,
      .withdrawInsurance, .claimReward, .depositBuffer, .withdrawBuffer])
    (hB : AgaveTxBounds c metas sg ix) (hPol : CpiPolicyAgave pid hCpi)
    (hNe22 : pid ≠ splToken2022ProgId)
    (hRun : op.handler ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    CoreOpFrames pid c (commitTx c metas sg post) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hScope
  rcases hScope with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨b, -, -, -, -, pre, ⟨pg, -⟩, -⟩ := handleDepositCollateral_complete hB hPol hNe22 hRun
    exact postGen_pfl_frames hNe22 pre pg
  · obtain ⟨b, -, -, -, -, -, pre, ⟨pg, -⟩, -⟩ := handleWithdrawCollateral_complete hB hPol hNe22 hRun
    exact postGen_pfl_frames hNe22 pre pg
  · obtain ⟨b, -, -, -, -, -, pre, pg, -⟩ := handleDepositInsurance_gen_noWrap hB hPol hNe22 hRun
    exact postGen_mkt_frames hNe22 pre pg fun _ => rfl
  · obtain ⟨b, -, -, -, -, -, -, -, -, pre, pg⟩ := handleWithdrawInsurance_gen hB hPol hNe22 hRun
    exact postGen_mkt_frames hNe22 pre pg fun _ => rfl
  · obtain ⟨b, -, -, -, -, -, -, -, -, pre, ⟨pg, -⟩⟩ := handleClaimReward_complete hB hPol hNe22 hRun
    exact postGen_mkt_frames hNe22 pre pg fun _ => rfl
  · obtain ⟨b, -, -, -, -, -, pre, pg, -⟩ := handleDepositBuffer_gen_noWrap hB hPol hNe22 hRun
    exact postGen_mkt_frames hNe22 pre pg fun _ => rfl
  · obtain ⟨b, -, -, -, -, -, -, -, -, pre, pg⟩ := handleWithdrawBuffer_gen hB hPol hNe22 hRun
    exact postGen_mkt_frames hNe22 pre pg fun _ => rfl


end Percolator.Verify.AbstractCoreLiveFrameVault

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreLiveFrameVault."
