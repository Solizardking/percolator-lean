import Percolator.Verify.TypedWindDownReachableAux
import Percolator.Verify.TypedMarketSumsTransport

/-!
# Genesis-Reachable Market-Book & Resolved-Pool Invariant Base (Issue #146)

Defines `MarketBookInv` combining `ResidualSum`, `AllMarketsResolvedInv`, and `MarketLegBookInv`
(exact per-market sums for `rawBasisLong`, `rawBasisShort`, `activeLegs`, and `totalPosPnl` over
both open legs and flat `posPnl > 0` claimants), plus clean genesis & external-tx preservation.
-/

namespace Percolator.Verify.TypedMarketBookBase

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open TypedMarketSumsTransport Classical

def residualCredit (a : ChainAcct) : Nat := (mktOf a).realizedPool.toNat

noncomputable def residualCreditAt (p d : Pubkey) : AccountDb → Pubkey → Nat :=
  accountCreditAt (fun a => IsMktAcct p a ∧ (mktOf a).dex = d) residualCredit

def ResidualSum (progId : Pubkey) (db : AccountDb) (dexKey : Pubkey) : Prop :=
  ∃ keys : List Pubkey, keys.Nodup ∧ (∀ k a, MarketAt progId dexKey db k a → k ∈ keys) ∧
    sumListMap (residualCreditAt progId dexKey db) keys = (dexOf (db.acctOrEmpty dexKey)).totalResidual.toNat

theorem ResidualSum.market_le_totalResidual {p d mk : Pubkey} {db : AccountDb} {m : ChainAcct}
    (h : ResidualSum p db d) (live : MarketAt p d db mk m) :
    (mktOf m).realizedPool.toNat ≤ (dexOf (db.acctOrEmpty d)).totalResidual.toNat := by
  obtain ⟨keys, _, cover, hs⟩ := h
  have le := sumListMap_mem_le (residualCreditAt p d db) keys (cover mk m live)
  rw [hs, residualCreditAt, accountCreditAt, live.1] at le
  simpa only [ite_eq_left live.2, residualCredit] using le

theorem ResidualSum.of_accts_eq {p d : Pubkey} {db post : AccountDb}
    (h : ResidualSum p db d) (eq : post.accts = db.accts) : ResidualSum p post d := by
  cases db
  cases eq
  exact h

private theorem ResidualSum.with_key {p d key : Pubkey} {db : AccountDb} (h : ResidualSum p db d) :
    ∃ keys : List Pubkey, keys.Nodup ∧ key ∈ keys ∧
      (∀ k a, MarketAt p d db k a → k ∈ keys) ∧
      sumListMap (residualCreditAt p d db) keys = (dexOf (db.acctOrEmpty d)).totalResidual.toNat := by
  obtain ⟨keys, nd, cover, hs⟩ := h
  by_cases mem : key ∈ keys
  · exact ⟨keys, nd, mem, cover, hs⟩
  · have zero : residualCreditAt p d db key = 0 := by
      unfold residualCreditAt accountCreditAt
      cases ha : db.accts key with
      | none => rfl
      | some a =>
        have no : ¬ (IsMktAcct p a ∧ (mktOf a).dex = d) := fun live => mem (cover key a ⟨ha, live⟩)
        simp [no]
    exact ⟨key :: keys, List.nodup_cons.mpr ⟨mem, nd⟩, by simp,
      fun k a live => List.mem_cons_of_mem _ (cover k a live), by simp [sumListMap, zero, hs]⟩

theorem ResidualSum.of_single_update {p d key : Pubkey} {db post : AccountDb}
    (h : ResidualSum p db d)
    (cover : ∀ k a, MarketAt p d post k a → k = key ∨ ∃ old, MarketAt p d db k old)
    (other : ∀ k, k ≠ key → residualCreditAt p d post k = residualCreditAt p d db k)
    (delta : (dexOf (post.acctOrEmpty d)).totalResidual.toNat + residualCreditAt p d db key =
      (dexOf (db.acctOrEmpty d)).totalResidual.toNat + residualCreditAt p d post key) :
    ResidualSum p post d := by
  obtain ⟨keys, nd, mem, hc, hs⟩ := ResidualSum.with_key (key := key) h
  have update := sumListMap_update_nodup (residualCreditAt p d db) keys key
    (residualCreditAt p d post key) nd mem
  have eq := sumListMap_congr (residualCreditAt p d post)
    (fun k => if k = key then residualCreditAt p d post key else residualCreditAt p d db k)
    keys fun k _ => by
      by_cases he : k = key
      · simp [he]
      · simp [he, other k he]
  refine ⟨keys, nd, fun k a live => ?_, ?_⟩
  · rcases cover k a live with he | ⟨old, hl⟩
    · exact he ▸ mem
    · exact hc k old hl
  · omega

theorem resCredit_lookup {p d k : Pubkey} {db : AccountDb} {a : ChainAcct}
    (ha : db.accts k = some a) : residualCreditAt p d db k =
      if IsMktAcct p a ∧ (mktOf a).dex = d then (mktOf a).realizedPool.toNat else 0 := by
  unfold residualCreditAt accountCreditAt residualCredit
  rw [ha]
  by_cases hl : IsMktAcct p a ∧ (mktOf a).dex = d
  · simp [hl]
  · simp [hl]

def ResolvedMktInv (M : Market) : Prop :=
  M.status = STATUS_RESOLVED →
    M.oiLong = 0 ∧ M.oiShort = 0 ∧ M.rawBasisLong = 0 ∧ M.rawBasisShort = 0 ∧ M.activeLegs = 0 ∧
    M.totalPosPnl.toNat * M.resolvedNum.toNat ≤ M.realizedPool.toNat * M.resolvedDen.toNat ∧
    M.totalPosPnl.toNat ≤ M.resolvedDen.toNat ∧
    (M.resolvedDen = 0 → M.totalPosPnl = 0)

def AllMarketsResolvedInv (prog dex : Pubkey) (db : AccountDb) : Prop :=
  ∀ k a, MarketAt prog dex db k a → ResolvedMktInv (mktOf a)

def LegWf (L : Leg) : Prop :=
  L.active ≠ 0 →
    ((L.side = SIDE_LONG ∨ L.side = SIDE_SHORT) ∧ 0 < L.rawBasis.toNat) ∨
    (L.side = SIDE_FLAT ∧ L.rawBasis = 0 ∧ L.lockedMm = 0 ∧ 0 < L.posPnl.toNat)

def HalfLegWf (L : Leg) : Prop :=
  L.active ≠ 0 →
    ((L.side = SIDE_LONG ∨ L.side = SIDE_SHORT) ∧ 0 < L.rawBasis.toNat) ∨
    (L.side = SIDE_FLAT ∧ L.rawBasis = 0 ∧ L.lockedMm = 0)

theorem LegWf.toHalf {L : Leg} (h : LegWf L) : HalfLegWf L := fun ha =>
  (h ha).elim Or.inl fun ⟨h1, h2, h3, _⟩ => Or.inr ⟨h1, h2, h3⟩

def PflDistinctMids (a : ChainAcct) : Prop :=
  ∀ i j : Nat, i < 8 → j < 8 →
    (legOf a i).active ≠ 0 → (legOf a j).active ≠ 0 →
    (legOf a i).marketId = (legOf a j).marketId → i = j

def slotLong (mk : Pubkey) (L : Leg) : Nat :=
  if L.active ≠ 0 ∧ L.market = mk ∧ L.side = SIDE_LONG then L.rawBasis.toNat else 0
def slotShort (mk : Pubkey) (L : Leg) : Nat :=
  if L.active ≠ 0 ∧ L.market = mk ∧ L.side = SIDE_SHORT then L.rawBasis.toNat else 0
def slotActive (mk : Pubkey) (L : Leg) : Nat :=
  if L.active ≠ 0 ∧ L.market = mk ∧ L.side ≠ SIDE_FLAT then 1 else 0
def slotPosPnl (mk : Pubkey) (L : Leg) : Nat :=
  if L.active ≠ 0 ∧ L.market = mk then L.posPnl.toNat else 0

def pflSlotSum (f : Leg → Nat) (a : ChainAcct) : Nat :=
  ((List.range 8).map fun j => f (legOf a j)).sum

def pflMktLong (mk : Pubkey) (a : ChainAcct) : Nat := pflSlotSum (slotLong mk) a
def pflMktShort (mk : Pubkey) (a : ChainAcct) : Nat := pflSlotSum (slotShort mk) a
def pflMktActive (mk : Pubkey) (a : ChainAcct) : Nat := pflSlotSum (slotActive mk) a
def pflMktPosPnl (mk : Pubkey) (a : ChainAcct) : Nat := pflSlotSum (slotPosPnl mk) a

noncomputable def pflMktLongAt (p d mk : Pubkey) : AccountDb → Pubkey → Nat :=
  accountCreditAt (fun a => IsPflAcct p a ∧ (pflOf a).dex = d) (pflMktLong mk)
noncomputable def pflMktShortAt (p d mk : Pubkey) : AccountDb → Pubkey → Nat :=
  accountCreditAt (fun a => IsPflAcct p a ∧ (pflOf a).dex = d) (pflMktShort mk)
noncomputable def pflMktActiveAt (p d mk : Pubkey) : AccountDb → Pubkey → Nat :=
  accountCreditAt (fun a => IsPflAcct p a ∧ (pflOf a).dex = d) (pflMktActive mk)
noncomputable def pflMktPosPnlAt (p d mk : Pubkey) : AccountDb → Pubkey → Nat :=
  accountCreditAt (fun a => IsPflAcct p a ∧ (pflOf a).dex = d) (pflMktPosPnl mk)

def MarketLegBookInv (prog dex : Pubkey) (db : AccountDb) : Prop :=
  ∃ pkeys : List Pubkey, pkeys.Nodup ∧
    (∀ pk p, PortfolioAt prog dex db pk p → pk ∈ pkeys) ∧
    (∀ mk1 mk2 m1 m2, MarketAt prog dex db mk1 m1 → MarketAt prog dex db mk2 m2 →
      (mktOf m1).marketId = (mktOf m2).marketId → mk1 = mk2) ∧
    (∀ pk p, PortfolioAt prog dex db pk p →
      (∀ j < 8, LegWf (legOf p j)) ∧
      PflDistinctMids p ∧
      (∀ j < 8, (legOf p j).active ≠ 0 →
        0 < (legOf p j).marketId.toNat ∧
        (legOf p j).marketId.toNat < (dexOf (db.acctOrEmpty dex)).nextMarketId.toNat ∧
        ∃ m, MarketAt prog dex db (legOf p j).market m)) ∧
    (∀ mk m, MarketAt prog dex db mk m →
      0 < (mktOf m).marketId.toNat ∧
      (mktOf m).marketId.toNat < (dexOf (db.acctOrEmpty dex)).nextMarketId.toNat ∧
      (∀ pk p, PortfolioAt prog dex db pk p → ∀ j < 8, (legOf p j).active ≠ 0 →
        ((legOf p j).market = mk ↔ (legOf p j).marketId = (mktOf m).marketId)) ∧
      sumListMap (pflMktLongAt prog dex mk db) pkeys = (mktOf m).rawBasisLong.toNat ∧
      sumListMap (pflMktShortAt prog dex mk db) pkeys = (mktOf m).rawBasisShort.toNat ∧
      sumListMap (pflMktActiveAt prog dex mk db) pkeys = (mktOf m).activeLegs.toNat ∧
      sumListMap (pflMktPosPnlAt prog dex mk db) pkeys = (mktOf m).totalPosPnl.toNat)

def MarketBookInv (prog dex : Pubkey) (db : AccountDb) : Prop :=
  ResidualSum prog db dex ∧ AllMarketsResolvedInv prog dex db ∧ MarketLegBookInv prog dex db

theorem MarketBookInv.of_accts_eq {p d : Pubkey} {db post : AccountDb}
    (h : MarketBookInv p d db) (eq : post.accts = db.accts) : MarketBookInv p d post := by
  cases db
  cases eq
  exact h

theorem MarketBookInv.of_initDex_genesis (w : TypedWorld)
    {c0 c1 : AccountDb} {signers : List Pubkey} {mintKey payer : Pubkey}
    (genesis : TypedGenesisReachable.CleanGenesis w c0 mintKey payer)
    (step : TypedGenesisReachable.InitDexStep w c0 signers mintKey payer c1) :
    MarketBookInv w.progId w.dexKey c1 := by
  have f := (TypedGenesisReachable.genesis_initDex_establishes_globalInv w genesis step).2
  refine ⟨⟨[], List.nodup_nil, fun k a h => (f.noMarket k a h.1 h.2.1).elim, by simp [sumListMap, f.residual]⟩,
    fun k a h => (f.noMarket k a h.1 h.2.1).elim,
    ⟨[], List.nodup_nil, fun k a h => (f.noPortfolio k a h.1 h.2.1).elim,
      fun k _ a _ h => (f.noMarket k a h.1 h.2.1).elim,
      fun k a h => (f.noPortfolio k a h.1 h.2.1).elim, fun k a h => (f.noMarket k a h.1 h.2.1).elim⟩⟩

private theorem accountCreditAt_ext {w : TypedWorld} {ext key : Pubkey} {db post : AccountDb}
    (hNe : ext ≠ w.progId)
    (hExt : AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners db post)
    {live : ChainAcct → Prop} {credit : ChainAcct → Nat}
    (hOwned : ∀ a, live a → a.owner = w.progId ∧ byteArrayReadU32 a.data 0 ≠ 0)
    (hLive : ∀ a lam, live { a with lamports := lam } ↔ live a)
    (hCredit : ∀ a lam, credit { a with lamports := lam } = credit a) :
    accountCreditAt live credit post key = accountCreditAt live credit db key := by
  by_cases hPre : ∃ a, db.accts key = some a ∧ live a
  · obtain ⟨a, ha, hl⟩ := hPre
    obtain ⟨lam, _, ha'⟩ := ProgramAgaveStep.externalTx_preserves_progOwned hNe hExt ha (hOwned a hl).1
    simp only [accountCreditAt, ha, ha', ite_eq_left hl, ite_eq_left ((hLive a lam).mpr hl), hCredit]
  · have eq0 (s : AccountDb) (h0 : ∀ a, s.accts key = some a → ¬ live a) : accountCreditAt live credit s key = 0 := by
      cases ha : s.accts key
      · simp [accountCreditAt, ha]
      · simp [accountCreditAt, ha, ite_eq_right (h0 _ ha)]
    rw [eq0 post fun a ha hl =>
        let ⟨a0, lam, ha0, _, eq⟩ := ext_backtrack hNe hExt ha (hOwned a hl).1 (hOwned a hl).2
        hPre ⟨a0, ha0, (hLive a0 lam).mp (eq ▸ hl)⟩,
      eq0 db fun a ha hl => hPre ⟨a, ha, hl⟩]

theorem MarketBookInv.of_external {w : TypedWorld} {ext : Pubkey} {db post : AccountDb}
    (h : MarketBookInv w.progId w.dexKey db) (inv : w.Inv db) (ne : ext ≠ w.progId)
    (step : AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners db post) :
    MarketBookInv w.progId w.dexKey post := by
  obtain ⟨⟨mkeys, mnd, mcov, msum⟩, hRes, ⟨pkeys, pnd, pcov, hMdm, hPfl, hMkt⟩⟩ := h
  obtain ⟨dex, _, hd, owned, _⟩ := inv
  obtain ⟨_, _, hd'⟩ := ProgramAgaveStep.externalTx_preserves_progOwned ne step hd owned.1
  have mOwn (a : ChainAcct) (ha : IsMktAcct w.progId a ∧ (mktOf a).dex = w.dexKey) :
      a.owner = w.progId ∧ byteArrayReadU32 a.data 0 ≠ 0 :=
    ⟨ha.1.1, fun e => absurd (ha.1.2.2.symm.trans e) (by decide)⟩
  have pOwn (a : ChainAcct) (ha : IsPflAcct w.progId a ∧ (pflOf a).dex = w.dexKey) :
      a.owner = w.progId ∧ byteArrayReadU32 a.data 0 ≠ 0 :=
    ⟨ha.1.1, fun e => absurd (ha.1.2.2.symm.trans e) (by decide)⟩
  have dexEq : dexOf (post.acctOrEmpty w.dexKey) = dexOf (db.acctOrEmpty w.dexKey) := by
    simp only [Chain.acctOrEmpty, hd', hd]
    rfl
  have mBack : ∀ k a, MarketAt w.progId w.dexKey post k a →
      ∃ old lam, MarketAt w.progId w.dexKey db k old ∧ a = { old with lamports := lam } := by
    intro k a ha
    obtain ⟨old, lam, ho, _, rfl⟩ := ext_backtrack ne step ha.1 (mOwn a ha.2).1 (mOwn a ha.2).2
    exact ⟨old, lam, ⟨ho, ha.2⟩, rfl⟩
  have pBack : ∀ k a, PortfolioAt w.progId w.dexKey post k a →
      ∃ old lam, PortfolioAt w.progId w.dexKey db k old ∧ a = { old with lamports := lam } := by
    intro k a ha
    obtain ⟨old, lam, ho, _, rfl⟩ := ext_backtrack ne step ha.1 (pOwn a ha.2).1 (pOwn a ha.2).2
    exact ⟨old, lam, ⟨ho, ha.2⟩, rfl⟩
  refine ⟨⟨mkeys, mnd, fun k a ha => (mBack k a ha).elim fun old h => h.elim fun _ h1 => mcov k old h1.1,
      dexEq ▸ msum ▸ sumListMap_congr _ _ mkeys fun _ _ =>
        accountCreditAt_ext ne step mOwn (fun _ _ => Iff.rfl) (fun _ _ => rfl)⟩,
    fun k a ha => by
      obtain ⟨old, _, ho, rfl⟩ := mBack k a ha
      exact hRes k old ho,
    ⟨pkeys, pnd, fun k a ha => (pBack k a ha).elim fun old h => h.elim fun _ h1 => pcov k old h1.1,
      fun mk1 mk2 m1 m2 h1 h2 heq => by
        obtain ⟨o1, _, ho1, rfl⟩ := mBack mk1 m1 h1
        obtain ⟨o2, _, ho2, rfl⟩ := mBack mk2 m2 h2
        exact hMdm mk1 mk2 o1 o2 ho1 ho2 heq,
      fun pk p hp => by
        obtain ⟨old, _, ho, rfl⟩ := pBack pk p hp
        obtain ⟨hwf, hdm, hbd⟩ := hPfl pk old ho
        refine ⟨hwf, hdm, fun j hj hact => ?_⟩
        obtain ⟨h1, h2, m, hm⟩ := hbd j hj hact
        obtain ⟨lam, _, hm'⟩ := ProgramAgaveStep.externalTx_preserves_progOwned ne step hm.1 hm.2.1.1
        exact ⟨h1, dexEq ▸ h2, { m with lamports := lam }, hm', hm.2⟩,
      fun mk m hm => by
        obtain ⟨old, _, ho, rfl⟩ := mBack mk m hm
        obtain ⟨h1, h2, hbi, hs1, hs2, hs3, hs4⟩ := hMkt mk old ho
        refine ⟨h1, dexEq ▸ h2, fun pk p hp j hj hact => ?_,
          hs1 ▸ sumListMap_congr _ _ pkeys fun _ _ =>
            accountCreditAt_ext ne step pOwn (fun _ _ => Iff.rfl) (fun _ _ => rfl),
          hs2 ▸ sumListMap_congr _ _ pkeys fun _ _ =>
            accountCreditAt_ext ne step pOwn (fun _ _ => Iff.rfl) (fun _ _ => rfl),
          hs3 ▸ sumListMap_congr _ _ pkeys fun _ _ =>
            accountCreditAt_ext ne step pOwn (fun _ _ => Iff.rfl) (fun _ _ => rfl),
          hs4 ▸ sumListMap_congr _ _ pkeys fun _ _ =>
            accountCreditAt_ext ne step pOwn (fun _ _ => Iff.rfl) (fun _ _ => rfl)⟩
        obtain ⟨pold, _, hpo, rfl⟩ := pBack pk p hp
        exact hbi pk pold hpo j hj hact⟩⟩

#print axioms ResidualSum.market_le_totalResidual
#print axioms MarketBookInv.of_initDex_genesis
#print axioms MarketBookInv.of_external

end Percolator.Verify.TypedMarketBookBase

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketBookBase."
