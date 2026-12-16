import Percolator.Verify.AbstractMarketSumsTransportSums
namespace Percolator.Verify.AbstractMarketSumsTransport
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open TypedChainSums.Transport Classical TypedSimpleSpecs TypedVaultSpecs AgaveAuto TxCommitFrame TypedSimpleWire
open Core.SimpleOps Percolator.TypedAccounts PeelFrameAuto WireAuto.CpiBufAuto SymExec SvmPeel FrameAuto
variable {w : TypedWorld} {c post : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler}
export TypedChainSums.Transport (span_dirty)
theorem vault_frame {α : Type} {codec : TypedStructCodec α}
    {b : TxSlotBundle c metas signers ix w.progId 7} {src dst mint amount du su sz magic}
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (pre : PreGen codec b sz magic) (out : PostGen codec b src dst mint amount du su hCpi sPost) :
    ∀ k, k ≠ b.key 1 → KeyPres w.progId w.dexKey c (commitTx c metas signers sPost) k := by
  intro k ne
  by_cases h0 : k = b.key 0
  · subst k
    obtain ⟨a, ha, _, hs, _⟩ := out.dexCommit
    exact sized pre.dexPresent ha pre.dexSize (hs.trans pre.dexSize) (by decide)
  have tokSlotPres (i : Fin 7) (hi : i = src ∨ i = dst) :
      KeyPres w.progId w.dexKey c (commitTx c metas signers sPost) (b.key i) := by
    rcases out.tokProg with hTok1 | hTok22
    · let spl := out.spl hTok1
      rcases hi with rfl | rfl
      · obtain ⟨a, ha, _, sz, _⟩ := spl.srcCommit
        exact sized (token_slot_present spl.srcSize) ha spl.srcSize sz (by decide)
      · obtain ⟨a, ha, _, sz, _⟩ := spl.dstCommit
        exact sized (token_slot_present spl.dstSize) ha spl.dstSize sz (by decide)
    · by_cases hOwn : (b.acct i).owner = splToken2022ProgId
      · refine nonlive_key (fun a ha hm => ?_) (fun a' ha' hm => ?_)
        · have e : a.owner = splToken2022ProgId := (congrArg (·.owner) (acctOrEmpty_eq_of_lookup ha)).symm.trans hOwn
          exact w.hProgNe2022 (hm.1.symm.trans e)
        · exact out.tok22NoEsc hTok22 h22 i hi hOwn a' ha' hm.1
      · obtain ⟨hKeep, hKeepN⟩ := out.tok22Keep hTok22 i hi hOwn
        exact framed (D := fun x => x ≠ b.key i) ⟨fun _ a hn ha => by
          simp only [ne_eq, Decidable.not_not] at hn
          subst hn
          exact hKeep a ha,
          fun _ hn hNone a' ha' => by
            simp only [ne_eq, Decidable.not_not] at hn
            subst hn
            exact hKeepN hNone a' ha'⟩ (by simp)
  by_cases hs : k = b.key src
  · subst k
    exact tokSlotPres src (.inl rfl)
  by_cases hd : k = b.key dst
  · subst k
    exact tokSlotPres dst (.inr rfl)
  apply framed (D := fun k => k = b.key 0 ∨ k = b.key 1 ∨ k = b.key src ∨ k = b.key dst)
  · exact ⟨fun k a hn hp => by
      obtain ⟨a', ha, ho, hd⟩ := out.others k a (fun h => hn (.inl h))
        (fun h => hn (.inr (.inl h))) (fun h => hn (.inr (.inr (.inl h))))
        (fun h => hn (.inr (.inr (.inr h)))) hp
      exact ⟨a', ha, ho, hd⟩,
      fun k hn => out.othersNone k (fun h => hn (.inl h)) (fun h => hn (.inr (.inl h)))
        (fun h => hn (.inr (.inr (.inl h)))) (fun h => hn (.inr (.inr (.inr h))))⟩
  · simp only [h0, ne, hs, hd, or_self, not_false_eq_true]
theorem vault_capital {α : Type} {codec : TypedStructCodec α}
    {b : TxSlotBundle c metas signers ix w.progId 7} {src dst mint amount du su sz magic}
    (inv : w.Inv c) (pre : PreGen codec b sz magic)
    (out : PostGen codec b src dst mint amount du su hCpi sPost)
    (different : sz.toNat ≠ Dex.size.toNat)
    (same : ∀ d, dexMarketCredit (du d) = dexMarketCredit d) :
    dexMarketCredit (dexOf ((commitTx c metas signers sPost).acctOrEmpty w.dexKey)) =
      dexMarketCredit (dexOf (c.acctOrEmpty w.dexKey)) := by
  obtain ⟨d, _, hd, live, _⟩ := inv
  have ne {i : Fin 7} {sz : Nat} (hs : (b.acct i).data.size = sz)
      (hne : sz ≠ Dex.size.toNat) : w.dexKey ≠ b.key i := by
    intro eq
    have read : b.acct i = d := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← eq, hd]
    exact hne (hs.symm.trans (read ▸ live.2.1))
  by_cases eq : w.dexKey = b.key 0
  · obtain ⟨a, ha, _, _, hr⟩ := out.dexCommit
    simp only [Chain.acctOrEmpty, eq, ha, pre.dexPresent, dexOf, hr, same]
  · rcases out.tokProg with hTok1 | hTok22
    · let spl := out.spl hTok1
      obtain ⟨a, ha, _, bytes⟩ := out.others _ _ eq (ne pre.stSize different)
        (ne spl.srcSize (by decide)) (ne spl.dstSize (by decide)) hd
      simp only [Chain.acctOrEmpty, ha, hd, dexOf, bytes]
    · by_cases hs : w.dexKey = b.key src
      · have not22 : (b.acct src).owner ≠ splToken2022ProgId := by
          have rd : b.acct src = d := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hs, hd]
          rw [rd, live.1]
          exact w.hProgNe2022
        obtain ⟨a, ha, _, bytes⟩ := (out.tok22Keep hTok22 src (.inl rfl) not22).1 d (hs ▸ hd)
        have hPre : c.acctOrEmpty w.dexKey = d := AgaveAuto.acctOrEmpty_eq_of_lookup hd
        have hPost : (commitTx c metas signers sPost).acctOrEmpty w.dexKey = a :=
          AgaveAuto.acctOrEmpty_eq_of_lookup (hs ▸ ha)
        simp only [hPost, hPre, dexOf, bytes]
      · by_cases hdst : w.dexKey = b.key dst
        · have not22 : (b.acct dst).owner ≠ splToken2022ProgId := by
            have rd : b.acct dst = d := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hdst, hd]
            rw [rd, live.1]
            exact w.hProgNe2022
          obtain ⟨a, ha, _, bytes⟩ := (out.tok22Keep hTok22 dst (.inr rfl) not22).1 d (hdst ▸ hd)
          have hPre : c.acctOrEmpty w.dexKey = d := AgaveAuto.acctOrEmpty_eq_of_lookup hd
          have hPost : (commitTx c metas signers sPost).acctOrEmpty w.dexKey = a :=
            AgaveAuto.acctOrEmpty_eq_of_lookup (hdst ▸ ha)
          simp only [hPost, hPre, dexOf, bytes]
        · obtain ⟨a, ha, _, bytes⟩ := out.others _ _ eq (ne pre.stSize different) hs hdst hd
          simp only [Chain.acctOrEmpty, ha, hd, dexOf, bytes]
theorem vault_market {b : TxSlotBundle c metas signers ix w.progId 7}
    {src dst mint amount du su}
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (inv : w.Inv c) (h : MarketSums w.progId c w.dexKey)
    (pre : PreGen (svm_codec Market) b Market.size MAGIC_MARKET)
    (out : PostGen (svm_codec Market) b src dst mint amount du su hCpi sPost)
    (link : (mktOf (b.acct 1)).dex = b.key 0)
    (fields : ∀ f, (su f).magic = f.magic ∧ (su f).dex = f.dex)
    (balance : w.dexKey = b.key 0 →
      dexMarketCredit (du (dexOf (b.acct 0))) + marketCredit (b.acct 1) =
        dexMarketCredit (dexOf (b.acct 0)) +
          ((su (mktOf (b.acct 1))).insurance.toNat + (su (mktOf (b.acct 1))).buffer.toNat +
            (su (mktOf (b.acct 1))).rewardAccrued.toNat)) :
    MarketSums w.progId (commitTx c metas signers sPost) w.dexKey := by
  obtain ⟨a, ha, ho, hs, hr⟩ := out.stateCommit
  change mktOf a = su (mktOf (b.acct 1)) at hr
  have oldLive : IsMktAcct w.progId (b.acct 1) := ⟨pre.stOwner, pre.stSize, pre.stMagic⟩
  have newLive : IsMktAcct w.progId a :=
    ⟨ho.trans pre.stOwner, hs.trans pre.stSize, (congrArg Market.magic hr).trans
      ((fields _).1.trans pre.stMagic)⟩
  have dexEq : (mktOf a).dex = (mktOf (b.acct 1)).dex :=
    (congrArg Market.dex hr).trans (fields _).2
  apply h.of_single_update (key := b.key 1)
  · intro k a hl
    by_cases eq : k = b.key 1
    · exact Or.inl eq
    · exact Or.inr ((vault_frame h22 pre out k eq).2 a hl)
  · exact fun k ne => (vault_frame h22 pre out k ne).1
  · rw [credit_lookup pre.stPresent, credit_lookup ha]
    simp only [oldLive, newLive, true_and, dexEq, link]
    by_cases eq : w.dexKey = b.key 0
    · obtain ⟨d, hd, _, _, read⟩ := out.dexCommit
      have cap := balance eq
      simp only [Chain.acctOrEmpty, eq, hd, pre.dexPresent, dexOf, read]
      simp only [ite_true, marketCredit, hr] at cap ⊢
      exact cap
    · have unchanged : dexMarketCredit (dexOf ((commitTx c metas signers sPost).acctOrEmpty w.dexKey)) =
          dexMarketCredit (dexOf (c.acctOrEmpty w.dexKey)) := by
        obtain ⟨d, _, hd, live, _⟩ := inv
        have ne {i : Fin 7} {sz : Nat} (hs : (b.acct i).data.size = sz)
            (hne : sz ≠ Dex.size.toNat) : w.dexKey ≠ b.key i := by
          intro he
          have rd : b.acct i = d := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← he, hd]
          exact hne (hs.symm.trans (rd ▸ live.2.1))
        rcases out.tokProg with hTok1 | hTok22
        · let spl := out.spl hTok1
          obtain ⟨a, ha, _, bytes⟩ := out.others _ _ eq (ne pre.stSize (by decide))
            (ne spl.srcSize (by decide)) (ne spl.dstSize (by decide)) hd
          simp only [Chain.acctOrEmpty, ha, hd, dexOf, bytes]
        · by_cases hs : w.dexKey = b.key src
          · have not22 : (b.acct src).owner ≠ splToken2022ProgId := by
              have rd : b.acct src = d := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hs, hd]
              rw [rd, live.1]
              exact w.hProgNe2022
            obtain ⟨a, ha, _, bytes⟩ := (out.tok22Keep hTok22 src (.inl rfl) not22).1 d (hs ▸ hd)
            have hPre : c.acctOrEmpty w.dexKey = d := AgaveAuto.acctOrEmpty_eq_of_lookup hd
            have hPost : (commitTx c metas signers sPost).acctOrEmpty w.dexKey = a :=
              AgaveAuto.acctOrEmpty_eq_of_lookup (hs ▸ ha)
            simp only [hPost, hPre, dexOf, bytes]
          · by_cases hdst : w.dexKey = b.key dst
            · have not22 : (b.acct dst).owner ≠ splToken2022ProgId := by
                have rd : b.acct dst = d := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hdst, hd]
                rw [rd, live.1]
                exact w.hProgNe2022
              obtain ⟨a, ha, _, bytes⟩ := (out.tok22Keep hTok22 dst (.inr rfl) not22).1 d (hdst ▸ hd)
              have hPre : c.acctOrEmpty w.dexKey = d := AgaveAuto.acctOrEmpty_eq_of_lookup hd
              have hPost : (commitTx c metas signers sPost).acctOrEmpty w.dexKey = a :=
                AgaveAuto.acctOrEmpty_eq_of_lookup (hdst ▸ ha)
              simp only [hPost, hPre, dexOf, bytes]
            · obtain ⟨a, ha, _, bytes⟩ := out.others _ _ eq (ne pre.stSize (by decide)) hs hdst hd
              simp only [Chain.acctOrEmpty, ha, hd, dexOf, bytes]
      simp only [Ne.symm eq, ite_false, Nat.add_zero, unchanged]
def mc (m : Market) : Nat := m.insurance.toNat + m.buffer.toNat + m.rewardAccrued.toNat
open Core.Kernels Core.Kernels.Specs in
theorem sweep_delta {d m p : Ptr} (pf : PFrame d m p) {s t : SvmState}
    (h : sweepResolvedDust d m s = .ok () t) :
    dexMarketCredit (Dex.read t d) + mc (Market.read s m) =
      dexMarketCredit (Dex.read s d) + mc (Market.read t m) := by
  let f := pf.leg (i := 0) (by decide)
  have c : Ctx s s d m p (legPtrAt p 0) (Dex.read s d) (Market.read s m)
      (PortfolioHeader.read s p) (Leg.read s (legPtrAt p 0)) := ⟨rfl, rfl, rfl, rfl, MemStackOr.refl _ _⟩
  unfold sweepResolvedDust at h
  ctx_peel h
  split at h
  · ctx_peel h
    generalize tailEq : (Market.get_status m >>= _) = tail at h
    have finish {st : SvmState} {DX : Dex} {MX : Market}
        (c : Ctx s st d m p (legPtrAt p 0) DX MX (PortfolioHeader.read s p) (Leg.read s (legPtrAt p 0)))
        (eq : dexMarketCredit DX + mc (Market.read s m) = dexMarketCredit (Dex.read s d) + mc MX)
        (h : tail st = .ok () t) :
        dexMarketCredit (Dex.read t d) + mc (Market.read s m) =
          dexMarketCredit (Dex.read s d) + mc (Market.read t m) := by
      rw [← tailEq] at h
      repeat' (first | ctx_peel_step h | split at h)
      all_goals
        fin
        rw [c.rd, c.rm]
        simp only [dexMarketCredit, mc] at eq ⊢
        dsimp only at *
        try simp (discharger := omega) only [MathAuto.toNat_add_eq, MathAuto.toNat_sub_eq, UInt64.toNat_zero]
        all_goals omega
    repeat' (first | ctx_peel_step h | split at h)
    all_goals
      apply finish c _ h
      simp only [dexMarketCredit, mc]
      try simp (discharger := omega) only [MathAuto.toNat_add_eq]
      all_goals omega
  · fin
    rw [c.rd, c.rm]
theorem one_pres {key : Pubkey} (inv : w.Inv c) (h : MarketSums w.progId c w.dexKey)
    (fr : CreditFrame c post (· = key)) (ne : w.dexKey ≠ key)
    (credit : marketCreditAt w.progId w.dexKey post key = marketCreditAt w.progId w.dexKey c key) :
    MarketSums w.progId post w.dexKey := by
  apply h.of_single_update (key := key)
  · intro k a hl
    by_cases eq : k = key
    · exact Or.inl eq
    · exact Or.inr ((framed fr eq).2 a hl)
  · exact fun k hn => (framed fr hn).1
  · obtain ⟨d, _, hd, _⟩ := inv
    obtain ⟨d', hd', _, bytes⟩ := fr.present _ _ ne hd
    simp only [Chain.acctOrEmpty, hd', hd, dexOf, bytes, credit]
theorem avoid_frame {W : Ptr → Prop} {D : Pubkey → Prop}
    (bounds : AgaveTxBounds c metas signers ix)
    (mem : MemStackOr (serializeTx c metas signers ix w.progId) sPost W)
    (avoid : SlotsAvoid c metas signers D W) : CreditFrame c (commitTx c metas signers sPost) D := by
  have fr := accountFrame_of_avoid bounds rfl mem avoid
  exact ⟨fun k a hn ha => by
    obtain ⟨a', ha', ho, hd, _⟩ := fr.present k a hn ha
    exact ⟨a', ha', ho, hd⟩, fr.absent⟩
end Percolator.Verify.AbstractMarketSumsTransport
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractMarketSumsTransport."
