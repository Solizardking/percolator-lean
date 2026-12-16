import Percolator.Verify.AbstractWindDownBookTransport
import Percolator.Verify.AbstractPoolBucketTrace

/-! All 7 vault handlers and `initDex` preserve `MarketBookInv` and monotonic `nextMarketId`. -/

namespace Percolator.Verify.AbstractWindDownBookVault

open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums AbstractMarketSumsTransport Classical
  AbstractSimpleSpecs AbstractVaultSpecs AgaveAuto TxCommitFrame TypedSimpleWire AbstractWindDownBookBase
  AbstractWindDownBookTransport

variable {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler}

private theorem vault_other_bij {α : Type} {codec : TypedStructCodec α}
    {b : TxSlotBundle c metas signers ix w.progId 7} {src dst mint amount du su sz magic}
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (pre : PreGen codec b sz magic) (out : PostGen codec b src dst mint amount du su hCpi sPost)
    (k : Pubkey) (ne : k ≠ b.key 1) :
    MktBijAt w.progId w.dexKey c (commitTx c metas signers sPost) k ∧
    PflBijAt w.progId w.dexKey c (commitTx c metas signers sPost) k := by
  by_cases h0 : k = b.key 0
  · subst k
    obtain ⟨a, ha, _, hs, _⟩ := out.dexCommit
    exact ⟨mktBij_of_sized pre.dexPresent ha pre.dexSize (hs.trans pre.dexSize) (by decide),
      pflBij_of_sized pre.dexPresent ha pre.dexSize (hs.trans pre.dexSize) (by decide)⟩
  have tokPres (i : Fin 7) (hi : i = src ∨ i = dst) :
      MktBijAt w.progId w.dexKey c (commitTx c metas signers sPost) (b.key i) ∧
      PflBijAt w.progId w.dexKey c (commitTx c metas signers sPost) (b.key i) := by
    rcases out.tokProg with hTok1 | hTok22
    · let spl := out.spl hTok1
      rcases hi with rfl | rfl
      · obtain ⟨a, ha, _, sz', _⟩ := spl.srcCommit
        exact ⟨mktBij_of_sized (token_slot_present spl.srcSize) ha spl.srcSize sz' (by decide),
          pflBij_of_sized (token_slot_present spl.srcSize) ha spl.srcSize sz' (by decide)⟩
      · obtain ⟨a, ha, _, sz', _⟩ := spl.dstCommit
        exact ⟨mktBij_of_sized (token_slot_present spl.dstSize) ha spl.dstSize sz' (by decide),
          pflBij_of_sized (token_slot_present spl.dstSize) ha spl.dstSize sz' (by decide)⟩
    · by_cases hOwn : (b.acct i).owner = splToken2022ProgId
      · refine ⟨⟨fun a' ha' => absurd (out.tok22NoEsc hTok22 h22 i hi hOwn a' ha'.1 ha'.2.1.1) False.elim,
          fun old ho => ?_⟩,
          ⟨fun a' ha' => absurd (out.tok22NoEsc hTok22 h22 i hi hOwn a' ha'.1 ha'.2.1.1) False.elim,
          fun old ho => ?_⟩⟩
        all_goals
          have e : old.owner = splToken2022ProgId :=
            (congrArg (·.owner) (acctOrEmpty_eq_of_lookup ho.1)).symm.trans hOwn
          exact absurd (ho.2.1.1.symm.trans e) w.hProgNe2022
      · obtain ⟨hKeep, hKeepN⟩ := out.tok22Keep hTok22 i hi hOwn
        have fr : CreditFrame c (commitTx c metas signers sPost) (fun x => x ≠ b.key i) :=
          ⟨fun _ a hn ha => by
            cases not_not.mp hn
            exact hKeep a ha,
           fun _ hn hNone a' ha' => by
            cases not_not.mp hn
            exact hKeepN hNone a' ha'⟩
        exact ⟨mktBij_of_framed fr (by simp), pflBij_of_framed fr (by simp)⟩
  by_cases hs : k = b.key src
  · subst k
    exact tokPres src (.inl rfl)
  by_cases hd : k = b.key dst
  · subst k
    exact tokPres dst (.inr rfl)
  have fr : CreditFrame c (commitTx c metas signers sPost)
      (fun k => k = b.key 0 ∨ k = b.key 1 ∨ k = b.key src ∨ k = b.key dst) :=
    ⟨fun k a hn hp => out.others k a (fun h => hn (.inl h)) (fun h => hn (.inr (.inl h)))
        (fun h => hn (.inr (.inr (.inl h)))) (fun h => hn (.inr (.inr (.inr h)))) hp,
     fun k hn => out.othersNone k (fun h => hn (.inl h)) (fun h => hn (.inr (.inl h)))
        (fun h => hn (.inr (.inr (.inl h)))) (fun h => hn (.inr (.inr (.inr h))))⟩
  have hclean : ¬ (k = b.key 0 ∨ k = b.key 1 ∨ k = b.key src ∨ k = b.key dst) := by
    simp only [h0, ne, hs, hd, or_self, not_false_eq_true]
  exact ⟨mktBij_of_framed fr hclean, pflBij_of_framed fr hclean⟩

private theorem vault_dex_fields {α : Type} {codec : TypedStructCodec α}
    {b : TxSlotBundle c metas signers ix w.progId 7} {src dst mint amount du su sz magic}
    (inv : w.Inv c) (pre : PreGen codec b sz magic)
    (out : PostGen codec b src dst mint amount du su hCpi sPost)
    (different : sz.toNat ≠ Dex.size.toNat)
    (sameR : ∀ d, (du d).totalResidual = d.totalResidual)
    (sameN : ∀ d, (du d).nextMarketId = d.nextMarketId) :
    (dexOf ((commitTx c metas signers sPost).acctOrEmpty w.dexKey)).totalResidual =
      (dexOf (c.acctOrEmpty w.dexKey)).totalResidual ∧
    (dexOf (c.acctOrEmpty w.dexKey)).nextMarketId.toNat ≤
      (dexOf ((commitTx c metas signers sPost).acctOrEmpty w.dexKey)).nextMarketId.toNat := by
  obtain ⟨d, _, hd, live, _⟩ := inv
  have ne {i : Fin 7} {sz' : Nat} (hs : (b.acct i).data.size = sz')
      (hne : sz' ≠ Dex.size.toNat) : w.dexKey ≠ b.key i := fun eq => by
    have read : b.acct i = d := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← eq, hd]
    exact hne (hs.symm.trans (read ▸ live.2.1))
  by_cases eq : w.dexKey = b.key 0
  · obtain ⟨a, ha, _, _, hr⟩ := out.dexCommit
    have hD : dexOf a = du (dexOf (b.acct 0)) := hr
    have h1 : (commitTx c metas signers sPost).acctOrEmpty w.dexKey = a :=
      acctOrEmpty_eq_of_lookup (eq.symm ▸ ha)
    have h2 : c.acctOrEmpty w.dexKey = b.acct 0 :=
      acctOrEmpty_eq_of_lookup (eq.symm ▸ pre.dexPresent)
    rw [h1, h2, hD, sameR, sameN]
    exact ⟨rfl, Nat.le_refl _⟩
  · have hEq : dexOf ((commitTx c metas signers sPost).acctOrEmpty w.dexKey) = dexOf (c.acctOrEmpty w.dexKey) := by
      rcases out.tokProg with hTok1 | hTok22
      · let spl := out.spl hTok1
        obtain ⟨a, ha, _, bytes⟩ := out.others _ _ eq (ne pre.stSize different)
          (ne spl.srcSize (by decide)) (ne spl.dstSize (by decide)) hd
        simp only [Chain.acctOrEmpty, ha, hd, dexOf, bytes]
      · have t22 (i : Fin 7) (hi : i = src ∨ i = dst) (hEqI : w.dexKey = b.key i) :
            dexOf ((commitTx c metas signers sPost).acctOrEmpty w.dexKey) = dexOf (c.acctOrEmpty w.dexKey) := by
          have not22 : (b.acct i).owner ≠ splToken2022ProgId := by
            have rd : b.acct i = d := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hEqI, hd]
            rw [rd, live.1]
            exact w.hProgNe2022
          obtain ⟨a, ha, _, bytes⟩ := (out.tok22Keep hTok22 i hi not22).1 d (hEqI ▸ hd)
          rw [acctOrEmpty_eq_of_lookup (hEqI ▸ ha), acctOrEmpty_eq_of_lookup hd]
          simp only [dexOf, bytes]
        by_cases hs : w.dexKey = b.key src
        · exact t22 src (.inl rfl) hs
        · by_cases hdst : w.dexKey = b.key dst
          · exact t22 dst (.inr rfl) hdst
          · obtain ⟨a, ha, _, bytes⟩ := out.others _ _ eq (ne pre.stSize different) hs hdst hd
            simp only [Chain.acctOrEmpty, ha, hd, dexOf, bytes]
    rw [hEq]
    exact ⟨rfl, Nat.le_refl _⟩

/-- All seven vault handlers preserve `MarketBookInv` and `nextMarketId`. -/
theorem vault_preserves_marketBookInv {o : LiveOp}
    (scope : o ∈ [.depositCollateral, .withdrawCollateral, .depositInsurance, .withdrawInsurance,
      .claimReward, .depositBuffer, .withdrawBuffer])
    (inv : w.Inv c) (h : MarketBookInv w.progId w.dexKey c)
    (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (run : o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    MarketBookInv w.progId w.dexKey (commitTx c metas signers sPost) ∧
    (dexOf (c.acctOrEmpty w.dexKey)).nextMarketId.toNat ≤
      (dexOf ((commitTx c metas signers sPost).acctOrEmpty w.dexKey)).nextMarketId.toNat := by
  cases o
  all_goals simp at scope
  case' depositCollateral =>
    obtain ⟨b, _, _, _, _, pre, out, legs, _⟩ := handleDepositCollateral_complete_noWrap bounds policy w.hProgNe2022 run
    have out := out.1
  case' withdrawCollateral =>
    obtain ⟨b, _, _, _, _, _, pre, out, legs, _, _⟩ := handleWithdrawCollateral_complete bounds policy w.hProgNe2022 run
    have out := out.1
  case' depositCollateral | withdrawCollateral =>
    have hD := vault_dex_fields inv pre out (by decide) (fun _ => rfl) (fun _ => rfl)
    obtain ⟨a1, ha1, hown1, hsz1, hr1⟩ := out.stateCommit
    obtain ⟨a2, ha2, hlegs⟩ := legs
    cases Option.some.inj (ha1.symm.trans ha2)
    refine ⟨MarketBookInv.of_preserved_fields h hD.1 hD.2 (fun k => ?_) (fun k => ?_), hD.2⟩
    · by_cases eq : k = b.key 1
      · subst k
        exact mktBij_of_sized pre.stPresent ha1 pre.stSize (hsz1.trans pre.stSize) (by decide)
      · exact (vault_other_bij h22 pre out k eq).1
    · by_cases eq : k = b.key 1
      · subst k
        have hEqDex : (pflOf a1).dex = (pflOf (b.acct 1)).dex := by
          change (pflOf a1).dex = _
          rw [show pflOf a1 = _ from hr1]
          rfl
        have hEqMag : (pflOf a1).magic = MAGIC_PORTFOLIO := by
          rw [show pflOf a1 = _ from hr1]
          exact pre.stMagic
        exact ⟨fun a ha => by
            cases Option.some.inj (ha1.symm.trans ha.1)
            exact ⟨b.acct 1, ⟨pre.stPresent, ⟨pre.stOwner, pre.stSize, pre.stMagic⟩, hEqDex.symm.trans ha.2.2⟩, hlegs⟩,
          fun old ho => by
            cases Option.some.inj (pre.stPresent.symm.trans ho.1)
            exact ⟨a1, ⟨ha1, ⟨hown1.trans pre.stOwner, hsz1.trans pre.stSize, hEqMag⟩, hEqDex.trans ho.2.2⟩, hlegs⟩⟩
      · exact (vault_other_bij h22 pre out k eq).2
  case' depositInsurance =>
    obtain ⟨b, _, _, _, _, _, pre, out, _⟩ := handleDepositInsurance_gen_noWrap bounds policy w.hProgNe2022 run
  case' depositBuffer =>
    obtain ⟨b, _, _, _, _, _, pre, out⟩ := handleDepositBuffer_gen bounds policy w.hProgNe2022 run
  case' withdrawInsurance =>
    obtain ⟨b, _, _, _, _, _, _, _, _, pre, out⟩ := handleWithdrawInsurance_gen bounds policy w.hProgNe2022 run
  case' withdrawBuffer =>
    obtain ⟨b, _, _, _, _, _, _, _, _, pre, out⟩ := handleWithdrawBuffer_gen bounds policy w.hProgNe2022 run
  case' claimReward =>
    obtain ⟨b, _, _, _, _, _, _, _, _, pre, out, _⟩ := handleClaimReward_complete bounds policy w.hProgNe2022 run
  all_goals
    have hD := vault_dex_fields inv pre out (by decide) (fun _ => rfl) (fun _ => rfl)
    obtain ⟨a1, ha1, hown1, hsz1, hr1⟩ := out.stateCommit
    refine ⟨MarketBookInv.of_preserved_fields h hD.1 hD.2 (fun k => ?_) (fun k => ?_), hD.2⟩
    · by_cases eq : k = b.key 1
      · subst k
        have hBook : MktBookEq (mktOf (b.acct 1)) (mktOf a1) := by
          change mktOf a1 = _ at hr1
          rw [hr1]
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩
        have hEqDex : (mktOf a1).dex = (mktOf (b.acct 1)).dex := by
          change mktOf a1 = _ at hr1
          rw [hr1]
          rfl
        have hEqMag : (mktOf a1).magic = MAGIC_MARKET := by
          change mktOf a1 = _ at hr1
          rw [hr1]
          exact pre.stMagic
        exact ⟨fun a ha => by
            cases Option.some.inj (ha1.symm.trans ha.1)
            exact ⟨b.acct 1, ⟨pre.stPresent, ⟨pre.stOwner, pre.stSize, pre.stMagic⟩, hEqDex.symm.trans ha.2.2⟩, hBook⟩,
          fun old ho => by
            cases Option.some.inj (pre.stPresent.symm.trans ho.1)
            exact ⟨a1, ⟨ha1, ⟨hown1.trans pre.stOwner, hsz1.trans pre.stSize, hEqMag⟩, hEqDex.trans ho.2.2⟩, hBook⟩⟩
      · exact (vault_other_bij h22 pre out k eq).1
    · by_cases eq : k = b.key 1
      · subst k
        exact pflBij_of_sized pre.stPresent ha1 pre.stSize (hsz1.trans pre.stSize) (by decide)
      · exact (vault_other_bij h22 pre out k eq).2

/-- `initDex` preserves `MarketBookInv` (never touches an already-initialized `w.dexKey`). -/
theorem initDex_preserves_marketBookInv (inv : w.Inv c) (h : MarketBookInv w.progId w.dexKey c)
    (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (run : LiveOp.initDex.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    MarketBookInv w.progId w.dexKey (commitTx c metas signers sPost) := by
  obtain ⟨b, _, _, _, old, mid, hd, sd, mg, wd, wv, vsz, len, mem, header, tail⟩ :=
    initDex_effect bounds policy (Or.inr ⟨w.hProgNe2022, h22⟩) (fun h => initDex_unpack_default h) run
  have nd := b.allNonDup
  have tailHead : AccMemUnchanged mid sPost (b.tx.slotPtr 0) 88 := by
    apply tail.accMemUnchanged ((WireAuto.CpiBufAuto.inAccMem_slot (nd 0)).spanValid (by
      change 88 ≤ 88 + _ + _
      omega))
    intro x hx hit
    exact (Nat.not_le_of_lt hx.2)
      (dataPtr_toNat_of_lt (FrameAuto.header_end_lt (b := b.tx) (nd 0)) ▸ hit.1)
  have read : SlotReadback b.tx sPost 0 := (readback_of_header ⟨nd 0, wd⟩ (header.trans tailHead)).1
  have full := (tail.weaken (AbstractMarketSumsTransport.span_dirty b.tx 0 (nd 0) hd sd)).weaken
    fun _ => b.tx.inDirtyDataSlots_sub_inDirtySlots
  have same := (b.tx.slot_unchanged_of_memStackOr full (nd 3) (by decide)).1.readU64
    (off := ABI.accDataLenOffset) (b.tx.slot_spanValid (nd 3)).2 (vsz ▸ by decide)
  have len' : (sPost.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset)).toNat ≤ 165 := by
    change mid.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset) =
      sPost.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset) at same
    have h165 : (165 : UInt64).toNat = 165 := rfl
    have hLe := UInt64.le_iff_toNat_le.mp len
    rw [← same]
    omega
  have vp : (commitTx c metas signers sPost).accts b.vaultPdaKey = some
      (readChainAcctFromSlot sPost b.vaultPdaKey (b.tx.slotPtr 3) (b.tx.acct 3).executable) :=
    commitTx_writable_at_slot c metas signers sPost wv
      (Nat.lt_of_lt_of_le (3 : Fin 6).isLt b.tx.hLen) rfl (b.tx.hNonDup 3 (nd 3))
  have vpost : (readChainAcctFromSlot sPost b.vaultPdaKey (b.tx.slotPtr 3)
      (b.tx.acct 3).executable).data.size ≤ 165 := by
    rw [readChainAcctFromSlot_size]
    exact len'
  let D k := k = b.dexKey ∨ k = b.vaultPdaKey
  have inside : FrameAuto.WithinSlot b.tx 3 (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 :=
    FrameAuto.slot_subspan (nd 3) (by simp [FrameAuto.slotSize, ABI.accOwnerOffset, ABI.maxPermittedDataIncrease])
  have avoidD : SlotsAvoid c metas signers D (inSpan b.dexData Dex.size) :=
    (SlotsAvoid.of_dirtyDataSlots (b := b.tx) (slots := [0]) fun i hi =>
      Or.inl (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi)))).mono
        (AbstractMarketSumsTransport.span_dirty b.tx 0 (nd 0) hd sd)
  have avoidV : SlotsAvoid c metas signers D (inSpan (AccountView.ownerPtr (b.tx.slotPtr 3)) 213) :=
    (SlotsAvoid.of_dirtySlots (b := b.tx) (slots := [3]) fun i hi =>
      Or.inr (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi)))).mono fun _ hit =>
        ⟨3, by decide, nd 3, slot_contains_span inside hit⟩
  have fr := AbstractMarketSumsTransport.avoid_frame bounds (mem.trans tail)
    (((lamports_avoid b.tx (nd 1)).union avoidV).union avoidD)
  obtain ⟨d, _, hd', live, _⟩ := inv
  have neD : w.dexKey ≠ b.dexKey := fun eq => by
    cases Option.some.inj (hd.symm.trans (eq ▸ hd'))
    exact (by decide : MAGIC_DEX ≠ 0) (live.2.2.symm.trans mg)
  have neV : w.dexKey ≠ b.vaultPdaKey := fun eq => by
    have h3 : b.tx.acct 3 = d := by
      change c.acctOrEmpty b.vaultPdaKey = d
      rw [← eq]
      exact acctOrEmpty_eq_of_lookup hd'
    exact (by decide : (0 : Nat) ≠ Dex.size.toNat) (vsz.symm.trans (h3 ▸ live.2.1))
  obtain ⟨d', hp', _, bytes⟩ := fr.present _ _ (not_or.mpr ⟨neD, neV⟩) hd'
  have hDexEq : dexOf ((commitTx c metas signers sPost).acctOrEmpty w.dexKey) = dexOf (c.acctOrEmpty w.dexKey) := by
    simp only [Chain.acctOrEmpty, hp', hd', dexOf, bytes]
  have hSz0 : ((commitTx c metas signers sPost).acctOrEmpty (b.tx.key 0)).data.size = Dex.size.toNat := by
    rw [read.data_size_eq, show b.tx.acct 0 = old from acctOrEmpty_eq_of_lookup hd]
    exact sd
  have hNe165 (N : Nat) (hLt : 165 < N) (a : ChainAcct)
      (h1 : (commitTx c metas signers sPost).accts b.vaultPdaKey = some a)
      (hSz : a.data.size = N) : False := by
    cases Option.some.inj (vp.symm.trans h1)
    omega
  refine MarketBookInv.of_preserved_fields h (congrArg Dex.totalResidual hDexEq) (hDexEq ▸ Nat.le_refl _)
    (fun k =>
      if eqD : k = b.dexKey then eqD ▸ mktBij_of_sized hd read.lookup sd hSz0 (by decide)
      else if eqV : k = b.vaultPdaKey then eqV ▸ ⟨fun a ha => (hNe165 _ (by decide) a ha.1 ha.2.1.2.1).elim,
        fun a ha => absurd (vsz.symm.trans ((acctOrEmpty_eq_of_lookup ha.1) ▸ ha.2.1.2.1)) (by decide)⟩
      else mktBij_of_framed fr (not_or.mpr ⟨eqD, eqV⟩))
    (fun k =>
      if eqD : k = b.dexKey then eqD ▸ pflBij_of_sized hd read.lookup sd hSz0 (by decide)
      else if eqV : k = b.vaultPdaKey then eqV ▸ ⟨fun a ha => (hNe165 _ (by decide) a ha.1 ha.2.1.2.1).elim,
        fun a ha => absurd (vsz.symm.trans ((acctOrEmpty_eq_of_lookup ha.1) ▸ ha.2.1.2.1)) (by decide)⟩
      else pflBij_of_framed fr (not_or.mpr ⟨eqD, eqV⟩))

end Percolator.Verify.AbstractWindDownBookVault

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWindDownBookVault."
