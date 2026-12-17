/-
  Percolator.Verify.PromiseCoreWaveHandlersTradeA
  Shared kit for the three-account (`dex`, `market`, `portfolio`) opcodes of the `trade` field of the #200 G1
  premise `WaveHandlers`. No `HandlerPres` is concluded in this file.
  PROVED here:
  * `dmpStep`: commit lift for a handler on slots 0, 1, 2. If the run writes only stack memory and the data of
    those three slots, and the typed post-state satisfies `DmpPost` against the serialized pre-state, then the
    committed chain satisfies `StepFacts`. The vault token account and every other account keep owner and bytes.
  * `dmpEntry`: a successful run that parses three strict accounts and passes `checkDexMarketPortfolio` yields
    the slot bundle, `DmpEntry` (typed layout, dirty-byte inclusions, `dmpStep` with its premises discharged)
    and the run of the rest of the handler.
  * `free_tail`: `freeLegIfEmpty` keeps dex, market, header and every leg's contribution to `PflMmExact`.
  * `DmpEntry.finish`: the shared exit through `freeLegIfEmpty` (and an optional dex/market-only suffix).
  ASSUMED: nothing beyond the hypotheses in each statement.
  NOT PROVED: any property of a handler with a different account shape (opcodes 11, 12 and 23).
-/
import Percolator.Verify.PromiseCoreWaveHandlers
import Percolator.Verify.AbstractSimpleSpecs
import Percolator.Verify.PromiseCoreKernelFootprints

namespace Percolator.Verify.PromiseCoreWaveHandlersTradeA

open LeanSVM hiding getClockSlot
open LeanSVM.Verify LeanSVM.Verify.AgaveAuto
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.PromiseCoreWaveHandlers
open Percolator.Verify.AbstractSimpleSpecs (accountEq acctFit slotDirty)

/-- A leg's contribution to `PflMmExact`: its `lockedMm` when active. -/
def legLock (l : Leg) : Nat := if l.active = 0 then 0 else l.lockedMm.toNat
/-- Sum of `legLock` over a leg table, the right-hand side of `PflMmExact`. -/
def lockSum (L : Nat → Leg) : Nat := ((List.range MAX_LEGS.toNat).map fun j => legLock (L j)).sum

/-- `lockSum` follows the header when one leg and the header's aggregate lock move by the same amount. -/
theorem lockSum_move {H H' : PortfolioHeader} {L L' : Nat → Leg} {i : Nat} (hi : i < 8)
    (others : ∀ j, j < 8 → j ≠ i → legLock (L' j) = legLock (L j))
    (move : legLock (L i) ≤ H.totalLockedMm.toNat →
      H'.totalLockedMm.toNat + legLock (L i) = H.totalLockedMm.toNat + legLock (L' i))
    (h : H.totalLockedMm.toNat = lockSum L) : H'.totalLockedMm.toNat = lockSum L' := by
  have upd := sum_update (fun j => legLock (L j)) (fun j => legLock (L' j)) i 8 hi others
  have le := le_sum (fun j => legLock (L j)) i hi
  unfold lockSum at h ⊢
  rw [show MAX_LEGS.toNat = 8 from rfl] at h ⊢
  omega

theorem lockSum_congr {L L' : Nat → Leg} (h : ∀ j, j < 8 → legLock (L' j) = legLock (L j)) : lockSum L' = lockSum L :=
  congrArg List.sum (List.map_congr_left fun j hj => h j (List.mem_range.mp hj))
/-- `freeLegIfEmpty` writes only its leg, keeps dex, market and header, and keeps every leg's `legLock`. -/
theorem free_tail {d m p i : UInt64} (pf : PFrame d m p) (hi : i.toNat < 8) {s t : SvmState}
    (h : freeLegIfEmpty p i s = .ok () t) : MemStackOr s t (inSpan (legPtrAt p i) Leg.size) ∧
    Dex.read t d = Dex.read s d ∧ Market.read t m = Market.read s m ∧
    PortfolioHeader.read t p = PortfolioHeader.read s p ∧
    ∀ j : UInt64, j.toNat < 8 → legLock (Leg.read t (legPtrAt p j)) = legLock (Leg.read s (legPtrAt p j)) := by
  obtain ⟨fw, zero, keep, fo, fh, fd, fm⟩ := freeLegIfEmpty_spec pf i hi s t h
  refine ⟨MemStackOr.weaken (fun _ hx => inFieldSpans_inSpan (pf.leg hi).vl (by decide) hx) fw, fd, fm, fh,
    fun j hj => ?_⟩
  by_cases e : j = i
  · subst e
    obtain ⟨z, l0⟩ | k : (_ ∧ (Leg.read s (legPtrAt p j)).lockedMm = 0) ∨ t = s :=
      (Classical.em _).imp (fun cnd => ⟨zero cnd, cnd.2.2.2.2⟩) keep
    · rw [z, legLock, legLock, l0]
      exact (ite_self (0 : Nat)).symm
    · rw [k]
  · rw [fo j hj e]

/-- Dex and market clauses of a handler step. Reflexive and transitive, so kernel steps compose. -/
structure DM (D D' : Dex) (M M' : Market) : Prop where
  dex : (D'.magic, D'.quoteMint, D'.vaultPda, D'.vaultBalance) = (D.magic, D.quoteMint, D.vaultPda, D.vaultBalance)
  buckets : DexBucketsConserved D → DexBucketsConserved D'
  mktInv : MktGlobalInv M → MktGlobalInv M'
  mkt : (M'.magic, M'.dex, mktFrozenFields M') = (M.magic, M.dex, mktFrozenFields M)
theorem DM.refl {D : Dex} {M : Market} : DM D D M M := ⟨rfl, id, id, rfl⟩
theorem DM.trans {D D1 D2 : Dex} {M M1 M2 : Market} (a : DM D D1 M M1) (b : DM D1 D2 M1 M2) : DM D D2 M M2 :=
  ⟨b.dex.trans a.dex, b.buckets ∘ a.buckets, b.mktInv ∘ a.mktInv, b.mkt.trans a.mkt⟩
/-- A settlement relation with conserved buckets and vault balance is a `DM` step. -/
theorem DM.ofRel {D D' : Dex} {M M' : Market} {st : Prop} (rel : MktRel D D' M M' st)
    (hb : bucketSum D' = bucketSum D) (hV : D'.vaultBalance = D.vaultBalance) : DM D D' M M' := by
  obtain ⟨k1, k2, k3, k4, k5, -, -, -, k9⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ := by
    simpa only [settlementKeys, Prod.mk.injEq] using rel.keys
  exact ⟨by rw [k1, k2, k3, hV], fun h => hb.trans (h.trans (congrArg UInt64.toNat hV).symm), rel.inv,
    by rw [k4, k5, k9]⟩
/-- What a `(dex, market, portfolio)` handler has to establish about its typed post-state. -/
structure DmpPost (D D' : Dex) (M M' : Market) (H H' : PortfolioHeader) (L L' : Nat → Leg) : Prop
    extends DM D D' M M' where
  pfl : (H'.magic, H'.dex) = (H.magic, H.dex)
  locks : H.totalLockedMm.toNat = lockSum L → H'.totalLockedMm.toNat = lockSum L'

section Commit
variable {w : TypedWorld} {o : LiveOp} {c : AccountDb}
  {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {sPost : SvmState}

/-- **Commit lift** for handlers that write only the data of slots 0 (dex), 1 (market) and 2 (portfolio). -/
theorem dmpStep (hInv : w.Inv c) {b : TxSlotBundle c metas signers ix w.progId 3}
    (nd : ∀ i, b.nonDup i = true) (wr : ∀ i, metaIsWritable metas (b.key i) = true) {d m p : ChainAcct}
    (hd : c.accts (b.key 0) = some d) (hm : c.accts (b.key 1) = some m) (hp : c.accts (b.key 2) = some p)
    (isD : IsDexAcct w.progId d) (isM : IsMktAcct w.progId m) (isP : IsPflAcct w.progId p)
    (frame : MemStackOr b.sPre sPost (b.inDirtyDataSlots [0, 1, 2]))
    (post : DmpPost (Dex.read b.sPre (b.dataPtr 0)) (Dex.read sPost (b.dataPtr 0)) (Market.read b.sPre (b.dataPtr 1))
      (Market.read sPost (b.dataPtr 1)) (PortfolioHeader.read b.sPre (b.dataPtr 2))
      (PortfolioHeader.read sPost (b.dataPtr 2)) (fun j => portfolioLayout.readSlot b.sPre (b.dataPtr 2) (.ofNat j))
      fun j => portfolioLayout.readSlot sPost (b.dataPtr 2) (.ofNat j)) :
    StepFacts w (.live o) c (commitTx c metas signers sPost) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hMk, hPf⟩ := id hInv
  have af := accountFrame_of_avoid (dirty := fun k => k = b.key 0 ∨ k = b.key 1 ∨ k = b.key 2) b.hB rfl frame
    (SlotsAvoid.of_dirtyDataSlots (b := b) fun i _ => by
      rcases i with ⟨_ | _ | _ | i, hi⟩
      all_goals first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl) | omega)
  have dR : dexOf d = Dex.read b.sPre (b.dataPtr 0) :=
    accountEq b hd ▸ Dex.readBytes_eq_read_pre b (nd 0) (acctFit b hd isD.2.1)
  have mR : mktOf m = Market.read b.sPre (b.dataPtr 1) :=
    accountEq b hm ▸ Market.readBytes_eq_read_pre b (nd 1) (acctFit b hm isM.2.1)
  obtain ⟨hR, lR, -⟩ := portfolioLayout.readBytes_pre b (nd 2) (acctFit b hp isP.2.1)
  rw [accountEq b hp] at hR lR
  have hR : pflOf p = PortfolioHeader.read b.sPre (b.dataPtr 2) := hR
  rw [← dR, ← mR, ← hR] at post
  obtain ⟨d', hd', od, sd, -, rd⟩ := Dex.readBytes_commitTx b rfl frame (nd 0) hd (isD.2.1 ▸ Nat.le_refl _) (wr 0)
  obtain ⟨m', hm', om, sm, -, rm⟩ := Market.readBytes_commitTx b rfl frame (nd 1) hm (isM.2.1 ▸ Nat.le_refl _) (wr 1)
  obtain ⟨p', hp', -, sp, -, rh, legs, -⟩ := portfolioLayout.readBytes_commitTx b rfl frame (nd 2) hp
    (isP.2.1 ▸ Nat.le_refl _) (wr 2)
  have rd : dexOf d' = Dex.read sPost (b.dataPtr 0) := rd
  have rm : mktOf m' = Market.read sPost (b.dataPtr 1) := rm
  have rh : pflOf p' = PortfolioHeader.read sPost (b.dataPtr 2) := rh
  obtain ⟨dMagic, dMint, dPda, dBal⟩ := Prod.mk.inj post.dex |>.imp_right fun h =>
    (Prod.mk.inj h).imp_right Prod.mk.inj
  obtain ⟨mMagic, mDex, mFrozen⟩ := Prod.mk.inj post.mkt |>.imp_right Prod.mk.inj
  obtain ⟨-, hDex⟩ := Prod.mk.inj post.pfl
  have clean {k : Pubkey} {a : ChainAcct} {n : Nat} (ha : c.accts k = some a) (sz : a.data.size = n)
      (n0 : k = b.key 0 → n ≠ Dex.size.toNat) (n1 : n ≠ Market.size.toNat) (n2 : n ≠ portfolioLayout.totalSize.toNat) :
      ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data :=
    (af.present k a (by
      rintro (rfl | rfl | rfl)
      · exact n0 rfl (sz.symm.trans ((Option.some.inj (ha.symm.trans hd)) ▸ isD.2.1))
      · exact n1 (sz.symm.trans ((Option.some.inj (ha.symm.trans hm)) ▸ isM.2.1))
      · exact n2 (sz.symm.trans ((Option.some.inj (ha.symm.trans hp)) ▸ isP.2.1))) ha).imp
      fun a' h => ⟨h.1, h.2.1, h.2.2.1⟩
  refine stepFacts_core hInv (fun k => k = b.key 0 ∨ k = b.key 1 ∨ k = b.key 2)
    (fun k a nk ha => (af.present k a nk ha).imp fun a' h => ⟨h.1, h.2.1, h.2.2.1⟩) af.absent ?_ ?_
  · rintro k (rfl | rfl | rfl)
    · exact DirtyOK.sized hd hd' (isD.2.1 ▸ by decide) (sd ▸ isD.2.1 ▸ by decide) (sd ▸ isD.2.1 ▸ by decide)
        (absurd · (not_retired isD.2.2))
    · exact .of_lookups hm hm' (fun _ key => rm ▸ post.mktInv (hMk _ _ hm isM (mDex ▸ rm ▸ key)))
        (absurd · (not_pfl (sm.trans isM.2.1)))
        (fun _ key => .inl ⟨⟨om.trans isM.1, sm.trans isM.2.1, rm ▸ mMagic.trans isM.2.2⟩,
          rm ▸ mDex.trans key, rm ▸ mFrozen⟩) (absurd · (not_retired isM.2.2))
    · refine .of_lookups hp hp' (absurd · (not_mkt (sp.trans isP.2.1))) (fun _ key => ?_)
        (absurd · (not_mkt isP.2.1)) (absurd · (not_retired isP.2.2))
      have exact := post.locks ((hPf _ _ hp isP (hDex ▸ rh ▸ key)).trans (congrArg List.sum
        (List.map_congr_left fun j hj => congrArg legLock (lR j (List.mem_range.mp hj)))))
      unfold PflMmExact TypedChainComposition.legSum
      rw [rh, exact]
      exact congrArg List.sum (List.map_congr_left fun j hj => congrArg legLock (legs j (List.mem_range.mp hj)).symm)
  intro dA vA hD hV isDex vault conserved token mintKey owner delegate closeAuth backed
  obtain ⟨vA', hV', vo, vd⟩ := clean hV token.2.1 (fun _ => by decide) (by decide) (by decide)
  obtain ⟨init, mint, auth, del, bal, -⟩ := spl_eq_of_data_eq vo vd
  have dexKept : ∃ dA', (commitTx c metas signers sPost).accts w.dexKey = some dA' ∧ IsDexAcct w.progId dA' ∧
      (dexOf dA').vaultPda = (dexOf dA).vaultPda ∧ (DexBucketsConserved (dexOf dA')) ∧
      (dexOf dA').quoteMint = (dexOf dA).quoteMint ∧ (dexOf dA').vaultBalance = (dexOf dA).vaultBalance := by
    by_cases tracked : b.key 0 = w.dexKey
    · cases Option.some.inj ((tracked ▸ hd).symm.trans hD)
      exact ⟨d', tracked ▸ hd', ⟨od.trans isD.1, sd.trans isD.2.1, rd ▸ dMagic.trans isD.2.2⟩, rd ▸ dPda,
        rd ▸ post.buckets conserved, rd ▸ dMint, rd ▸ dBal⟩
    · obtain ⟨dA', hD', ho, bytes⟩ := clean hD isDex.2.1 (fun e => (tracked e.symm).elim) (by decide) (by decide)
      have read : dexOf dA' = dexOf dA := congrArg Dex.readBytes bytes
      exact ⟨dA', hD', by simpa only [IsDexAcct, dexOf, ho, bytes] using isDex, read ▸ rfl, read ▸ conserved,
        read ▸ rfl, read ▸ rfl⟩
  obtain ⟨dA', hD', isDex', pda, cons, quote, balance⟩ := dexKept
  have closed : vA'.splCloseAuthOpt = 0 := by simpa only [ChainAcct.splCloseAuthOpt, vd] using closeAuth
  have b1 := congrArg UInt64.toNat bal
  have b2 := congrArg UInt64.toNat balance
  exact ⟨dA', vA', hD', isDex', pda.trans vault, cons, quote, hV', init.mpr token,
    (mint.trans mintKey).trans quote.symm, auth.trans owner, del.trans delegate, closed, by omega, by omega,
    fun _ => by omega⟩
/-- The serialized `(dex, market, portfolio)` prefix after the three ownership checks: typed layout of the three
    data slots, the dirty-byte inclusions, and the commit lift `dmpStep` with its account premises discharged. -/
structure DmpEntry (w : TypedWorld) (b : TxSlotBundle c metas signers ix w.progId 3) (hCpi : VerifyCpiHandler) :
    Prop where
  frame : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
  still : MemStackOr b.sPre (b.sPreCpi hCpi) fun _ => False
  dirty : ∀ {i x : UInt64}, i.toNat < 8 → Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) i) x ∨
    inSpan (legPtrAt (b.dataPtr 2) i) Leg.size x → b.inDirtyDataSlots [0, 1, 2] x
  step : ∀ {o : LiveOp} {sPost : SvmState}, MemStackOr b.sPre sPost (b.inDirtyDataSlots [0, 1, 2]) →
    DmpPost (Dex.read b.sPre (b.dataPtr 0)) (Dex.read sPost (b.dataPtr 0)) (Market.read b.sPre (b.dataPtr 1))
      (Market.read sPost (b.dataPtr 1)) (PortfolioHeader.read b.sPre (b.dataPtr 2))
      (PortfolioHeader.read sPost (b.dataPtr 2)) (fun j => portfolioLayout.readSlot b.sPre (b.dataPtr 2) (.ofNat j))
      (fun j => portfolioLayout.readSlot sPost (b.dataPtr 2) (.ofNat j)) →
    StepFacts w (.live o) c (commitTx c metas signers sPost)
open Lean in
local elab "ta_priv% " id:ident : term => pure (mkConst (mkPrivateNameCore `Percolator.Core.TradeAndLiqOps
    (`Percolator.Core.TradeAndLiqOps ++ id.getId)))
/-- **Shared entry** of opcodes 10, 13 and 17: a run that parses three strict accounts and passes
    `checkDexMarketPortfolio` yields the slot bundle with `DmpEntry` and the run of the handler's remainder `k`. -/
theorem dmpEntry {hCpi : VerifyCpiHandler}
    {k : AccountView × AccountView × AccountView × LeanSVM.ByteSlice × Ptr → SolanaM Unit}
    (hB : AgaveTxBounds c metas signers ix) (hInv : w.Inv c)
    (run : (Input.parseStrict3 ACC_MEM_LO PErr.aliasedAccounts >>= fun x => do
      (ta_priv% checkDexMarketPortfolio) x.1 x.2.1 x.2.2.1 x.2.2.2.2
      k x) (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    ∃ b : TxSlotBundle c metas signers ix w.progId 3, DmpEntry w b hCpi ∧
      k (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8,
        .ofNat ix.size⟩, afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + .ofNat ix.size)
        (b.sPreCpi hCpi) = .ok () sPost := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix w.progId hCpi hB
  obtain ⟨⟨dex, mkt, pfl, slice, pid⟩, s1, hParse, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, h3, rfl, rfl, rfl, rfl, rfl, nd0, nd1, nd2⟩ := hv.parseStrict3_ok hParse
  let b : TxSlotBundle c metas signers ix w.progId 3 := mkStrictBundle hB (txAccSpecs_length .. ▸ h3) fun i => by
    rcases i with ⟨_ | _ | _ | n, hn⟩
    all_goals first | assumption | omega
  have nd : ∀ i, b.nonDup i = true := fun _ => rfl
  svm_symexec run using [ta_priv% checkDexMarketPortfolio]
  have hOwnP : readPubkey (b.sPreCpi hCpi) b.progIdPtr = w.progId := (b.sPreCpi_readPubkey hCpi _).trans b.lift_progId
  have acct (i : Fin 3) {sz : UInt64} {magic : UInt32}
      (hO : accOwner (b.sPreCpi hCpi) (b.slotPtr i.val) = readPubkey (b.sPreCpi hCpi) b.progIdPtr)
      (hLn : (b.sPreCpi hCpi).readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = sz)
      (hMg : (b.sPreCpi hCpi).readU32 (b.dataPtr i.val) = magic) (h4 : 4 ≤ sz.toNat := by decide) :=
    b.unpack_owned_magic_slot_of_agree (s := b.sPreCpi hCpi) (nd i) h4 (fun _ _ => rfl) (hO.trans hOwnP) hLn hMg
  obtain ⟨d, hd, od, sd, md, vd⟩ := acct 0 howned howned_1 howned_2
  obtain ⟨m, hm, om, sm, mm, vm⟩ := acct 1 howned_3 howned_1_1 howned_2_1
  obtain ⟨p, hp, op, sp, mp, vp⟩ := acct 2 howned_4 howned_1_2 howned_2_2
  have wr (i : Fin 3) (h : (b.sPreCpi hCpi).readU8 (b.slotPtr i.val + ABI.accIsWritableOffset) ≠ 0) :
      metaIsWritable metas (b.key i) = true := (b.slot_info (nd i)).2.2.2.2.2.2.2.2.1.mp h
  have pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) := ⟨vd, vm, vp,
    b.lift_disj_data (by decide) (nd 0) (nd 1) (acctFit b hd sd) (acctFit b hm sm),
    b.lift_disj_data (by decide) (nd 0) (nd 2) (acctFit b hd sd) (acctFit b hp sp),
    b.lift_disj_data (by decide) (nd 1) (nd 2) (acctFit b hm sm) (acctFit b hp sp)⟩
  refine ⟨b, ⟨pf, fun x _ => congrFun (b.sPreCpi_mem hCpi) x, fun {i x} hi hx => ?_, dmpStep hInv nd (fun i => wr i (by
    rcases i with ⟨_ | _ | _ | n, hn⟩
    all_goals first | assumption | omega)) hd hm hp ⟨od, sd, md⟩ ⟨om, sm, mm⟩ ⟨op, sp, mp⟩⟩, run⟩
  have leg (h : inSpan (legPtrAt (b.dataPtr 2) i) Leg.size x) : b.inDirtyDataSlots [0, 1, 2] x :=
    slotDirty b (nd 2) (by decide) (acctFit b hp sp)
      (legLayout.elemSpan_sub_totalSpan vp hi ((legLayout_ptr _ i).symm ▸ h))
  rcases hx with (h | h | h | h) | h
  · exact slotDirty b (nd 0) (by decide) (acctFit b hd sd) (inFieldSpans_inSpan vd (by decide) h)
  · exact slotDirty b (nd 1) (by decide) (acctFit b hm sm) (inFieldSpans_inSpan vm (by decide) h)
  · exact slotDirty b (nd 2) (by decide) (acctFit b hp sp) (inFieldSpans_inSpan vp (by decide) h)
  · exact leg (inFieldSpans_inSpan (pf.leg hi).vl (by decide) h)
  · exact leg h
/-- **Shared exit** of opcodes 10, 13 and 17: from the typed context before the final `freeLegIfEmpty`, a `DM`
    step, unchanged header identity and the selected leg's lock balance, through `freeLegIfEmpty` and an optional
    dex/market-only suffix `cS`, to `StepFacts`. -/
theorem DmpEntry.finish {hCpi : VerifyCpiHandler} {b : TxSlotBundle c metas signers ix w.progId 3}
    (E : DmpEntry w b hCpi) {i : UInt64} (hi : i.toNat < 8) {sK sF : SvmState} {D1 D2 : Dex} {M1 M2 : Market}
    {H1 : PortfolioHeader} {L1 : Leg}
    (ctx : Ctx b.sPre sK (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) i) D1 M1 H1 L1)
    (dm : DM (Dex.read b.sPre (b.dataPtr 0)) D1 (Market.read b.sPre (b.dataPtr 1)) M1)
    (hp : (H1.magic, H1.dex) =
      ((PortfolioHeader.read b.sPre (b.dataPtr 2)).magic, (PortfolioHeader.read b.sPre (b.dataPtr 2)).dex))
    (lock : legLock (Leg.read b.sPre (legPtrAt (b.dataPtr 2) i)) ≤
      (PortfolioHeader.read b.sPre (b.dataPtr 2)).totalLockedMm.toNat → H1.totalLockedMm.toNat +
        legLock (Leg.read b.sPre (legPtrAt (b.dataPtr 2) i)) =
      (PortfolioHeader.read b.sPre (b.dataPtr 2)).totalLockedMm.toNat + legLock L1)
    (hFree : freeLegIfEmpty (b.dataPtr 2) i sK = .ok () sF)
    (cS : Ctx sF sPost (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) i) D2 M2
      (PortfolioHeader.read sF (b.dataPtr 2)) (Leg.read sF (legPtrAt (b.dataPtr 2) i)))
    (dmS : DM (Dex.read sF (b.dataPtr 0)) D2 (Market.read sF (b.dataPtr 1)) M2) :
    StepFacts w (.live o) c (commitTx c metas signers sPost) := by
  have pf := E.frame
  obtain ⟨fw, fd, fm, fh, fl⟩ := free_tail pf hi hFree
  rw [fd.trans ctx.rd, fm.trans ctx.rm] at dmS
  refine E.step ((ctx.w.weaken fun _ hx => E.dirty hi (.inl hx)).trans_same ((fw.weaken fun _ hx =>
    E.dirty hi (.inr hx)).trans_same (cS.w.weaken fun _ hx => E.dirty hi (.inl hx)))) ?_
  rw [cS.rd, cS.rm, cS.rh.trans (fh.trans ctx.rh)]
  refine ⟨dm.trans dmS, hp, fun h0 => ((lockSum_move hi (L' := fun j => Leg.read sK (legPtrAt (b.dataPtr 2)
    (.ofNat j))) (fun j hj hne => congrArg legLock (Ctx.other_leg pf hi (Specs.ofNat_lt8 hj)
      (Specs.ofNat_ne hj hne).symm ctx)) ?_ h0).trans (lockSum_congr fun j hj => fl _ (Specs.ofNat_lt8 hj)).symm).trans
    (lockSum_congr fun j hj => ?_).symm⟩
  · rw [UInt64.ofNat_toNat]
    exact ctx.rl ▸ lock
  · by_cases e : UInt64.ofNat j = i
    · exact e ▸ congrArg legLock cS.rl
    · exact congrArg legLock (Ctx.other_leg pf hi (Specs.ofNat_lt8 hj) (Ne.symm e) cS)
end Commit
end Percolator.Verify.PromiseCoreWaveHandlersTradeA
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreWaveHandlersTradeA."
