import Percolator.Verify.TypedMarketBookT1
import Percolator.Verify.TypedPoolBucketT2Fee

/-!
# Fee-Stage Accounting for Op 12 (`liquidate`) `MarketBookInv` Preservation (Issue #146)

Mirrors `TypedPoolBucketT2Fee` for `MarketBookInv`: proves `liqFeeBlock` preserves `nextMarketId`,
`totalResidual`, `Market.read`, all leg book fields (and shrinks/preserves `lockedMm`), and
keeps all token slots in `ds ⊆ {3, 5}` non-live / unchanged as markets or portfolios.
-/

namespace Percolator.Verify.TypedMarketBookT2FeeAux

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.MathSpecs LeanSVM.Math Percolator
open TypedChainComposition TypedChainSums TypedTradeWire1 TypedTradeWire2 TypedLiqPhases TypedKernelInvPfl
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs TypedLiqMode1 TypedLiqId TypedLiqEnv4
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.AgaveAuto TypedMarketSumsTransport TypedMarketSumsT1
open TypedMarketSumsT2 TypedChainSums.Transport TypedPoolBucketT2Fee
open TypedMarketBookBase TypedMarketBookTransport TypedMarketBookT1Aux

abbrev BookKeyPres (p d : Pubkey) (db post : AccountDb) (k : Pubkey) : Prop :=
  MktBijAt p d db post k ∧ PflBijAt p d db post k

theorem bookKey_of_framed {p d k : Pubkey} {db post : AccountDb} {D : Pubkey → Prop}
    (fr : TypedMarketSumsTransport.CreditFrame db post D) (clean : ¬ D k) : BookKeyPres p d db post k :=
  ⟨mktBij_of_framed fr clean, pflBij_of_framed fr clean⟩

theorem bookKey_of_sized {p d k : Pubkey} {db post : AccountDb} {a b : ChainAcct} {sz : Nat}
    (ha : db.accts k = some a) (hb : post.accts k = some b)
    (sa : a.data.size = sz) (sb : b.data.size = sz)
    (nm : sz ≠ Market.size.toNat) (np : sz ≠ portfolioLayout.totalSize.toNat) :
    BookKeyPres p d db post k :=
  ⟨mktBij_of_sized ha hb sa sb nm, pflBij_of_sized ha hb sa sb np⟩

theorem bookKey_of_nonlive {p d k : Pubkey} {db post : AccountDb}
    (h1 : ∀ a, db.accts k = some a → a.owner ≠ p)
    (h2 : ∀ a', post.accts k = some a' → a'.owner ≠ p) : BookKeyPres p d db post k :=
  ⟨⟨fun a ha => absurd ha.2.1.1 (h2 a ha.1), fun a ha => absurd ha.2.1.1 (h1 a ha.1)⟩,
   ⟨fun a ha => absurd ha.2.1.1 (h2 a ha.1), fun a ha => absurd ha.2.1.1 (h1 a ha.1)⟩⟩

/-- In-memory book preservation across `liqFeeBlock` (all book fields unchanged, `lockedMm` non-increasing). -/
structure FeeBookStep (d m p i : Ptr) (s t : SvmState) : Prop where
  nextId : (Dex.read t d).nextMarketId = (Dex.read s d).nextMarketId
  res : (Dex.read t d).totalResidual = (Dex.read s d).totalResidual
  mkt : Market.read t m = Market.read s m
  otherLeg : ∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)
  legAct : (Leg.read t (legPtrAt p i)).active = (Leg.read s (legPtrAt p i)).active
  legSide : (Leg.read t (legPtrAt p i)).side = (Leg.read s (legPtrAt p i)).side
  legMkt : (Leg.read t (legPtrAt p i)).market = (Leg.read s (legPtrAt p i)).market
  legMid : (Leg.read t (legPtrAt p i)).marketId = (Leg.read s (legPtrAt p i)).marketId
  legRaw : (Leg.read t (legPtrAt p i)).rawBasis = (Leg.read s (legPtrAt p i)).rawBasis
  legPnl : (Leg.read t (legPtrAt p i)).posPnl = (Leg.read s (legPtrAt p i)).posPnl
  legLock : (Leg.read t (legPtrAt p i)).lockedMm.toNat ≤ (Leg.read s (legPtrAt p i)).lockedMm.toNat

theorem FeeBookStep.refl (d m p i : Ptr) (s : SvmState) : FeeBookStep d m p i s s :=
  ⟨rfl, rfl, rfl, fun _ _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩

theorem FeeBookStep.trans_reads {d m p i : Ptr} {s u t : SvmState} (a : FeeBookStep d m p i s u)
    (hd : Dex.read t d = Dex.read u d) (hm : Market.read t m = Market.read u m)
    (hl : ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p j) = Leg.read u (legPtrAt p j))
    (hi : i.toNat < 8) : FeeBookStep d m p i s t :=
  ⟨(congrArg Dex.nextMarketId hd).trans a.nextId,
   (congrArg Dex.totalResidual hd).trans a.res, hm.trans a.mkt,
   fun j hj hne => (hl j hj).trans (a.otherLeg j hj hne),
   (congrArg Leg.active (hl i hi)).trans a.legAct,
   (congrArg Leg.side (hl i hi)).trans a.legSide,
   (congrArg Leg.market (hl i hi)).trans a.legMkt,
   (congrArg Leg.marketId (hl i hi)).trans a.legMid,
   (congrArg Leg.rawBasis (hl i hi)).trans a.legRaw,
   (congrArg Leg.posPnl (hl i hi)).trans a.legPnl,
   by
     rw [hl i hi]
     exact a.legLock⟩

theorem sub_toNat_le {a b : UInt64} (h : b.toNat ≤ a.toNat) : (a - b).toNat ≤ a.toNat := by
  rw [u64_sub_toNat h]
  omega

theorem quiet {α : Type} {op : SolanaM α} {s t u : SvmState} {a : α}
    (md : TypedLiqMeta.MPq s t ∧ t.stackSp = s.stackSp) (pres : SvmMetaPres op)
    (priv : TypedLiqMeta.PrivPres op) (run : op t = .ok a u) (same : u.stackSp = t.stackSp) :
    TypedLiqMeta.MPq s u ∧ u.stackSp = s.stackSp :=
  ⟨md.1.trans (.of_pres pres priv run), same.trans md.2⟩

theorem liqFeeBlock_preCpi_book {d m p slotIdx freeCap legLock liqFee t1 t2 t3 t4 t5 : Ptr}
    {s sF : SvmState} (pf : PFrame d m p) (hi : slotIdx.toNat < 8)
    (hH : (PortfolioHeader.read s p).capital = freeCap)
    (hL : (Leg.read s (legPtrAt p slotIdx)).lockedMm = legLock)
    (hLe : liqFee.toNat ≤ freeCap.toNat + legLock.toNat)
    (h : liqFeeBlock d p (legPtrAt p slotIdx) freeCap legLock liqFee t1 t2 t3 t4 t5 s = .ok () sF) :
    (liqFee = 0 ∧ sF = s) ∨
    (0 < liqFee.toNat ∧ ∃ (sD : SvmState),
      FeeBookStep d m p slotIdx s sD ∧
      MemStackOr s sD (PflFoot d m p) ∧
      TypedLiqMeta.MPq s sD ∧ sD.stackSp = s.stackSp ∧
      LeanSVM.CPI.tokenTransferCheckedSigned t1 t2 t3 t4 t2 liqFee (Dex.read s d).decimals
        TAG_DEX_VAULT t5 (Dex.read s d).vaultBump sD = .ok () sF) := by
  have f := pf.leg hi
  have c := Ctx.init (s := s) (d := d) (m := m) (p := p) (lp := legPtrAt p slotIdx)
  unfold liqFeeBlock at h
  refine if hp : liqFee > 0 then Or.inr ⟨UInt64.lt_iff_toNat_lt.mp hp, ?_⟩ else
    Or.inl ⟨u64_eq_zero_of_not_pos hp, ((pure_ok_iff ..).mp (by simpa only [hp, ↓reduceIte] using h)).2⟩
  have hff := minU_toNat liqFee freeCap
  unfold minU at hff
  have md : TypedLiqMeta.MPq s s ∧ s.stackSp = s.stackSp := ⟨⟨rfl, rfl, rfl⟩, rfl⟩
  by_cases hf : (if liqFee < freeCap then liqFee else freeCap) > 0
  all_goals
    by_cases hl : liqFee - (if liqFee < freeCap then liqFee else freeCap) > 0
    all_goals
      simp only [hp, hf, hl, ↓reduceIte] at h
  iterate 2
    setH PortfolioHeader.read_after_set_capital
    have md := quiet md (SvmMetaPres.st64 _ _ _) (TypedLiqMeta.PrivPres.st64 _ _ _) hk (storeU64_sp hk)
    rotate_left
  iterate 2
    setL Leg.read_after_set_lockedMm
    have md := quiet md (SvmMetaPres.st64 _ _ _) (TypedLiqMeta.PrivPres.st64 _ _ _) hk (storeU64_sp hk)
    sbH PortfolioHeader.read_after_sub_totalLockedMm
    have md := quiet md (SvmMetaPres.sub64 _ _ _ _) (TypedLiqMeta.PrivPres.sub64 _ _ _ _) hk (subU64At_sp hk)
    rotate_left 2
  all_goals
    sbD Dex.read_after_sub_totalCapital
    have md := quiet md (SvmMetaPres.sub64 _ _ _ _) (TypedLiqMeta.PrivPres.sub64 _ _ _ _) hk (subU64At_sp hk)
    sbD Dex.read_after_sub_vaultBalance
    have md := quiet md (SvmMetaPres.sub64 _ _ _ _) (TypedLiqMeta.PrivPres.sub64 _ _ _ _) hk (subU64At_sp hk)
    getD Dex.get_decimals_ok_iff
    getD Dex.get_vaultBump_ok_iff
    refine ⟨_, ⟨by rw [c.rd], by rw [c.rd], c.rm, fun j hj hne => Ctx.other_leg pf hi hj hne.symm c,
      by rw [c.rl], by rw [c.rl], by rw [c.rl], by rw [c.rl], by rw [c.rl], by rw [c.rl], ?_⟩,
      c.w.weaken fun _ hx => wall_pflFoot pf hi hx, md.1, md.2, h⟩
    rw [c.rl]
    first
      | exact Nat.le_refl _
      | (rw [hL]
         exact sub_toNat_le (by u64_arith))

theorem book_token_frame {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {b : TxSlotBundle c metas signers ix w.progId 7}
    {i : Fin 7} {ds : List Nat} {u t post : SvmState} (nd : b.nonDup i = true)
    (pre : MemStackOr b.sPre u (b.inDirtyDataSlots [0, 1, 2]))
    (tail : MemStackOr t post (DirtyData b ds)) (_clean : i.val ∉ ([0, 1, 2] : List Nat))
    (cleanT : i.val ∉ ds) (sz : (b.acct i).data.size = 165)
    (wr : metaIsWritable metas (b.key i) = true)
    (ownerU : accOwner u (b.slotPtr i.val) = splTokenProgId)
    (lenT : t.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = 165)
    (ownerT : accOwner t (b.slotPtr i.val) = splTokenProgId) :
    BookKeyPres w.progId w.dexKey c (commitTx c metas signers post) (b.key i) := by
  have old := (b.slot_hdr_info_of_unchanged nd (b.hdr_unchanged_of_inDirtyDataSlots pre nd)).2.1.symm.trans ownerU
  have header : AccMemUnchanged post t (b.slotPtr i.val) 253 := fun _ hx =>
    mem_clean (ds1 := []) (tail.weaken fun _ => Or.inl ∘ Or.inl)
      (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i nd) nofun (Or.inl cleanT)
      (sz ▸ (by decide : 253 ≤ 88 + 165)) hx
  have valid := FrameAuto.slot_spanValid
    (FrameAuto.slot_base_span (b := b) (i := i) (w := 253)
      (Nat.le_trans (by decide) (Nat.le_add_left 10240 _))) nd
  have len := (header.readU64 (off := ABI.accDataLenOffset) valid (by decide)).trans lenT
  have own := (header.readPubkey (off := ABI.accOwnerOffset) valid (by decide)).trans ownerT
  have rd := TxCommitFrame.readback_of_fields ⟨nd, wr⟩ (own.trans old.symm)
    ((congrArg UInt64.toNat len).trans sz.symm)
  exact bookKey_of_sized (TypedToken2022Vault.token_slot_present sz) rd.lookup sz
    (rd.data_size_eq.trans sz) (by decide) (by decide)

structure BookFeeAccounting {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {w : TypedWorld} (b : TxSlotBundle c metas signers ix w.progId 7)
    (hCpi : VerifyCpiHandler) (t : SvmState) (ds : List Nat) : Prop where
  slots : ∀ j, j ∈ ds → j = 3 ∨ j = 5
  dexNe : b.key 0 ≠ w.dexKey → ∀ {post : SvmState} {ex : List Nat},
    MemStackOr t post (DirtyData b ex) → (∀ j ∈ ex, j < 3 ∨ j = 7) →
    (∀ j (hj : j < metas.length), j ∈ ds → (metas[j]'hj).key ≠ w.dexKey) ∨
    (∀ dA : ChainAcct, c.accts w.dexKey = some dA →
      ∃ d', (commitTx c metas signers post).accts w.dexKey = some d' ∧ d'.data = dA.data)
  foot : MemStackOr (b.sPreCpi hCpi) t (fun x =>
    (DirtyData b [0, 1, 2] x ∨ b.inDirtySlots ds x) ∨ x.toNat < ACC_MEM_LO.toNat)
  tokens : ∀ {post : SvmState} {ex : List Nat}, MemStackOr t post (DirtyData b ex) →
    (∀ j ∈ ex, j < 3 ∨ j = 7) → ∀ j (hj : j < metas.length), j ∈ ds →
      BookKeyPres w.progId w.dexKey c (commitTx c metas signers post) (metas[j]'hj).key


end Percolator.Verify.TypedMarketBookT2FeeAux

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketBookT2FeeAux."
