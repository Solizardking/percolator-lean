import Percolator.Verify.AbstractLiqMultiMode1C
namespace Percolator.Verify.AbstractLiqMultiMode1D
open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxForward Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
  AbstractWindDownAndLiveness AbstractLiqForwardHelpers AbstractLiqMultiExistsA AbstractLiqMultiExistsB
  AbstractLiqMultiExistsJ LeanSVM.Input LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.ConstructiveChainAuto
  AbstractLiqMode1ChainA
open LeanSVM.Verify.FrameAuto (slotSize)
attribute [local irreducible] serializeTx
/-- Shared Mode-1 two-leg witness core bundling all 10-account serialization, clock, frame,
coherence, sibling-market, and guard proofs reused across concrete Mode-1 witnesses. -/
structure TwoLegMode1Core {c : Chain} {metas : List TxAccMeta} {koKey pid : Pubkey}
    (S : LocalTxSetup c metas [koKey] liqMode1Ix pid) (hml : metas.length = 10)
    (slot : UInt64) (D : Dex) (M0 M1 : Market) (H HK : PortfolioHeader) (L0 L1 : Leg) where
  (clk : SvmState)
  (qf : AbstractTradeWire3.QuadFrame (S.slots.dataPtr 0) (S.slots.dataPtr 1) (S.slots.dataPtr 2) (S.slots.dataPtr 7))
  (clock : Core.Kernels.getClockSlot S.slots.sPre = .ok slot clk) (spClk : clk.stackSp = STACK_MEM_HI - 40)
  (ctx : Ctx clk clk (S.slots.dataPtr 0) (S.slots.dataPtr 1) (S.slots.dataPtr 2)
    (legPtrAt (S.slots.dataPtr 2) 0) D M0 H L0)
  (kctx : Ctx clk clk (S.slots.dataPtr 0) (S.slots.dataPtr 1) (S.slots.dataPtr 7)
    (legPtrAt (S.slots.dataPtr 7) 0) D M0 HK zeroLeg)
  (leg1Eq : Leg.read clk (legPtrAt (S.slots.dataPtr 2) 1) = L1)
  (legZ : ∀ j : UInt64, j.toNat < 8 → 2 ≤ j.toNat → Leg.read clk (legPtrAt (S.slots.dataPtr 2) j) = zeroLeg)
  (legsK : ∀ j : UInt64, j.toNat < 8 → Leg.read clk (legPtrAt (S.slots.dataPtr 7) j) = zeroLeg)
  (unpack : Core.TradeAndLiqOps.LiquidateBaseAccs.unpack ACC_MEM_LO S.slots.sPre =
    .ok (S.slots.slotPtr 0, S.slots.slotPtr 1, S.slots.slotPtr 2, S.slots.slotPtr 3,
      S.slots.slotPtr 4, S.slots.slotPtr 5, S.slots.slotPtr 6, ixSlice S.slots, S.slots.progIdPtr) S.slots.sPre)
  (num : Input.numAccounts ACC_MEM_LO S.slots.sPre = .ok 10 S.slots.sPre)
  (mode : loadOptU8 (ixSlice S.slots).ptr (ixSlice S.slots).len 1 S.slots.sPre = .ok 1 S.slots.sPre)
  (qty : loadOptU64 (ixSlice S.slots).ptr (ixSlice S.slots).len 2 S.slots.sPre = .ok 0 S.slots.sPre)
  (checks : AbstractLiqMode1Base.checkDMP (S.slots.slotPtr 0) (S.slots.slotPtr 1)
    (S.slots.slotPtr 2) S.slots.progIdPtr S.slots.sPre = .ok () S.slots.sPre)
  (marketDex : Market.require_dex (S.slots.dataPtr 1) (AccountView.keyPtr (S.slots.slotPtr 0))
    PErr.dexMismatch S.slots.sPre = .ok () S.slots.sPre)
  (victimDex : PortfolioHeader.require_dex (S.slots.dataPtr 2)
    (AccountView.keyPtr (S.slots.slotPtr 0)) PErr.dexMismatch S.slots.sPre = .ok () S.slots.sPre)
  (vaultMint : checkDexVaultAndMint (S.slots.dataPtr 0) (S.slots.slotPtr 4) (S.slots.slotPtr 5)
    (S.slots.slotPtr 6) S.slots.sPre = .ok () S.slots.sPre)
  (distinct : requireKeyNe (AccountView.keyPtr (S.slots.slotPtr 3))
    (AccountView.keyPtr (S.slots.slotPtr 5)) PErr.aliasedAccounts S.slots.sPre = .ok () S.slots.sPre)
  (statusRead : Market.get_status (S.slots.dataPtr 1) S.slots.sPre = .ok STATUS_ACTIVE S.slots.sPre)
  (oracle : checkOracleFresh (S.slots.dataPtr 1) slot clk = .ok () clk)
  (scan : findLegLoop (S.slots.dataPtr 2) M0.marketId 0 clk = .ok 0 clk)
  (marketKey : Leg.require_market (legPtrAt (S.slots.dataPtr 2) 0)
    (AccountView.keyPtr (S.slots.slotPtr 1)) PErr.marketMismatch clk = .ok () clk)
  (guards : ∀ u, MemStackOr clk u (Op17Wall (S.slots.dataPtr 0) (S.slots.dataPtr 1)
      (S.slots.dataPtr 2) (legPtrAt (S.slots.dataPtr 2) 0)) →
    AccountView.nextCursor (S.slots.slotPtr 6) u = .ok (S.slots.slotPtr 7) u ∧
    AccountView.nextCursor (S.slots.slotPtr 7) u = .ok (S.slots.slotPtr 8) u ∧
    (if (if (10 : UInt64) > 9 then (10 : UInt64) - 9 else 0) > 0
      then AccountView.nextCursor (S.slots.slotPtr 8) else pure 0) u = .ok (S.slots.slotPtr 9) u ∧
    AbstractLiqMode1Base.TakerGuards (S.slots.slotPtr 0) (S.slots.slotPtr 2) (S.slots.slotPtr 7)
      (S.slots.slotPtr 8) S.slots.progIdPtr u)
  (pubkeys : ∀ u, MemStackOr clk u (AbstractTradeWire3.QuadWall (S.slots.dataPtr 0)
      (S.slots.dataPtr 1) (S.slots.dataPtr 2) (S.slots.dataPtr 7)) →
    readPubkey u (AccountView.ownerPtr (S.slots.slotPtr 1)) = readPubkey u S.slots.progIdPtr ∧
    u.readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset) = Market.size ∧
    readPubkey u (AccountView.keyPtr (S.slots.slotPtr 1)) = L0.market)
  (nonzero : S.slots.slotPtr 1 ≠ 0) (keyValid : SpanValid (AccountView.keyPtr (S.slots.slotPtr 1)) 32)
  (keyDisj : spansDisjoint (AccountView.keyPtr (S.slots.slotPtr 1)) 32 (S.slots.dataPtr 7) PflOff.size)
  (mktHdr : ∀ x, (inSpan (AccountView.keyPtr (S.slots.slotPtr 1)) 32 x ∨
      inSpan (AccountView.ownerPtr (S.slots.slotPtr 1)) 32 x ∨
      inSpan (S.slots.slotPtr 1 + ABI.accDataLenOffset) 8 x ∨ inSpan S.slots.progIdPtr 32 x) →
    ¬ Op17Wall (S.slots.dataPtr 0) (S.slots.dataPtr 1) (S.slots.dataPtr 2) (legPtrAt (S.slots.dataPtr 2) 0) x)
  (mktHdrValid : SpanValid (AccountView.keyPtr (S.slots.slotPtr 1)) 32 ∧
    SpanValid (AccountView.ownerPtr (S.slots.slotPtr 1)) 32 ∧
    SpanValid (S.slots.slotPtr 1 + ABI.accDataLenOffset) 8 ∧ SpanValid S.slots.progIdPtr 32)
  (coherent : PortfolioMarginCoherent clk (S.slots.dataPtr 2))
  (equityBreach : portfolioEquityNat clk (S.slots.dataPtr 2) < portfolioMmNat clk (S.slots.dataPtr 2))
  (cnt : activeLegCount clk (S.slots.dataPtr 2) = 2)
  (siblings : ∀ j : UInt64, j.toNat < 8 → j ≠ 0 →
    let lj := Leg.read clk (legPtrAt (S.slots.dataPtr 2) j)
    lj.active ≠ 0 → lj.side ≠ SIDE_FLAT →
    SiblingMarketAt (S.slots.dataPtr 0) (S.slots.dataPtr 1) (S.slots.dataPtr 2) (S.slots.slotPtr 1)
      S.slots.progIdPtr slot (S.slots.slotPtr 9) (if (10 : UInt64) > 9 then (10 : UInt64) - 9 else 0) 0 j clk)
  (hkLegs : ∀ j : UInt64, j.toNat < 8 → (Leg.read clk (legPtrAt (S.slots.dataPtr 7) j)).active = 0 ∨
    (Leg.read clk (legPtrAt (S.slots.dataPtr 7) j)).side = SIDE_FLAT)
  (parse : Input.parseIxOnly ACC_MEM_LO S.slots.sPre =
    .ok (10, S.slots.slotPtr 0, ixSlice S.slots, S.slots.progIdPtr) S.slots.sPre)
  (ixLen : 1 ≤ (ixSlice S.slots).len.toNat) (opcode : S.slots.sPre.readU8 (ixSlice S.slots).ptr = 12)
theorem bundle_slot_sz {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) {j : Fin n} {a : ChainAcct}
    (h : c.accts (b.key j) = some a) {sz : Nat} (hsz : a.data.size = sz) : sz ≤ (b.acct j).data.size := by
  rw [slot_acct b (i := j) h, hsz]
  exact Nat.le_refl _
theorem bundle_readStruct {c metas sg ix pid n α} {b : TxSlotBundle c metas sg ix pid n}
    (facts : ∀ j : Fin n, SlotFacts b j.val j.isLt) (codec : TypedStructCodec α) {j : Fin n} {a : ChainAcct}
    (h : c.accts (b.key j) = some a) (hfit : codec.size.toNat ≤ (b.acct j).data.size)
    {v : α} (hv : codec.readBytes a.data = v) : codec.read b.sPre (b.dataPtr j.val) = v :=
  ((facts j).readStruct codec hfit).trans ((slot_acct b (i := j) h).symm ▸ hv)
theorem bundle_readLeg {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n)
    {i : Fin n} (hnd : b.nonDup i = true) {a : ChainAcct} (ha : c.accts (b.key i) = some a)
    (hfit : portfolioLayout.totalSize.toNat ≤ (b.acct i).data.size) {j : UInt64} (hj : j.toNat < 8) :
    Leg.read b.sPre (legPtrAt (b.dataPtr i.val) j) = portfolioLayout.readSlotBytes a.data j.toNat := by
  simpa only [TypedArrayAuto.ArrayLayout.elemPtr_eq_slotAddr, UInt64.ofNat_toNat, slot_acct b (i := i) ha] using!
    TypedArrayAuto.StructArrayLens.readElem_serializeTx_codec (L := legLayout) portfolioLayout.elem b hnd hfit
      (by decide) hj
theorem bundle_cursor_readback012 {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n)
    (nd : ∀ j : Fin n, b.nonDup j = true) {t : SvmState} (w0 : MemStackOr b.sPre t (b.inDirtyDataSlots [0, 1, 2]))
    (k : Fin n) (hk : k.val < b.specs.length) :
    AccountView.nextCursor (b.slotPtr k.val) t = .ok (b.slotPtr (k.val + 1)) t ∧
    (t.mem (b.slotPtr k.val) = ABI.nonDupMarker ↔ (b.specs[k.val]'hk).isDup = false) := by
  have h := MemStackOr.validInput_cursor_readback b.validInput w0 (idx := k.val) hk fun x hx => by
    have hnd : (b.specs[k.val]'hk).isDup = false := b.hNonDup k (nd k)
    have hs : accHeaderSize (b.specs[k.val]'hk) = 88 := by
      simp only [accHeaderSize, hnd, Bool.false_eq_true, ↓reduceIte]
    exact hdr_disj_dirty b (nd k) [0, 1, 2] x (hs ▸ hx)
  exact ⟨h.1, h.2.2.2.1⟩
theorem bundle_ctx_clk {sIn t : SvmState} {d m p lp : Ptr} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (f : Frame d m p lp) (hm : MemStackOr sIn t (fun _ => False))
    (rd : Dex.read sIn d = D) (rm : Market.read sIn m = M) (rh : PortfolioHeader.read sIn p = H)
    (rl : Leg.read sIn lp = L) : Ctx t t d m p lp D M H L :=
  let c := Ctx.stackOnly ⟨rd, rm, rh, rl, MemStackOr.refl _ _⟩ f hm
  ⟨c.rd, c.rm, c.rh, c.rl, MemStackOr.refl _ _⟩
/-- Cursor advances and keeper-side taker guards of the two-leg Mode-1 bundle after target-wall writes. -/
theorem twoLegMode1_guards {c : Chain} {metas : List TxAccMeta} {koKey pid : Pubkey}
    (S : LocalTxSetup c metas [koKey] liqMode1Ix pid) (hml : metas.length = 10)
    {HK : PortfolioHeader} {kpAcct : ChainAcct} {clk t : SvmState}
    (hkp : c.accts (S.slots.key ⟨7, by omega⟩) = some kpAcct) (hKoKey : S.slots.key ⟨8, by omega⟩ = koKey)
    (wr7 : metaIsWritable metas (S.slots.key ⟨7, by omega⟩) = true) (hOwn : kpAcct.owner = pid)
    (hSz : kpAcct.data.size = portfolioLayout.totalSize.toNat) (hRdHK : PortfolioHeader.readBytes kpAcct.data = HK)
    (hMagic : byteArrayReadU32 kpAcct.data 0 = MAGIC_PORTFOLIO)
    (hDex : HK.dex = S.slots.key ⟨0, by omega⟩) (hOwner : HK.owner = S.slots.key ⟨8, by omega⟩)
    (pfK : PFrame (S.slots.dataPtr 0) (S.slots.dataPtr 1) (S.slots.dataPtr 7))
    (rhK : PortfolioHeader.read clk (S.slots.dataPtr 7) = HK)
    (disj7 : ∀ x, inSpan (S.slots.dataPtr 7) PflOff.size x → ¬ Op17Wall (S.slots.dataPtr 0)
      (S.slots.dataPtr 1) (S.slots.dataPtr 2) (legPtrAt (S.slots.dataPtr 2) 0) x)
    (hW : MemStackOr clk t (Op17Wall (S.slots.dataPtr 0) (S.slots.dataPtr 1) (S.slots.dataPtr 2)
      (legPtrAt (S.slots.dataPtr 2) 0)))
    (w0 : MemStackOr S.slots.sPre t (S.slots.inDirtyDataSlots [0, 1, 2])) :
    AccountView.nextCursor (S.slots.slotPtr 6) t = .ok (S.slots.slotPtr 7) t ∧
    AccountView.nextCursor (S.slots.slotPtr 7) t = .ok (S.slots.slotPtr 8) t ∧
    (if (if (10 : UInt64) > 9 then (10 : UInt64) - 9 else 0) > 0
      then AccountView.nextCursor (S.slots.slotPtr 8) else pure 0) t = .ok (S.slots.slotPtr 9) t ∧
    AbstractLiqMode1Base.TakerGuards (S.slots.slotPtr 0) (S.slots.slotPtr 2) (S.slots.slotPtr 7)
      (S.slots.slotPtr 8) S.slots.progIdPtr t := by
  let b := S.slots
  have nd : ∀ j : Fin metas.length, b.nonDup j = true := S.nonDup
  have ndI (k : Nat) (hk : k < metas.length := by omega) : b.nonDup ⟨k, hk⟩ = true := nd ⟨k, hk⟩
  have facts (j : Fin metas.length) := S.facts j.val j.isLt
  have ak := slot_acct b (i := ⟨7, by omega⟩) hkp
  have hSpecs : 10 ≤ b.specs.length := by
    simp only [TxSlotBundle.specs, txAccSpecs_length]
    omega
  have hu (j : Fin metas.length) := b.hdr_unchanged_of_inDirtyDataSlots w0 (nd j)
  have info (j : Fin metas.length) := b.slot_hdr_info_of_unchanged (nd j) (hu j)
  have hv88 (j : Fin metas.length) : SpanValid (b.slotPtr j.val) 88 := by
    simpa only [u64_add_0] using slotHdrSpan b facts j (off := 0) (w := 88) (by decide)
  have curs (k : Nat) (hk : k < metas.length) (hk2 : k < b.specs.length := by omega) :=
    bundle_cursor_readback012 b nd w0 ⟨k, hk⟩ hk2
  have hrT : PortfolioHeader.read t (b.dataPtr 7) = HK :=
    (Percolator.Verify.TypedLiqId.pfl_read_frame pfK hW disj7).1.trans rhK
  have inf7 := info ⟨7, by omega⟩
  rw [ak] at inf7
  have mag7 : t.readU32 (b.dataPtr 7) = MAGIC_PORTFOLIO := by
    have mag0 : (PortfolioHeader.read t (b.dataPtr 7)).magic = MAGIC_PORTFOLIO :=
      ((congrArg PortfolioHeader.magic hrT).trans (congrArg PortfolioHeader.magic hRdHK.symm)).trans hMagic
    simpa only [PortfolioHeader.read, PortfolioHeader.magicOff, u64_add_0] using mag0
  refine ⟨(curs 6 (by omega)).1, (curs 7 (by omega)).1, (curs 8 (by omega)).1,
    (requireNonDup_ok_iff ..).mpr ⟨(curs 7 (by omega)).2.mpr (b.hNonDup ⟨7, by omega⟩ (ndI 7)), rfl⟩,
    (requireNonDup_ok_iff ..).mpr ⟨(curs 8 (by omega)).2.mpr (b.hNonDup ⟨8, by omega⟩ (ndI 8)), rfl⟩,
    (requireSigner_ok_iff ..).mpr ⟨fun hz => (facts ⟨8, by omega⟩).signer_ne (List.mem_singleton.mpr hKoKey)
      (((hu ⟨8, by omega⟩).readU8 (off := ABI.accIsSignerOffset) (hv88 ⟨8, by omega⟩) (by decide)).trans hz), rfl⟩,
    (requireWritable_ok_iff ..).mpr ⟨fun hz => (facts ⟨7, by omega⟩).writable_ne wr7
      (((hu ⟨7, by omega⟩).readU8 (off := ABI.accIsWritableOffset) (hv88 ⟨7, by omega⟩) (by decide)).trans hz), rfl⟩,
    (requireKeyNe_ok_iff ..).mpr
      ⟨fun eq => b.key_ne (i := ⟨2, by omega⟩) (j := ⟨7, by omega⟩) (by simp) (ndI 2) (ndI 7)
        ((info ⟨2, by omega⟩).1.symm.trans (eq.trans (info ⟨7, by omega⟩).1)), rfl⟩,
    bind_step (fwd_checkOwned _ _ _ _ (inf7.2.1.trans (hOwn.trans (bundle_progId_stable b w0 (ndI 7)).symm))
      (inf7.2.2.1.trans (by rw [hSz, portfolioLayout_totalSize, UInt64.ofNat_toNat]))).run
      (fwd_checkMagic _ _ _ _ mag7).run,
    (PortfolioHeader.require_dex_ok_iff ..).mpr
      ⟨(congrArg PortfolioHeader.dex hrT).trans (hDex.trans (info ⟨0, by omega⟩).1.symm), rfl⟩,
    (PortfolioHeader.require_owner_ok_iff ..).mpr
      ⟨(congrArg PortfolioHeader.owner hrT).trans (hOwner.trans (info ⟨8, by omega⟩).1.symm), rfl⟩⟩
end Percolator.Verify.AbstractLiqMultiMode1D
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMultiMode1D."
