import LeanSVM.Verify.SeparationFrameTactic
import Percolator.Verify.AbstractVaultOpenDispatch

/-! A single market path can be certified from account reads across the pending-share write.
    The same frame transports active prices and terminal status with no oracle premise. -/

namespace Percolator.Verify.AbstractVaultWithdrawWitness
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.MathSpecs Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultWithdrawFull
open Percolator.Verify.TypedVaultSpotAlignedSufficiency Percolator.Verify.AbstractVaultOpenDispatch
open Percolator.Verify.AbstractVaultAmmRewards (pvAmmSlotPtr)

abbrev Pending (q : Ptr) (s t : SvmState) := MemStackOr s t (fun x => inSpan q 8 x)

def Clear (q p : Ptr) (n : Nat) :=
  STACK_MEM_HI.toNat ≤ p.toNat ∧ p.toNat + n < 2 ^ 64 ∧ (p.toNat + n ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat)

instance (q p n) : Decidable (Clear q p n) := by
  unfold Clear
  infer_instance

theorem Clear.mem {q p n} (h : Clear q p n) : inAccMem p n := ⟨h.1, h.2.1⟩

theorem Clear.av {q p n} (h : Clear q p n) : ∀ x, inSpanNat p n x → ¬ inSpan q 8 x := by
  intro x hx bad
  have := h.2.2
  change q.toNat ≤ x.toNat ∧ x.toNat < q.toNat + 8 at bad
  unfold inSpanNat at hx
  omega

variable {q : Ptr} {s w : SvmState}

theorem r8 (f : Pending q s w) (p : Ptr) (v : UInt8)
    (hp : Clear q p 1 := by decide) (hv : s.readU8 p = v := by decide +kernel) : w.readU8 p = v :=
  (readU8_outside_writes f hp.mem hp.av).trans hv

theorem r32 (f : Pending q s w) (p : Ptr) (v : UInt32)
    (hp : Clear q p 4 := by decide) (hv : s.readU32 p = v := by decide +kernel) : w.readU32 p = v :=
  (readU32_outside_writes f hp.mem hp.av).trans hv

theorem r64 (f : Pending q s w) (p : Ptr) (v : UInt64)
    (hp : Clear q p 8 := by decide) (hv : s.readU64 p = v := by decide +kernel) : w.readU64 p = v :=
  (readU64_outside_writes f hp.mem hp.av).trans hv

theorem key (f : Pending q s w) (p r : Ptr)
    (hp : Clear q p 32 := by decide) (hr : Clear q r 32 := by decide)
    (he : readPubkey s p = readPubkey s r := by decide +kernel) : readPubkey w p = readPubkey w r := by
  rw [readPubkey_outside_writes f hp.mem hp.av, readPubkey_outside_writes f hr.mem hr.av, he]

private theorem headerField {a : Ptr} (ha : Clear q a 88) (off len : UInt64)
    (fit : off.toNat + len.toNat ≤ 88) :
    inAccMem (a + off) len.toNat ∧ Avoids (a + off) len (fun x => inSpan q 8 x) :=
  ⟨inAccMem_sub ha.mem fit, fun x hx => ha.av x
    (SeparationFrameTactic.inSpanNat_of_bound_check ha.mem.2 (decide_eq_true fit) hx)⟩

theorem cursor (f : Pending q s w) (a len nxt : UInt64)
    (ha : Clear q a 88 := by decide)
    (nd : s.readU8 a = ABI.nonDupMarker := by decide +kernel)
    (hlength : s.readU64 (a + ABI.accDataLenOffset) = len := by decide +kernel)
    (eq : a + ((len + ABI.accStrideRoundAdd) &&& ABI.align8Mask) = nxt := by decide) :
    AccountView.nextCursor a w = .ok nxt w := by
  have marker := headerField ha 0 1 (by decide)
  rw [UInt64.add_zero] at marker
  have size := headerField ha ABI.accDataLenOffset 8 (by decide)
  have m := (readU8_outside_writes f marker.1 marker.2).trans nd
  have l := (readU64_outside_writes f size.1 size.2).trans hlength
  simp only [AccountView.nextCursor, rawLoadU8, rawLoadU64, Bind.bind, Pure.pure, SolanaM.bind,
    SolanaM.pure, m, l, beq_self_eq_true, ↓reduceIte, eq]

theorem oneMarket {a : Accs} {m : AccountView} (amm feed : AccountView) (next : Ptr)
    (hm : Clear (a.vault.dataPtr + PvOff.totalPendingShares) m 88)
    (hf : Clear (a.vault.dataPtr + PvOff.totalPendingShares) feed 88)
    (reads : ∀ t, Pending (a.vault.dataPtr + PvOff.totalPendingShares) s t →
      OpenHeader a.vault.dataPtr a.vaultPfl amm t ∧
      readPubkey t a.vaultPfl.keyPtr = readPubkey t (a.vault.dataPtr + PvOff.vaultPortfolio) ∧
      t.readU64 (a.vaultPfl + ABI.accDataLenOffset) = PflOff.size ∧
      m.nextCursor t = .ok amm t ∧ amm.nextCursor t = .ok feed t ∧ feed.nextCursor t = .ok next t)
    (pair : ∀ t, Pending (a.vault.dataPtr + PvOff.totalPendingShares) s t →
      PairAccepted a.vault.dataPtr amm.dataPtr a.percProg m feed s.slot s.unixTimestamp true t) :
    WithdrawSafety a [m] 14 s := by
  apply SpotAlignedReads.withdrawSafety (amm := amm) (feedStart := feed) (feeds := [feed])
  refine ⟨Nat.le_refl 1, by exact (by decide : 1 ≤ MAX_LEGS.toNat), rfl, rfl, fun t f => (reads t f).1,
    fun t f => (reads t f).2.1, fun t f => (reads t f).2.2.1,
    fun t f => ⟨rfl, hm.mem, amm, (reads t f).2.2.2.1, rfl⟩, fun t f => (reads t f).2.2.2.2.1,
    fun t f => ⟨rfl, hf.mem, next, (reads t f).2.2.2.2.2, trivial⟩, ?_⟩
  rintro _ f ⟨_, _, rfl⟩ j t st
  exact ⟨pair t (f.trans_same (st.frame.weaken fun _ bad => bad.elim)), trivial⟩

/-- Sparse serialized fixture: vault at `0x400000000`, portfolio at `0x400000400`,
    market at `0x400004000`, matcher at `0x400006a30`, and Pyth feed at `0x4000099d0`.
    The Pyth price is one with exponent zero, giving an E6 price of one million and zero confidence. -/
private def spotWitnessMem (p : Ptr) : UInt8 :=
  ([ (17179870288, 208), (17179870289, 3), (17179870400, 1), (17179885568, 255),
     (17179885648, 208), (17179885649, 1), (17179885656, 77), (17179885657, 75),
     (17179885658, 84), (17179885659, 80), (17179885736, 64), (17179885737, 66),
     (17179885738, 15), (17179896368, 255), (17179896448, 64), (17179896449, 7),
     (17179896456, 77), (17179896457, 82), (17179896458, 69), (17179896459, 84),
     (17179896625, 1), (17179896840, 1), (17179908560, 255), (17179908640, 133),
     (17179908648, 34), (17179908649, 241), (17179908650, 35), (17179908651, 99),
     (17179908652, 157), (17179908653, 126), (17179908654, 244), (17179908655, 205),
     (17179908688, 1), (17179908721, 1) ] : List (Ptr × UInt8)).lookup p |>.getD 0

private def spotWitnessState : SvmState := { mem := spotWitnessMem, stackSp := 4096 }

private def spotWitnessAccs : Accs :=
  ⟨0x400000000, 0, 0, 0, 0, 0x400000400, 0, 0, 0, 0, 0x400002000⟩

private abbrev Frame := Pending 0x400000180 spotWitnessState

private theorem matchKey (f : Frame w) (p r : Ptr)
    (hp : Clear 0x400000180 p 32 := by decide) (hr : Clear 0x400000180 r 32 := by decide)
    (he : readPubkey spotWitnessState p = readPubkey spotWitnessState r := by decide +kernel) :
    pubkeyEq p r w = .ok true w :=
  (pubkeyEq_ok_iff ..).mpr ⟨by simp [key f p r hp hr he], rfl⟩

private theorem oracle (f : Frame w) :
    OracleAdapter.parseOracleFeed 0x4000099d0 0x400006c30 0x400006c50 0x400006c70
      1 false false 0 0 0 w = .ok (1000000, 0) w := by
  unfold OracleAdapter.parseOracleFeed
  simp [AccountView.keyPtr, AccountView.ownerPtr, AccountView.dataPtr, AccountView.dataLen,
    ABI.accKeyOffset, ABI.accOwnerOffset, ABI.accDataOffset, ABI.accDataLenOffset,
    OracleAdapter.FEED_CUSTOM, OracleAdapter.FEED_PYTH_V2, OracleAdapter.PythOff.minSize,
    OracleAdapter.PythOff.verLevel, OracleAdapter.PythOff.price, OracleAdapter.PythOff.conf,
    OracleAdapter.PythOff.expo, OracleAdapter.PythOff.publishTime, OracleAdapter.PythOff.postedSlot,
    OracleAdapter.DISC_PYTH_V2, show OracleAdapter.pow10Loop 1 6 = 1000000 from by simp [OracleAdapter.pow10Loop],
    MAX_PRICE, loadU64, rawLoadU64, loadU32, rawLoadU32, loadU8, rawLoadU8,
    Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require, SolanaM.pure,
    matchKey f 0x4000099d8 0x400006c30, matchKey f 0x4000099f8 0x400006c50,
    r64 f 0x400009a20 133, r64 f 0x400009a28 14840625886530892066,
    r8 f 0x400009a50 1, r64 f 0x400009a71 1, r64 f 0x400009a79 0,
    r32 f 0x400009a81 0, r64 f 0x400009a85 0, r64 f 0x400009aa5 0]

private theorem active (f : Frame w) :
    ActiveAligned 0x400000058 0x400006a88 0x400002000 0x400004000 0x4000099d0 0 0 true w 0 1000000 0 := by
  refine ⟨⟨r8 f 0x400004000 255, key f 0x400004028 0x400002008, r64 f 0x400004050 464,
    r32 f 0x400004058 MAGIC_MARKET, key f 0x400004068 0x400000080⟩, r8 f 0x40000405c 0,
    r8 f 0x4000099d0 255, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, r64 f 0x4000040a8 1000000⟩
  · change 1 ≤ (w.readU8 0x400006b31).toUInt64 ∧ (w.readU8 0x400006b31).toUInt64 ≤ MAX_LEGS
    rw [r8 f 0x400006b31 1]
    decide
  · change OracleAmmMatcher.findAmmMarketSlotLoop _ (w.readU64 0x400004060) 0
      (w.readU8 0x400006b31).toUInt64 w = _
    rw [r64 f 0x400004060 0, r8 f 0x400006b31 1]
    change OracleAmmMatcher.findAmmMarketSlotLoop 0x400006a88 0 0 1 w = _
    rw [OracleAmmMatcher.findAmmMarketSlotLoop]
    simp [loadU64, rawLoadU64, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure,
      OracleAmmMatcher.AmmOff.allowedMarkets, r64 f 0x400006b38 0]
  · change 0 < (w.readU8 0x400006b31).toUInt64
    rw [r8 f 0x400006b31 1]
    decide
  · change w.readU8 0x400006c08 ≠ _
    rw [r8 f 0x400006c08 1]
    decide
  · change OracleAdapter.parseOracleFeed 0x4000099d0 0x400006c30 0x400006c50 0x400006c70
      (w.readU8 0x400006c08) ((w.readU8 0x400006c09 &&& 1) != 0) false (w.readU64 0x400006c20) 0 0 w = _
    rw [r8 f 0x400006c08 1, r8 f 0x400006c09 0, r64 f 0x400006c20 0]
    exact oracle f
  · change floorMulDiv 1000000 (w.readU64 0x400006c28).toNat _ < _
    rw [r64 f 0x400006c28 0]
    decide
  · exact Nat.zero_le _

private theorem certified : WithdrawSafety spotWitnessAccs [0x400004000] 14 spotWitnessState := by
  refine oneMarket 0x400006a30 0x4000099d0 (0x4000099d0 + 10472) (by decide) (by decide) ?_ ?_
  · intro w f
    have hi : w.readU64 0x4000004c0 ≠ 0 := by rw [r64 f 0x4000004c0 1]
                                              decide
    exact ⟨⟨hi, r8 f 0x400006a30 255, key f 0x400006a38 0x4000004c8, key f 0x400006a58 0x400000100,
      r64 f 0x400006a80 1856, r32 f 0x400006a88 MAGIC_MRET⟩, key f 0x400000408 0x4000000a0, r64 f 0x400000450 976,
      cursor f 0x400004000 464 0x400006a30, cursor f 0x400006a30 1856 0x4000099d0,
      cursor f 0x4000099d0 133 _ (eq := rfl)⟩
  intro w f
  exact Or.inl ⟨0, 1000000, 0, active f, by constructor
                                            all_goals decide⟩

private theorem walk (f : Frame w) :
    pvDepositPairsLoop 0x400000058 0x400006a88 0x400002000
      0x400004000 0x4000099d0 1 0 0 true w = .ok () w := by
  have h := active f
  have ho := (pubkeyEq_ok_iff ..).mpr (show true = decide _ ∧ w = w from ⟨(decide_eq_true h.owner).symm, rfl⟩)
  have hd := (pubkeyEq_ok_iff ..).mpr (show true = decide _ ∧ w = w from ⟨(decide_eq_true h.dex).symm, rfl⟩)
  have magic := h.magic
  have parsed := h.parsed
  have typ := h.nonCustom
  have mx : w.readU64 (pvAmmSlotPtr 0x400006a88 0 + OracleAmmMatcher.AmmSlotOff.maxConfBps) = 0 :=
    r64 f 0x400006c28 0
  dsimp only [pvAmmSlotPtr] at parsed typ mx
  have test : pvDepositPairAligned 0x400000058 0x400006a88 0x400002000 0x400004000 0x4000099d0
      0 0 true w = .ok () w := by
    simp only [MktOff.magic, Market.magicOff, UInt64.add_zero] at magic
    simp only [pvDepositPairAligned, PercolatorVault.requireNonDup, AccountView.dataLen, loadU8, loadU32,
      loadU64, rawLoadU8, rawLoadU32, rawLoadU64, Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure,
      SolanaM.require, h.nonDup, h.feedNonDup, h.len, magic, ho, hd, h.status, h.found, parsed,
      Bool.not_true, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, UInt64.add_zero, MktOff.magic,
      Market.magicOff, show (STATUS_ACTIVE == STATUS_WINDDOWN || STATUS_ACTIVE == STATUS_RESOLVED) = false from rfl,
      h.count.1, h.count.2, decide_true, Bool.and_self, h.slotBound, bne_iff_ne.mpr typ, mx,
      show LeanSVM.Math.mulDiv64 1000000 0 BPS_DEN w = .ok 0 w from rfl, UInt64.le_refl, h.mark]
  rw [pvDepositPairsLoop]
  simp only [show (1 : UInt64) > 0 by decide, ↓reduceDIte, Bind.bind, SolanaM.bind, test,
    cursor f 0x400004000 464 0x400006a30, cursor f 0x4000099d0 133 (0x4000099d0 + 10472)]
  rw [pvDepositPairsLoop]
  rfl

/-- Concrete open-vault witness: positive IM, one active market, and a pinned Pyth price equal to the mark.
    The full framed safety contract holds for every stack-aligned caller with the required stack room. -/
theorem withdrawSafety_open_one_market_witness :
    ∃ (a : Accs) (m : AccountView) (s : SvmState),
      s.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.totalIm) > 0 ∧
      s.readU8 (AccountView.dataPtr m + MktOff.status) = STATUS_ACTIVE ∧
      s.readU64 (AccountView.dataPtr m + MktOff.markPrice) = 1000000 ∧
      OracleAdapter.parseOracleFeed 0x4000099d0 0x400006c30 0x400006c50 0x400006c70
        OracleAdapter.FEED_PYTH_V2 false false 0 0 0 s = .ok (1000000, 0) s ∧
      pvDepositPairsLoop (AccountView.dataPtr a.vault) 0x400006a88 a.percProg
        m 0x4000099d0 1 0 0 true s = .ok () s ∧
      StackRoom s 372 ∧ s.stackSp.toNat % 8 = 0 ∧ WithdrawSafety a [m] 14 s :=
  ⟨spotWitnessAccs, 0x400004000, spotWitnessState, by decide, by decide, by decide,
    oracle (MemStackOr.refl _ _), walk (MemStackOr.refl _ _), ⟨by decide, by decide⟩, by decide, certified⟩

end Percolator.Verify.AbstractVaultWithdrawWitness

namespace Percolator.Verify.AbstractVaultWithdrawFull
export Percolator.Verify.AbstractVaultWithdrawWitness (withdrawSafety_open_one_market_witness)
end Percolator.Verify.AbstractVaultWithdrawFull

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultWithdrawWitness."
