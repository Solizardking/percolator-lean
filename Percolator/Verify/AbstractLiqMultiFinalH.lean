import Percolator.Verify.AbstractLiqMultiFinalG
namespace Percolator.Verify.AbstractLiqMultiFinalH
open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs TypedGeneralLiveness
  AbstractLiqMultiExistsA AbstractLiqMultiCoverC AbstractKernelInvPfl LeanSVM.Verify.TxForward AbstractLiqMultiMode1C
  AbstractLiqMode1ChainA AbstractLiqMultiFinalA
namespace Mode1KernelWitness
def mwSlot : UInt64 := 100
private def mwPid : Pubkey := TypedChainComposition.concreteTypedWorld.progId
private def mwDexKey : Pubkey := TypedChainComposition.concreteTypedWorld.dexKey
private def mwVaultKey : Pubkey := TypedChainComposition.concreteTypedWorld.vaultKey
private def dexPs : List WitnessAuto.BufPiece :=
  [.u32 MAGIC_DEX, .u8 0, .u8 255, .zeros 2, .pub mwMintKey, .pub mwVaultKey,
   .zeros 16, .word 1120, .word 100, .zeros 8, .word 1000, .zeros 8, .word 20]
private def mktPs (mid : UInt64) : List WitnessAuto.BufPiece :=
  [.u32 MAGIC_MARKET, .zeros 4, .word mid, .pub mwDexKey, .zeros 32, .word 100, .word mwSlot,
   .zeros 16, .word 10, .zeros 8, .word 200, .word 100, .word 100, .zeros 24, .word 1000, .zeros 8, .word 5,
   .zeros 8, .word POS_SCALE, .word POS_SCALE, .word POS_SCALE, .word POS_SCALE,
   .word ADL_ONE, .word ADL_ONE, .word K_SCALE, .word K_SCALE, .zeros 16, .word 1, .word 100,
   .zeros 96, .word 10, .zeros 56]
private def legPs (side : UInt8) (mid : UInt64) (mkt : Pubkey)
    (entryK posPnl lockedMm : UInt64) : List WitnessAuto.BufPiece :=
  [.u8 1, .u8 side, .u8 0, .u8 1, .zeros 4, .word mid, .pub mkt, .word POS_SCALE, .word entryK,
   .word posPnl, .word 100, .word 100, .word mwSlot, .word lockedMm]
private def pflPs : List WitnessAuto.BufPiece :=
  [.u32 MAGIC_PORTFOLIO, .u8 2, .zeros 3, .word 1, .word 110, .pub mwDexKey, .pub mwOwnerKey,
   .word 10, .word 200, .word 200, .zeros 32] ++
  legPs SIDE_LONG 1 mwM0Key 210000 5 10 ++
  legPs SIDE_SHORT 2 mwM1Key K_SCALE 0 100 ++
  [.zeros 624]
private def kpPs : List WitnessAuto.BufPiece :=
  [.u32 MAGIC_PORTFOLIO, .zeros 4, .word 2, .zeros 8, .pub mwDexKey, .pub mwKoKey,
   .word 1000, .zeros 880]
private def tokPs (amt : UInt64) : List WitnessAuto.BufPiece :=
  [.pub mwMintKey, .pub mwVaultKey, .word amt, .zeros 36, .u8 1, .zeros 56]
private def mintPs : List WitnessAuto.BufPiece := [.zeros 45, .u8 1, .zeros 36]
private def mwDexAcct : ChainAcct := WitnessAuto.mkAcct mwDexKey mwPid 1 (WitnessAuto.baOfPieces dexPs)
private def mwM0Acct : ChainAcct := WitnessAuto.mkAcct mwM0Key mwPid 1 (WitnessAuto.baOfPieces (mktPs 1))
private def mwM1Acct : ChainAcct := WitnessAuto.mkAcct mwM1Key mwPid 1 (WitnessAuto.baOfPieces (mktPs 2))
private def mwPflAcct : ChainAcct := WitnessAuto.mkAcct mwPflKey mwPid 1 (WitnessAuto.baOfPieces pflPs)
private def mwKpAcct : ChainAcct := WitnessAuto.mkAcct mwKpKey mwPid 1 (WitnessAuto.baOfPieces kpPs)
private def mwEmptyAcct (k : Pubkey) : ChainAcct :=
  WitnessAuto.mkAcct k splTokenProgId 1
    (if k = mwMintKey then WitnessAuto.baOfPieces mintPs
     else if k = mwVaultKey then WitnessAuto.baOfPieces (tokPs 1120)
     else if k = mwLiqTokKey then WitnessAuto.baOfPieces (tokPs 0) else ByteArray.empty)
    (decide (k = splTokenProgId))
abbrev mwMetas : List TxAccMeta :=
  [⟨mwDexKey, true⟩, ⟨mwM0Key, true⟩, ⟨mwPflKey, true⟩, ⟨mwLiqTokKey, true⟩, ⟨mwMintKey, false⟩,
   ⟨mwVaultKey, true⟩, ⟨splTokenProgId, false⟩, ⟨mwKpKey, true⟩, ⟨mwKoKey, false⟩, ⟨mwM1Key, false⟩]
def mwChain : Chain :=
  WitnessAuto.mkChain mwSlot
    [mwDexAcct, mwM0Acct, mwPflAcct, mwEmptyAcct mwLiqTokKey, mwEmptyAcct mwMintKey,
     mwEmptyAcct mwVaultKey, mwEmptyAcct splTokenProgId, mwKpAcct, mwEmptyAcct mwKoKey, mwM1Acct]
def pre : SvmState := serializeTx mwChain mwMetas [mwKoKey] liqMode1Ix mwPid
def account (i : Nat) : AccountView := accPtr ACC_MEM_LO (txAccSpecs mwChain mwMetas [mwKoKey]) i
def portfolio : Ptr := AccountView.dataPtr (account 2)
def target (s : SvmState) : Leg := Leg.read s (legPtrAt portfolio 0)
def header (s : SvmState) : PortfolioHeader := PortfolioHeader.read s portfolio
def market (s : SvmState) : Market := Market.read s (AccountView.dataPtr (account 1))
abbrev FixtureFacts : Prop :=
  activeLegCount pre portfolio = 2 ∧
  legShortfallNat (header pre) (target pre) (market pre) = 0 ∧
  0 < (header pre).capital.toNat ∧ 0 < (target pre).lockedMm.toNat ∧
  0 < (target pre).posPnl.toNat ∧ 0 < (market pre).liqFeeBps.toNat ∧
  (target pre).entryK ≠ kSideOf (target pre) (market pre) ∧
  (target pre).posPnl.toNat < legLossNat (target pre) (market pre) ∧
  0 < (solventFree (header pre) (target pre) (market pre)).toNat ∧
  0 < (solventLock (header pre) (target pre) (market pre)).toNat ∧
  0 < (market pre).markPrice.toNat ∧ 0 < coverFeeNat (header pre) (target pre) (market pre) ∧
  portfolioEquityNat pre portfolio + legGainNat (target pre) (market pre) < portfolioMmNat pre portfolio
private def mwSpecs := txAccSpecs mwChain mwMetas [mwKoKey]
private def mwDpairs : List (List WitnessAuto.BufPiece × Nat × SerializedAccSpec) :=
  ([(dexPs, 136), (mktPs 1, 464), (pflPs, 976), (tokPs 0, 165), (mintPs, 82),
    (tokPs 1120, 165), ([], 0), (kpPs, 976), ([], 0), (mktPs 2, 464)].zip mwSpecs).map
    fun x => (x.1.1, x.1.2, x.2)
private def fastPre : SvmState :=
  WitnessAuto.fastSerializeTx mwChain mwSpecs mwDpairs 10 106800 liqMode1Ix mwPid
private theorem pre_eq_fastPre : pre = fastPre := by
  have hLenM : (mwMetas.zip mwSpecs).length = 10 := by decide
  refine WitnessAuto.fastSerializeMem_eq_serializeTx mwChain mwMetas [mwKoKey] liqMode1Ix mwPid mwSpecs mwDpairs 10
    106800 rfl (by decide) (fun j h1 h2 => ?_) (by decide) (by decide +kernel)
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => exact ⟨rfl, rfl, rfl⟩
  | n + 10 => exact absurd (hLenM ▸ h1) (by omega)
private theorem pre_all_facts : FixtureFacts ∧ (PflMmExactRead pre portfolio ∧
    (PortfolioHeader.read pre portfolio).totalMm.toNat = sumCachedMm pre portfolio ∧
    (PortfolioHeader.read pre portfolio).totalIm.toNat = sumCachedIm pre portfolio ∧
    ∀ j : Fin 8,
      let l := Leg.read pre (legPtrAt portfolio (UInt64.ofNat j.val))
      (l.active = 0 ∨ l.side = SIDE_FLAT ∨ l.rawBasis = 0 → l.lockedMm = 0 ∧ l.cachedMm = 0 ∧ l.cachedIm = 0) ∧
      (j.val ≠ 0 → l.cachedMm.toNat ≤ l.lockedMm.toNat + l.posPnl.toNat)) := by
  unfold FixtureFacts PflMmExactRead
  rw [pre_eq_fastPre]
  decide +kernel
/-- All three loss tiers are nonzero, the solvent remainder is nonzero, and the mark charges a fee. -/
theorem fixture_facts : FixtureFacts := pre_all_facts.1
abbrev Progress (t : SvmState) : Prop :=
  (target t).rawBasis.toNat < (target pre).rawBasis.toNat ∧
  (header t).totalMm.toNat < (header pre).totalMm.toNat ∧
  activeLegCount t portfolio < activeLegCount pre portfolio ∧
  splBalance t (account 5) = 1119 ∧ splBalance t (account 3) = 1
private def okProgress (s : SvmState) (_ : Unit) (t : SvmState) : Bool :=
  decide ((target t).rawBasis.toNat < (target s).rawBasis.toNat ∧
    (header t).totalMm.toNat < (header s).totalMm.toNat ∧
    activeLegCount t portfolio < activeLegCount s portfolio ∧
    splBalance t (account 5) = 1119 ∧ splBalance t (account 3) = 1)
def executionCheck : Bool := WitnessAuto.stepOkPred (Core.dispatch ACC_MEM_LO pre) (okProgress pre)
/-- Independent kernel evaluation of the real opcode-12 Mode-1 dispatch and positive SPL fee. -/
theorem execution_checked : executionCheck = true := by
  unfold executionCheck
  rw [pre_eq_fastPre]
  decide +kernel
theorem mode1_positive_fee_dispatch_witness :
    FixtureFacts ∧ ∃ t, Core.dispatch ACC_MEM_LO pre = .ok () t ∧ Progress t := by
  obtain ⟨⟨⟩, t, run, hPred⟩ := WitnessAuto.of_stepOkPred execution_checked
  exact ⟨fixture_facts, t, run, of_decide_eq_true hPred⟩
def sampled : SvmState :=
  match Core.Kernels.getClockSlot pre with
  | .ok _ t => t
  | .err _ t => t
private theorem pre_sampled_mem : MemStackOr pre sampled (fun _ => False) := by
  have hSp : pre.stackSp = STACK_MEM_HI := (congrArg SvmState.stackSp pre_eq_fastPre).trans rfl
  obtain ⟨r, t, exec, -⟩ := fwd_getClockSlot pre ⟨hSp.symm ▸ (by decide), hSp.symm ▸ (by decide)⟩
    (hSp.symm ▸ (by decide))
  simpa only [sampled, (AbstractTradeWire3.kernelClock_iff _ _ _).mpr exec.run] using exec.mem
private theorem pre_legs_valid : ∀ j : Fin 8, SpanValid (legPtrAt portfolio (UInt64.ofNat j.val)) Leg.size := by
  unfold SpanValid
  decide +kernel
private theorem sampled_hdr : PortfolioHeader.read sampled portfolio = PortfolioHeader.read pre portfolio :=
  PortfolioHeader.read_eq_of_memStackOr ⟨by decide +kernel, by decide +kernel⟩ pre_sampled_mem fun _ _ h => h
private theorem sampled_mkt :
    Market.read sampled (AccountView.dataPtr (account 1)) = Market.read pre (AccountView.dataPtr (account 1)) :=
  Market.read_eq_of_memStackOr ⟨by decide +kernel, by decide +kernel⟩ pre_sampled_mem fun _ _ h => h
private theorem sampled_leg {j : UInt64} (hj : j.toNat < 8) :
    Leg.read sampled (legPtrAt portfolio j) = Leg.read pre (legPtrAt portfolio j) :=
  Leg.read_eq_of_memStackOr (UInt64.ofNat_toNat (x := j) ▸ pre_legs_valid ⟨j.toNat, hj⟩) pre_sampled_mem
    fun _ _ h => h
private theorem sampled_sum (g : Leg → Nat) : ((List.range 8).map fun j =>
    g (Leg.read sampled (legPtrAt portfolio (UInt64.ofNat j)))).sum = ((List.range 8).map fun j =>
    g (Leg.read pre (legPtrAt portfolio (UInt64.ofNat j)))).sum :=
  congrArg List.sum (List.map_congr_left fun _ hj =>
    congrArg g (sampled_leg (Specs.ofNat_lt8 (List.mem_range.mp hj))))
private theorem sampled_legSum (f : Leg → UInt64) : legSum f sampled portfolio = legSum f pre portfolio :=
  sampled_sum fun l => (f l).toNat
private theorem sampled_activeLegs : activeLegCount sampled portfolio = activeLegCount pre portfolio :=
  sampled_sum fun l => if legIsOpen l = true then 1 else 0
/-- Exact eight-slot coherence at the actual post-clock settlement input. -/
theorem fixture_coherent : PortfolioMarginCoherent sampled portfolio := by
  have f := pre_all_facts.2
  refine ⟨?_, ?_, ?_, fun j hj => ?_⟩
  · simpa only [PflMmExactRead, legSumRead, sumLockedMm, sampled_hdr, sampled_legSum] using f.1
  · simpa only [sumCachedMm, sampled_hdr, sampled_legSum] using f.2.1
  · simpa only [sumCachedIm, sampled_hdr, sampled_legSum] using f.2.2.1
  · rw [sampled_leg hj, ← UInt64.ofNat_toNat (x := j)]
    exact (f.2.2.2 ⟨j.toNat, hj⟩).1
/-- The positive-fee solvent fixture satisfies the common target bundle. -/
theorem fixture_bundle :
    MultiLegBreachLiqBundle sampled portfolio 0 (market sampled) (header sampled) (target sampled) := by
  have f1 := fixture_facts
  refine ⟨fixture_coherent, by decide, ?_, rfl, rfl, ?_, fun j hj ne => ?_⟩
  · rw [sampled_activeLegs]
    exact Nat.le_of_eq f1.1.symm
  · unfold FixtureFacts portfolioEquityNat portfolioMmNat sumPosPnl header target market at *
    rw [sampled_hdr, sampled_mkt, sampled_leg (by decide : (0 : UInt64).toNat < 8), sampled_legSum]
    exact f1.2.2.2.2.2.2.2.2.2.2.2.2
  · rw [sampled_leg hj, ← UInt64.ofNat_toNat (x := j)]
    exact (pre_all_facts.2.2.2.2 ⟨j.toNat, hj⟩).2 fun h => ne (UInt64.toNat_inj.mp h)
end Mode1KernelWitness
end Percolator.Verify.AbstractLiqMultiFinalH
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMultiFinalH."
