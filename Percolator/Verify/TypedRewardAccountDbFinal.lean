import Percolator.Verify.TypedRewardAccountDbComplete
import LeanSVM.Verify.WitnessAuto

namespace Percolator.Verify.TypedRewardAccountDbFinal

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.WitnessAuto
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardAccountDbComplete

deriving instance DecidableEq for ChainAcct

private theorem db_ext {c d : AccountDb} (accounts : c.accts = d.accts)
    (slot : c.slot = d.slot) (start : c.epochStartTimestamp = d.epochStartTimestamp)
    (epoch : c.epoch = d.epoch) (leader : c.leaderScheduleEpoch = d.leaderScheduleEpoch)
    (time : c.unixTimestamp = d.unixTimestamp) (rent : c.rent = d.rent) : c = d := by
  cases c
  cases d
  cases accounts
  cases slot
  cases start
  cases epoch
  cases leader
  cases time
  cases rent
  rfl

private def witnessKey (n : Nat) : Pubkey := ⟨UInt64.ofNat n, 0, 0, 0⟩

private def witnessAuthority : Pubkey :=
  ⟨9068377242622758682, 11448869613565208533, 15477386028161981081, 13254376870828923399⟩

private def witnessCfgOf (ep : Nat) (rate epId act roll : UInt64) : ByteArray :=
  baOfPieces [.u32 MAGIC_REWARD, .u8 2, .zeros 3, .pub (witnessKey 14), .pub (witnessKey 9),
    .pub (witnessKey 10), .pub (witnessKey 11), .pub (witnessKey 8), .pub (witnessKey 5),
    .pub (witnessKey 4), .pub splTokenProgId, .zeros 32, .pub (witnessKey ep), .zeros 8,
    .word 11, .word rate, .word epId, .word act, .word roll, .zeros 24]

private def witnessEpOf (settled : UInt8) (epId : UInt64) : ByteArray :=
  baOfPieces [.u32 MAGIC_EPOCH, .u8 settled, .zeros 3, .pub (witnessKey 1), .word epId, .word 10,
    .zeros 56]

private def witnessTokOf (mint : Nat) (amt : UInt64) : ByteArray :=
  baOfPieces [.pub (witnessKey mint), .pub witnessAuthority, .word amt, .zeros 36, .u8 1, .zeros 56]

private def witnessCfg : ByteArray := witnessCfgOf 2 0 0 10 0
private def witnessCfg1 : ByteArray := witnessCfgOf 2 1000 0 0 10
private def witnessCfg2 : ByteArray := witnessCfgOf 7 1000 1 10 0
private def witnessOldEpoch : ByteArray := witnessEpOf 0 0
private def witnessEpoch1 : ByteArray := witnessEpOf 1 0
private def witnessEpoch2 : ByteArray := witnessEpOf 0 1
private def witnessFreshEpoch : ByteArray := baOfPieces [.zeros 112]
private def witnessQuote : ByteArray := witnessTokOf 11 10
private def witnessTarget : ByteArray := witnessTokOf 5 0
private def witnessMint : ByteArray := baOfPieces [.zeros 45, .u8 1, .zeros 36]

private def witnessDbAt (phase : Nat) : AccountDb :=
  { accts := fun key => some
      { key := key
        owner := if key = witnessKey 8 ∨ key = witnessKey 4 ∨ key = witnessKey 5 ∨ key = witnessKey 11
          then splTokenProgId else Pubkey.zero
        lamports := 0
        data := if key = witnessKey 1 then
          if phase = 0 then witnessCfg else if phase = 1 then witnessCfg1 else witnessCfg2
          else if key = witnessKey 2 then
            if phase = 0 then witnessOldEpoch else witnessEpoch1
          else if key = witnessKey 7 then
            if phase = 2 then witnessEpoch2 else witnessFreshEpoch
          else if key = witnessKey 8 then witnessQuote
          else if key = witnessKey 4 then witnessTarget
          else if key = witnessKey 5 ∨ key = witnessKey 11 then witnessMint
          else ByteArray.empty }
    keysConsistent := by
      intro key acct same
      cases same
      rfl }

private def witnessDb : AccountDb := witnessDbAt 0

private def witnessLayout : RewardDbLayout :=
  { progId := Pubkey.zero
    cfgKey := witnessKey 1
    quoteVaultKey := witnessKey 8
    targetEscrowKey := witnessKey 4
    activeEpoch? := some (witnessKey 2)
    activeReceipts := []
    settledEpochs := [] }

private def witnessSettleTx : RewardDbTxn :=
  { metas := [⟨witnessKey 1, true⟩, ⟨witnessKey 2, true⟩, ⟨witnessAuthority, false⟩,
      ⟨witnessKey 4, false⟩, ⟨witnessKey 5, false⟩, ⟨splTokenProgId, false⟩]
    signers := []
    ix := ⟨#[3]⟩ }

private def witnessResultOk : SvmStep Unit → Bool
  | .ok () _ => true
  | .err _ _ => false

private theorem witnessSettleOk :
    witnessResultOk (RewardModule.dispatch ACC_MEM_LO (witnessSettleTx.serialize witnessLayout witnessDb)) =
      true := by
  decide +kernel

private def witnessLayout1 : RewardDbLayout := witnessLayout.settle (witnessKey 2)

private def witnessDb1 : AccountDb := witnessDbAt 1

private def witnessStartTx : RewardDbTxn :=
  { metas := [⟨witnessKey 1, true⟩, ⟨witnessKey 7, true⟩, ⟨witnessKey 9, false⟩,
      ⟨witnessKey 10, false⟩, ⟨witnessAuthority, false⟩, ⟨witnessKey 11, false⟩,
      ⟨witnessKey 12, false⟩, ⟨witnessKey 8, false⟩, ⟨splTokenProgId, false⟩,
      ⟨witnessKey 14, false⟩]
    signers := []
    ix := ⟨#[1]⟩ }

private theorem witnessStartOk :
    witnessResultOk (RewardModule.dispatch ACC_MEM_LO (witnessStartTx.serialize witnessLayout1 witnessDb1)) =
      true := by
  decide +kernel

private def witnessLayout2 : RewardDbLayout := witnessLayout1.start (witnessKey 7)

private def witnessDb2 : AccountDb := witnessDbAt 2

private theorem witnessTxSucceeds {tx : RewardDbTxn} {L : RewardDbLayout} {p0 p1 : Nat}
    {k1 k2 : Pubkey}
    (hCfg : Option.map TxAccMeta.key tx.metas[0]? = some L.cfgKey)
    (hOk : witnessResultOk (RewardModule.dispatch ACC_MEM_LO (tx.serialize L (witnessDbAt p0))) = true)
    (h1 : (tx.execute L (witnessDbAt p0)).accts k1 = (witnessDbAt p1).accts k1)
    (h2 : (tx.execute L (witnessDbAt p0)).accts k2 = (witnessDbAt p1).accts k2)
    (hRO : ∀ k, k ≠ k1 → k ≠ k2 →
      metaIsWritable tx.metas k = false ∧ (witnessDbAt p0).accts k = (witnessDbAt p1).accts k) :
    tx.Succeeds L (witnessDbAt p0) (witnessDbAt p1) := by
  cases run : RewardModule.dispatch ACC_MEM_LO (tx.serialize L (witnessDbAt p0)) with
  | ok value post =>
    cases value
    have succ : tx.Succeeds L (witnessDbAt p0) (commitTx (witnessDbAt p0) tx.metas tx.signers post) :=
      ⟨hCfg, post, run, rfl⟩
    have accts : (commitTx (witnessDbAt p0) tx.metas tx.signers post).accts = (witnessDbAt p1).accts := by
      funext key
      by_cases hk1 : key = k1
      · subst key
        exact (congrArg (fun d : AccountDb => d.accts k1) succ.execute).symm.trans h1
      by_cases hk2 : key = k2
      · subst key
        exact (congrArg (fun d : AccountDb => d.accts k2) succ.execute).symm.trans h2
      obtain ⟨ro, eq⟩ := hRO key hk1 hk2
      rw [commitTx_readOnly_eq _ _ _ _ ro, eq]
    exact ⟨hCfg, post, run, (db_ext accts rfl rfl rfl rfl rfl rfl).symm⟩
  | err _ _ =>
    rw [run] at hOk
    cases hOk

private theorem witnessSettleA1 :
    (witnessSettleTx.execute witnessLayout witnessDb).accts (witnessKey 1) =
      witnessDb1.accts (witnessKey 1) := by decide +kernel
private theorem witnessSettleA2 :
    (witnessSettleTx.execute witnessLayout witnessDb).accts (witnessKey 2) =
      witnessDb1.accts (witnessKey 2) := by decide +kernel
private theorem witnessStartA1 :
    (witnessStartTx.execute witnessLayout1 witnessDb1).accts (witnessKey 1) =
      witnessDb2.accts (witnessKey 1) := by decide +kernel
private theorem witnessStartA7 :
    (witnessStartTx.execute witnessLayout1 witnessDb1).accts (witnessKey 7) =
      witnessDb2.accts (witnessKey 7) := by decide +kernel

private theorem witnessSettleSucceeds : witnessSettleTx.Succeeds witnessLayout witnessDb witnessDb1 :=
  witnessTxSucceeds (k1 := witnessKey 1) (k2 := witnessKey 2) rfl witnessSettleOk
    witnessSettleA1 witnessSettleA2 fun k h1 h2 =>
      ⟨by simp [metaIsWritable, witnessSettleTx, List.any_cons, Ne.symm h1, Ne.symm h2], by
        simp only [witnessDbAt, h1, h2, ↓reduceIte,
          show (0 : Nat) ≠ 2 by decide, show (1 : Nat) ≠ 2 by decide]⟩

private theorem witnessStartSucceeds : witnessStartTx.Succeeds witnessLayout1 witnessDb1 witnessDb2 :=
  witnessTxSucceeds (k1 := witnessKey 1) (k2 := witnessKey 7) rfl witnessStartOk
    witnessStartA1 witnessStartA7 fun k h1 h7 =>
      ⟨by simp [metaIsWritable, witnessStartTx, List.any_cons, Ne.symm h1, Ne.symm h7], by
        simp only [witnessDbAt, h1, h7, ↓reduceIte,
          show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide]⟩

private theorem witnessInitialInv : RewardDbInv witnessLayout witnessDb := by
  refine ⟨by decide +kernel, ?_, ?_, ?_, (fun h => by cases h), (fun _ h => by cases h),
    Nat.zero_le _, by decide +kernel, List.nodup_nil, (fun _ => rfl), ?_⟩
  · intro ep active
    cases Option.some.inj active
    decide +kernel
  · intro ep active
    cases Option.some.inj active
    decide +kernel
  · intro ep active
    cases Option.some.inj active
    decide +kernel
  · refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      Or.inl (by decide +kernel), ?_, (fun _ h => by cases h), (fun _ h => by cases h),
      by decide +kernel, by decide +kernel⟩
    intro ep active
    cases Option.some.inj active
    decide +kernel

private theorem witnessFinalInv : RewardDbInv witnessLayout2 witnessDb2 := by
  refine ⟨by decide +kernel, ?_, ?_, ?_, (fun h => by cases h), ?_, by decide +kernel,
    by decide +kernel, List.nodup_nil, (fun _ => rfl), ?_⟩
  · intro ep active
    cases Option.some.inj active
    decide +kernel
  · intro ep active
    cases Option.some.inj active
    decide +kernel
  · intro ep active
    cases Option.some.inj active
    decide +kernel
  · intro p member
    cases List.mem_singleton.mp member
    exact ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
  · refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      Or.inl (by decide +kernel), ?_, ?_, (fun _ h => by cases h),
      by decide +kernel, by decide +kernel⟩
    · intro ep active
      cases Option.some.inj active
      decide +kernel
    · intro p hp
      cases List.mem_singleton.mp hp
      decide +kernel

private theorem witnessSettleBound : witnessSettleTx.Bound witnessLayout witnessDb := by
  refine ⟨⟨by decide +kernel, ?_, by decide +kernel⟩, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, (fun _ => rfl), by decide +kernel,
    defaultCpiHandler_satisfies_cpiPolicyAgaveStrict _⟩
  intro m hm
  simp only [witnessSettleTx, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

private theorem witnessStartBound : witnessStartTx.Bound witnessLayout1 witnessDb1 := by
  refine ⟨⟨by decide +kernel, ?_, by decide +kernel⟩, rfl,
    (fun h => by cases (show (1 : UInt8) = 0 from h)),
    (fun h => by cases (show (1 : UInt8) = 0 from h)),
    (fun _ => rfl), by decide +kernel, by decide +kernel, by decide +kernel,
    defaultCpiHandler_satisfies_cpiPolicyAgaveStrict _⟩
  intro m hm
  simp only [witnessStartTx, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

private theorem witnessNoReceiptMagicAt (phase : Nat) (hp : phase = 0 ∨ phase = 2) (rc : Pubkey) :
    (dbWord (witnessDbAt phase) rc BidOff.magic).toUInt32 ≠ MAGIC_BID := by
  rcases hp with rfl | rfl
  all_goals
    intro magic
    dsimp only [dbWord, dbData, Chain.acctOrEmpty, witnessDbAt] at magic
    repeat' split at magic
    all_goals revert magic
    all_goals decide +kernel

private theorem witnessNoReceipts {L : RewardDbLayout} {phase : Nat} (hp : phase = 0 ∨ phase = 2)
    (hAct : L.activeReceipts = [])
    (hSet : ∀ p ∈ L.settledEpochs, p.2 = []) :
    RewardReceiptExact L (witnessDbAt phase) := by
  have absent (rc ep : Pubkey) (epId : UInt64) :
      ¬ RewardReceiptBound L (witnessDbAt phase) rc ep epId :=
    fun b => witnessNoReceiptMagicAt phase hp rc b.2.1
  refine ⟨fun ep _ rc => ⟨fun m => (by
      rw [hAct] at m
      cases m),
    fun b => (absent rc ep _ b).elim⟩,
    fun ep _ rc epId b => (absent rc ep epId b).elim, fun _ => hAct,
    fun p mp => ⟨by
      rw [hSet p mp]
      exact List.nodup_nil, fun rc =>
      ⟨fun m => (by
          rw [hSet p mp] at m
          cases m),
        fun b => (absent rc p.1 _ b).elim⟩⟩,
    fun p _ rc epId b => (absent rc p.1 epId b).elim,
    fun ep _ _ rc epId => absent rc ep epId⟩

private theorem witnessInitialComplete : CompleteRewardDbInv witnessAuthority witnessLayout witnessDb := by
  refine ⟨witnessInitialInv, witnessNoReceipts (Or.inl rfl) rfl (fun _ h => by cases h),
    ⟨by decide +kernel, ?_, (fun _ h => by cases h), List.nodup_nil⟩, ?_⟩
  · intro ep active
    cases Option.some.inj active
    decide +kernel
  · constructor
    · decide +kernel
    · change ed25519IsOffCurve witnessAuthority = true
      decide +kernel
    all_goals decide +kernel

private theorem witnessFinalComplete : CompleteRewardDbInv witnessAuthority witnessLayout2 witnessDb2 := by
  refine ⟨witnessFinalInv, witnessNoReceipts (Or.inr rfl) rfl (fun p hp => by
      cases List.mem_singleton.mp hp
      rfl),
    ⟨by decide +kernel, ?_, ?_, by decide +kernel⟩, ?_⟩
  · intro ep active
    cases Option.some.inj active
    decide +kernel
  · intro p member
    cases List.mem_singleton.mp member
    decide +kernel
  · constructor
    · decide +kernel
    · change ed25519IsOffCurve witnessAuthority = true
      decide +kernel
    all_goals decide +kernel

/-- Custodied vaults survive compiled settlement and a fresh serialization that starts a different epoch. -/
theorem completeRewardDbTrace_multi_tx_witness :
    CompleteRewardDbInv witnessAuthority witnessLayout witnessDb ∧
    CompleteRewardDbTrace witnessAuthority witnessLayout witnessDb witnessLayout2 witnessDb2 ∧
    CompleteRewardDbInv witnessAuthority witnessLayout2 witnessDb2 ∧ witnessKey 7 ≠ witnessKey 2 ∧
    witnessSettleTx.Succeeds witnessLayout witnessDb witnessDb1 ∧
    witnessStartTx.Succeeds witnessLayout1 witnessDb1 witnessDb2 := by
  have settle : CompleteRewardDbStep witnessAuthority witnessLayout witnessDb witnessLayout1 witnessDb1 :=
    .settleEpoch (tx := witnessSettleTx) (witnessKey 2) (by decide +kernel) rfl rfl
      (by decide +kernel) witnessSettleBound witnessSettleSucceeds
  have start : CompleteRewardDbStep witnessAuthority witnessLayout1 witnessDb1 witnessLayout2 witnessDb2 :=
    .startEpoch (tx := witnessStartTx) (witnessKey 7) (by decide +kernel) rfl (by decide +kernel) rfl
      (by decide +kernel) witnessStartBound witnessStartSucceeds
  exact ⟨witnessInitialComplete, ((CompleteRewardDbTrace.refl _ _).step settle).step start,
    witnessFinalComplete, by decide +kernel, witnessSettleSucceeds, witnessStartSucceeds⟩

end Percolator.Verify.TypedRewardAccountDbFinal

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardAccountDbFinal."
