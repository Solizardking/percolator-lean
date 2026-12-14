import Percolator.Verify.TypedVaultLpOracleAmmFastMem

/-!
Phase 1 (`matcherFront`) of the closed compiled `VaultLpStep.coreOracleAmmFill` witness
(Issues #131, #150, Astra 6.3 P0 fix): executes compiled `matcherFront ACC_MEM_LO ammS0` via
O(1) `BufPiece` memory `ammS0Fast` and extracts `sM` agreeing with `ammSMFastMem` everywhere
above `STACK_MEM_HI` and across the CPI metas (48B) and request buffer (80B).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpOracleAmmStep1

open LeanSVM LeanSVM.Verify Percolator Percolator.OracleAdapter Percolator.OracleAmmMatcher
open Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedVaultLpOracleAmmFront Percolator.Verify.TypedVaultLpOracleAmmHandler
open Percolator.Verify.TypedVaultLpWitnessFixture Percolator.Verify.TypedVaultLpOracleAmmFixture
open Percolator.Verify.TypedVaultLpOracleAmmFast Percolator.Verify.TypedVaultLpOracleAmmFastMem

def dexPs : List BufPiece :=
  [.word (MAGIC_DEX.toUInt64 ||| ((255 : UInt64) <<< 40) ||| ((6 : UInt64) <<< 48)),
   .pub sampleMintKey, .pub sampleDexVaultKey, .word 1, .word 2, .word 1000000, .word 1000000, .zeros 32]
def legPs (side : UInt64) : List BufPiece :=
  [.word ((1 : UInt64) ||| (side <<< 8) ||| ((1 : UInt64) <<< 24)),
   .word 1, .pub sampleMktKey, .word 100000, .word Percolator.K_ZERO,
   .word 0, .word 5000, .word 10000, .word 10, .word 5000]
def takerPs : List BufPiece :=
  [.word (MAGIC_PORTFOLIO.toUInt64 ||| ((1 : UInt64) <<< 32)), .word 2, .word 5000,
   .pub concreteTypedWorld.dexKey, .pub sampleUser2Key,
   .word 995000, .word 5000, .word 10000, .zeros 32] ++ legPs 1 ++ [.zeros 728]
def lpPs : List BufPiece :=
  [.word (MAGIC_PORTFOLIO.toUInt64 ||| ((1 : UInt64) <<< 32)), .word 1, .word 5000,
   .pub concreteTypedWorld.dexKey, .pub sampleVaultAuthPda,
   .word 995000, .word 5000, .word 10000, .pub sampleAmmCtxKey] ++ legPs 2 ++ [.zeros 728]
def ctxPs : List BufPiece :=
  [.word MAGIC_MRET.toUInt64, .zeros 72, .pub sampleLpPflKey, .pub concreteTypedWorld.dexKey,
   .word 10, .word 0, .word 0, .word ((1 : UInt64) <<< 8), .word 1, .zeros 56, .word 0,
   .word 10000, .word 10000, .zeros 8, .pub concreteTypedWorld.progId, .zeros 80,
   .word ((1 : UInt64) ||| ((1000 : UInt64) <<< 48)), .word 1000000, .word 1000000, .word 60, .word 100,
   .pub sampleFeedKey, .pub sampleFeedOwnerKey, .zeros 72, .word 100, .zeros 1288]
def mktPs : List BufPiece :=
  [.word MAGIC_MARKET.toUInt64, .word 1, .pub concreteTypedWorld.dexKey, .pub samplePayerKey,
   .word 1000000, .word 10, .word 0, .word 100, .word 60, .word 0, .word 1000, .word 500, .word 50,
   .word 0, .word 500, .word 1000000000, .zeros 32,
   .word 100000, .word 100000, .word 100000, .word 100000,
   .word ADL_ONE, .word ADL_ONE, .word Percolator.K_ZERO, .word Percolator.K_ZERO,
   .zeros 16, .word 2, .word 100, .zeros 160]
def feedPs : List BufPiece :=
  [.word DISC_PYTH_V2, .zeros 32, .word 1, .zeros 24, .word ((1 : UInt64) <<< 8), .zeros 8,
   .word ((1000 : UInt64) <<< 40), .zeros 24, .word ((10 : UInt64) <<< 40), .zeros 8]
def ammTxSpecs : List SerializedAccSpec :=
  [⟨false, 255, 0, 1, 0, concreteTypedWorld.dexKey, concreteTypedWorld.progId, 1000000, 136⟩,
   ⟨false, 255, 0, 1, 0, sampleTakerPflKey, concreteTypedWorld.progId, 1000000, 976⟩,
   ⟨false, 255, 1, 0, 0, sampleUser2Key, systemProgId, 1000000, 0⟩,
   ⟨false, 255, 0, 1, 0, sampleLpPflKey, concreteTypedWorld.progId, 1000000, 976⟩,
   ⟨false, 255, 0, 0, 1, sampleMatcherProgId, systemProgId, 1000000, 0⟩,
   ⟨false, 255, 0, 1, 0, sampleAmmCtxKey, sampleMatcherProgId, 1000000, 1856⟩,
   ⟨false, 255, 0, 1, 0, sampleMktKey, concreteTypedWorld.progId, 1000000, 464⟩,
   ⟨false, 255, 0, 0, 0, sampleFeedKey, sampleFeedOwnerKey, 1000000, 136⟩]
def ammTxDPairs : List (List BufPiece × Nat × SerializedAccSpec) :=
  [(dexPs, 136, ammTxSpecs[0]), (takerPs, 976, ammTxSpecs[1]), ([], 0, ammTxSpecs[2]),
   (lpPs, 976, ammTxSpecs[3]), ([], 0, ammTxSpecs[4]), (ctxPs, 1856, ammTxSpecs[5]),
   (mktPs, 464, ammTxSpecs[6]), (feedPs, 136, ammTxSpecs[7])]
def ammCallerPrivs : UInt64 → Option (Bool × Bool) :=
  pinCpiCallerSlots fun p =>
    let idxs := List.range ammTxSpecs.length
    (idxs.find? fun i => p == accPtr ACC_MEM_LO ammTxSpecs i + ABI.accLamportsOffset).bind fun i =>
      match ammTxSpecs[i]? with
      | some spec => if spec.isDup then none else some (spec.isSigner != 0, spec.isWritable != 0)
      | none => none
def ammS0Fast : SvmState :=
  { mem := fastSerializeMem ammTxDPairs 8 87232 ammIx sampleVaultLpConfig.w.progId
    stackSp := STACK_MEM_HI, slot := 10, epochStartTimestamp := 0, epoch := 0,
    leaderScheduleEpoch := 0, unixTimestamp := 1000, rent := sampleDbAmm.rent,
    callerProgramId := pubkeyToBytes sampleVaultLpConfig.w.progId, txDataAllocated := 0,
    cpiHandler := oracleAmmCpiHandler sampleVaultLpConfig.allowedMatcherProg
      sampleDbAmm.slot sampleDbAmm.unixTimestamp, cpiTrace := []
    callerSlotPrivileges := ammCallerPrivs }
def ammF : MatcherFront :=
  { n := 8, k := 1, dData := 17179869280, takerData := 17179879752, lpData := 17179901400,
    mcData := 17179923048, progId := 17179956452, ixPtr := 17179956432, afterMkts := 17179945952,
    mktArr := 12884901784, ctxBuf := 12884901312, reqSeq := 1,
    wire := (12884901056, 12884901144, 3) }
def ammMetas48Ps : List BufPiece :=
  [.word 17179922968, .word 1, .word 17179945960, .word 0, .word 17179901320, .word 0]
def ammReq80Ps : List BufPiece :=
  [.word 258, .word 995000, .word 10, .word 1, .word 262401,
   .word 1, .word 100000, .word 990000, .word 1000000, .word 500]
def ammSMFastMem (x : Ptr) : UInt8 :=
  if STACK_MEM_HI.toNat ≤ x.toNat then ammS0Fast.mem x
  else if inSpanNat 12884901096 48 x then readPieces ammMetas48Ps (x.toNat - 12884901096)
  else if inSpanNat 12884901368 80 x then readPieces ammReq80Ps (x.toNat - 12884901368)
  else 0
def ammInv : CpiInvocation :=
  { progKeyPtr := 17179912632, metasPtr := 12884901096, metasLen := 3,
    dataPtr := 12884901368, dataLen := 80, infos := ammResolved, seedsPtr := 0, seedsLen := 0,
    callerProgramId := pubkeyToBytes sampleVaultLpConfig.w.progId,
    txDataAllocated := 0, callerSlotPrivileges := ammCallerPrivs }

private theorem lk_at (j : Nat) (hj : j < ammAccts.length)
    (hBef : (ammAccts.take j).all (fun a => !(a.key == (ammAccts[j]'hj).key)) = true) :
    sampleDbAmm.accts (ammAccts[j]'hj).key = some (ammAccts[j]'hj) := by
  have go : ∀ (l : List ChainAcct) (n : Nat) (hn : n < l.length) (k : Pubkey),
      (l.take n).all (fun a => !(a.key == k)) = true → ((l[n]'hn).key == k) = true →
      l.find? (fun a => a.key == k) = some (l[n]'hn) := by
    intro l
    induction l with
    | nil =>
      intro _ hn
      exact absurd hn (Nat.not_lt_zero _)
    | cons x xs ih =>
      intro n hn k hB hH
      cases n with
      | zero => exact List.find?_cons_of_pos hH
      | succ m =>
        simp only [List.take_succ_cons, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hB
        rw [List.find?_cons_of_neg (by simp [hB.1])]
        exact ih m (Nat.lt_of_succ_lt_succ hn) k hB.2 hH
  exact go ammAccts j hj _ hBef (beq_self_eq_true _)

private theorem takerData_eq : ammTakerPflData = baOfPieces takerPs := by
  simp only [ammTakerPflData, ammLegData, takerPs, legPs, baOfPieces, BufPiece.toBA,
    List.cons_append, List.nil_append, List.foldl, ByteArray.append_assoc]
private theorem lpData_eq : ammLpPflData = baOfPieces lpPs := by
  simp only [ammLpPflData, ammLegData, lpPs, legPs, baOfPieces, BufPiece.toBA,
    List.cons_append, List.nil_append, List.foldl, ByteArray.append_assoc]

theorem ammTxSpecs_eq : txAccSpecs sampleDbAmm ammMetas ammSigners = ammTxSpecs := by
  have s0 : sampleDexData.size = 136 := baOfPieces_size dexPs
  have s1 : ammTakerPflData.size = 976 := takerData_eq ▸ baOfPieces_size takerPs
  have s3 : ammLpPflData.size = 976 := lpData_eq ▸ baOfPieces_size lpPs
  have s5 : ammWitnessCtxData.size = 1856 := baOfPieces_size ctxPs
  have s6 : ammMktData.size = 464 := baOfPieces_size mktPs
  have s7 : ammFeedData.size = 136 := baOfPieces_size feedPs
  have l3 : sampleDbAmm.accts concreteTypedWorld.dexKey = some sampleDexAcct := lk_at 3 (by decide) (by decide +kernel)
  have l4 : sampleDbAmm.accts sampleTakerPflKey = some ammTakerPflAcct := lk_at 4 (by decide) (by decide +kernel)
  have l5 : sampleDbAmm.accts sampleUser2Key = some sampleUser2Acct := lk_at 5 (by decide) (by decide +kernel)
  have l6 : sampleDbAmm.accts sampleMatcherProgId = some ammMatcherProgAcct := lk_at 6 (by decide) (by decide +kernel)
  have l7 : sampleDbAmm.accts sampleAmmCtxKey = some ammCtxWitnessAcct := lk_at 7 (by decide) (by decide +kernel)
  have l8 : sampleDbAmm.accts sampleMktKey = some ammMktAcct := lk_at 8 (by decide) (by decide +kernel)
  have l9 : sampleDbAmm.accts sampleFeedKey = some ammFeedAcct := lk_at 9 (by decide) (by decide +kernel)
  unfold txAccSpecs ammMetas
  simp only [txAccSpecsAux, Chain.acctOrEmpty, l3, l4, l5, amm_pfl_lk, l6, l7, l8, l9,
    sampleDexAcct, ammTakerPflAcct, sampleUser2Acct, ammLpPflAcct, ammMatcherProgAcct,
    ammCtxWitnessAcct, ammMktAcct, ammFeedAcct, wAcct, s0, s1, s3, s5, s6, s7]
  decide +kernel

theorem ammS0_eq_fast : ammS0 = ammS0Fast := by
  have ofLk {k : Pubkey} {a : ChainAcct} (h : sampleDbAmm.accts k = some a) :
      (sampleDbAmm.acctOrEmpty k).data = a.data := by
    unfold Chain.acctOrEmpty
    rw [h]
  have hAll : ∀ j (h1 : j < (ammMetas.zip ammTxSpecs).length) (h2 : j < ammTxDPairs.length),
      (sampleDbAmm.acctOrEmpty ((ammMetas.zip ammTxSpecs)[j]'h1).1.key).data =
        baOfPieces (ammTxDPairs[j]'h2).1 ∧
      piecesLen (ammTxDPairs[j]'h2).1 = (ammTxDPairs[j]'h2).2.1 ∧
      ((ammMetas.zip ammTxSpecs)[j]'h1).2 = (ammTxDPairs[j]'h2).2.2 := by
    intro j h1 h2
    match j with
    | 0 => exact ⟨ofLk (lk_at 3 (by decide) (by decide +kernel)), rfl, rfl⟩
    | 1 => exact ⟨(ofLk (lk_at 4 (by decide) (by decide +kernel))).trans takerData_eq, rfl, rfl⟩
    | 2 => exact ⟨ofLk (lk_at 5 (by decide) (by decide +kernel)), rfl, rfl⟩
    | 3 => exact ⟨(ofLk amm_pfl_lk).trans lpData_eq, rfl, rfl⟩
    | 4 => exact ⟨ofLk (lk_at 6 (by decide) (by decide +kernel)), rfl, rfl⟩
    | 5 => exact ⟨ofLk (lk_at 7 (by decide) (by decide +kernel)), rfl, rfl⟩
    | 6 => exact ⟨ofLk (lk_at 8 (by decide) (by decide +kernel)), rfl, rfl⟩
    | 7 => exact ⟨ofLk (lk_at 9 (by decide) (by decide +kernel)), rfl, rfl⟩
    | n + 8 => exact absurd h2 (Nat.not_lt.mpr (Nat.le_add_left 8 n))
  have hMem := serializeMem_eq_fast sampleDbAmm ammMetas ammSigners ammIx
    sampleVaultLpConfig.w.progId ammTxSpecs ammTxDPairs 8 87232
    ammTxSpecs_eq rfl hAll rfl (by decide +kernel)
  unfold ammS0 serializeTxWithCpi serializeTx ammS0Fast ammCallerPrivs
  rw [hMem, ammTxSpecs_eq]
  rfl

def matcherFrontEq (a b : MatcherFront) : Bool :=
  a.n == b.n && a.k == b.k && a.dData == b.dData && a.takerData == b.takerData &&
  a.lpData == b.lpData && a.mcData == b.mcData && a.progId == b.progId &&
  a.ixPtr == b.ixPtr && a.afterMkts == b.afterMkts && a.mktArr == b.mktArr &&
  a.ctxBuf == b.ctxBuf && a.reqSeq == b.reqSeq &&
  a.wire.1 == b.wire.1 && a.wire.2.1 == b.wire.2.1 && a.wire.2.2 == b.wire.2.2

theorem matcherFrontEq_eq {a b : MatcherFront} (h : matcherFrontEq a b = true) : a = b := by
  rcases a with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, ⟨w1, w2, w3⟩⟩
  rcases b with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, ⟨v1, v2, v3⟩⟩
  unfold matcherFrontEq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  rfl

def smInv (sM : SvmState) : CpiInvocation :=
  decodeCpiInvocation sM.mem ammF.wire.1 ammF.wire.2.1 ammF.wire.2.2 0 0
    sM.callerProgramId sM.txDataAllocated sM.callerSlotPrivileges

def FrontFacts (sM : SvmState) : Prop :=
  sM.stackSp = 12884901056 ∧ sM.slot = 10 ∧ sM.txDataAllocated = 0 ∧
  sM.cpiBaselineMem = none ∧ sM.linkedCalleeProgs = [] ∧
  sM.callerProgramId = pubkeyToBytes sampleVaultLpConfig.w.progId ∧
  sM.readU64 ammF.mktArr = 17179935152 ∧ sM.readU64 12884901160 = 1856 ∧
  (smInv sM).progKeyPtr = 17179912632 ∧ (smInv sM).metasPtr = 12884901096 ∧
  (smInv sM).metasLen = 3 ∧ (smInv sM).dataPtr = 12884901368 ∧
  (smInv sM).dataLen = 80 ∧ (smInv sM).infos = ammResolved ∧
  sM.callerSlotPrivileges 0 = some (false, false) ∧
  sM.callerSlotPrivileges 17179923032 = some (false, true) ∧
  sM.callerSlotPrivileges 17179946024 = some (false, false) ∧
  sM.callerSlotPrivileges 17179901384 = some (false, true)

def frontCheckOk (step : SvmStep MatcherFront) : Bool :=
  match step with
  | .err _ _ => false
  | .ok f sM =>
    let inv := smInv sM
    matcherFrontEq f ammF && (sM.stackSp == 12884901056) && (sM.slot == 10) &&
    (sM.txDataAllocated == 0) && !sM.cpiBaselineMem.isSome && sM.linkedCalleeProgs.isEmpty &&
    (sM.callerProgramId == pubkeyToBytes sampleVaultLpConfig.w.progId) &&
    (sM.readU64 ammF.mktArr == 17179935152) && (sM.readU64 12884901160 == 1856) &&
    (inv.progKeyPtr == 17179912632) && (inv.metasPtr == 12884901096) && (inv.metasLen == 3) &&
    (inv.dataPtr == 12884901368) && (inv.dataLen == 80) && cpiInfoListEq inv.infos ammResolved &&
    (List.range 48).all (fun j => sM.mem (12884901096 + UInt64.ofNat j) == readPieces ammMetas48Ps j) &&
    (List.range 80).all (fun j => sM.mem (12884901368 + UInt64.ofNat j) == readPieces ammReq80Ps j) &&
    (sM.callerSlotPrivileges 0 == some (false, false)) &&
    (sM.callerSlotPrivileges 17179923032 == some (false, true)) &&
    (sM.callerSlotPrivileges 17179946024 == some (false, false)) &&
    (sM.callerSlotPrivileges 17179901384 == some (false, true))

private theorem u64_span_hit {base x : UInt64} {len : Nat} (baseNat : Nat)
    (h : inSpanNat base len x) (hE : base.toNat = baseNat) (hB : baseNat + len < 2 ^ 64) :
    x.toNat - baseNat < len ∧ base + UInt64.ofNat (x.toNat - baseNat) = x := by
  unfold inSpanNat at h
  rw [hE] at h
  refine ⟨by omega, UInt64.toNat_inj.mp ?_⟩
  rw [UInt64.toNat_add, hE, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem frontCheckOk_elim {s0 : SvmState} (h : frontCheckOk (matcherFront ACC_MEM_LO s0) = true) :
    ∃ sM, matcherFront ACC_MEM_LO s0 = .ok ammF sM ∧ FrontFacts sM ∧
      (∀ j, j < 48 → sM.mem (12884901096 + UInt64.ofNat j) = readPieces ammMetas48Ps j) ∧
      (∀ j, j < 80 → sM.mem (12884901368 + UInt64.ofNat j) = readPieces ammReq80Ps j) := by
  unfold frontCheckOk at h
  cases hFr : matcherFront ACC_MEM_LO s0 with
  | err _ _ =>
    rw [hFr] at h
    cases h
  | ok f sM =>
    rw [hFr] at h
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.all_eq_true, List.mem_range] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hF, hSp⟩, hSl⟩, hTx⟩, hBs⟩, hLk⟩, hPid⟩, hMkt⟩, hLen0⟩,
      hPk⟩, hMp⟩, hMl⟩, hDp⟩, hDl⟩, hInf⟩, hM48⟩, hR80⟩, hP0⟩, hP1⟩, hP2⟩, hP3⟩
    have hFEq := matcherFrontEq_eq hF
    subst hFEq
    exact ⟨sM, rfl, ⟨hSp, hSl, hTx, Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hBs),
      List.isEmpty_iff.mp hLk, hPid, hMkt, hLen0, hPk, hMp, hMl, hDp, hDl, cpiInfoListEq_eq hInf,
      hP0, hP1, hP2, hP3⟩, hM48, hR80⟩

theorem amm_front_ok :
    ∃ sM, matcherFront ACC_MEM_LO ammS0 = .ok ammF sM ∧
      sM.cpiHandler = oracleAmmCpiHandler sampleMatcherProgId 10 1000 ∧ FrontFacts sM ∧
      ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat ∨ inSpanNat 12884901096 48 x ∨
        inSpanNat 12884901368 80 x → sM.mem x = ammSMFastMem x := by
  have hDec : frontCheckOk (matcherFront ACC_MEM_LO ammS0Fast) = true := by decide +kernel
  rw [← ammS0_eq_fast] at hDec
  obtain ⟨sM, hFr, hFacts, hM48, hR80⟩ := frontCheckOk_elim hDec
  have hW := matcherFront_wire amm_bounds (by decide) hFr
  refine ⟨sM, hFr, hW.1, hFacts, fun x hx => ?_⟩
  unfold ammSMFastMem
  rcases hx with hHi | hM | hR
  · simp only [hHi, ↓reduceIte]
    exact (hW.2.2.2.2.2.2.2.2.2.2.2.1 x hHi).trans (congrArg (fun st => st.mem x) ammS0_eq_fast)
  · have hLt : ¬ STACK_MEM_HI.toNat ≤ x.toNat := by
      unfold inSpanNat at hM
      simp only [STACK_MEM_HI, UInt64.reduceToNat] at hM ⊢
      omega
    simp only [hLt, hM, ↓reduceIte]
    obtain ⟨hLtJ, hX⟩ := u64_span_hit 12884901096 hM (by decide) (by decide)
    have hE := hM48 (x.toNat - 12884901096) hLtJ
    rwa [hX] at hE
  · have hLt : ¬ STACK_MEM_HI.toNat ≤ x.toNat := by
      unfold inSpanNat at hR
      simp only [STACK_MEM_HI, UInt64.reduceToNat] at hR ⊢
      omega
    have hNM : ¬ inSpanNat 12884901096 48 x := by
      unfold inSpanNat at hR ⊢
      simp only [UInt64.reduceToNat] at hR ⊢
      omega
    simp only [hLt, hNM, hR, ↓reduceIte]
    obtain ⟨hLtJ, hX⟩ := u64_span_hit 12884901368 hR (by decide) (by decide)
    have hE := hR80 (x.toNat - 12884901368) hLtJ
    rwa [hX] at hE

#print axioms amm_front_ok

end Percolator.Verify.TypedVaultLpOracleAmmStep1

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpOracleAmmStep1."
