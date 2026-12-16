import Percolator.Verify.AbstractResolveDebtWitFix
import Percolator.Verify.AbstractCpiWitnessKit
import Percolator.Verify.TypedDepositStep
import Percolator.Verify.AbstractWindDownTrace
import Percolator.Verify.AbstractKernelSpecs
import LeanSVM.Verify.Hygiene

/-!
# Concrete Setup Chains `c1 … c7` and their Kernel-Checked Dispatches (Issues #158, #171)

The seven setup transactions of the bad-debt witness (`InitDex`, `CreateMarket`, `DepositInsurance 2000`,
`InitPortfolio` W and L, `DepositCollateral` 800 and 720) are run by the kernel on piece-backed
`fastSerializeTx` states.  `stepCheck` bundles the piece agreement, the read-only agreement of the two account
lists and the commit readback of the post-memory, and `step_ok` turns it into the compiled `Core.dispatch`
success with the committed chain equal to the next closed chain.  Account data is compared as byte lists:
the kit's `commitCheck` compares arrays, which the kernel cannot afford on the 976-byte portfolios.
This leaf holds the runner and the first two transactions.
-/

namespace Percolator.Verify.AbstractResolveDebtWitRun

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WitnessAuto Percolator Percolator.TypedAccounts
open Percolator.Verify.AbstractCpiWitnessKit Percolator.Verify.AbstractResolveDebtWitFix
open Percolator.Verify.TypedDepositStep Percolator.Verify.AbstractWindDownTrace

/-- Dex account image: next market id, vault balance, total capital, total insurance. -/
def dexP (nm vb tc ti : UInt64) : List BufPiece :=
  [.word 280376946017360, .pub wMint, .pub wVlt, .word nm, .word 0, .word vb, .word tc, .word ti, .zeros 24]

/-- Initialized SPL token account image on `wMint`. -/
def tokP (auth : Pubkey) (amt : UInt64) : List BufPiece :=
  [.pub wMint, .pub auth, .word amt, .zeros 36, .u8 1, .zeros 56]

/-- Market account image after `CreateMarket`, with the given insurance. -/
def mktP (ins : UInt64) : List BufPiece :=
  [.word 1407374884900981581, .word 1, .pub wDex, .word 1, .zeros 24, .word 1000, .word 1, .zeros 16, .word 100,
   .zeros 8, .word 7200, .word 6200, .zeros 16, .word 1000, .word 10000000, .zeros 8, .word ins, .zeros 48,
   .word 1000000000, .word 1000000000, .word 4611686018427387904, .word 4611686018427387904, .zeros 24, .word 1,
   .zeros 48, .word 4611686018427387904, .zeros 104]

/-- Portfolio account image after `InitPortfolio`, with the given capital and no legs. -/
def pflP (owner : Pubkey) (cap : UInt64) : List BufPiece :=
  [.word 1330398800, .zeros 16, .pub wDex, .pub owner, .word cap, .zeros 880]

/-- SPL mint image. -/
def mintP : List BufPiece := [.zeros 45, .u8 1, .zeros 36]

/-- The eleven accounts after `InitDex`, by the images that later steps change. -/
def wAccts (dex mkt pW pL : List BufPiece) (aV aI aW aL : UInt64) : List ChainAcct :=
  [⟨wDex, wPid, 1, baOfPieces dex, false⟩, ⟨wVlt, splTokenProgId, 2_039_280, baOfPieces (tokP wVlt aV), false⟩,
   ⟨wMint, splTokenProgId, 1, mkMintData, false⟩, ⟨wPayer, systemProgId, 3_000_000, ByteArray.empty, false⟩,
   ⟨wMkt, wPid, 1, baOfPieces mkt, false⟩, ⟨wPflW, wPid, 1, baOfPieces pW, false⟩,
   ⟨wPflL, wPid, 1, baOfPieces pL, false⟩, ⟨wTokIns, splTokenProgId, 1, baOfPieces (tokP wInsAuth aI), false⟩,
   ⟨wTokW, splTokenProgId, 1, baOfPieces (tokP wOwnerW aW), false⟩,
   ⟨wTokL, splTokenProgId, 1, baOfPieces (tokP wOwnerL aL), false⟩,
   ⟨wTokLiq, splTokenProgId, 1, mkTokData wOracle 0, false⟩]

/-- Account lists of the chains `c1 … c7`. -/
def wL1 : List ChainAcct := wAccts (dexP 1 0 0 0) [.zeros 464] [.zeros 976] [.zeros 976] 0 5000 5000 5000
/-- After `CreateMarket`. -/
def wL2 : List ChainAcct := wAccts (dexP 2 0 0 0) (mktP 0) [.zeros 976] [.zeros 976] 0 5000 5000 5000
/-- After `DepositInsurance 2000`. -/
def wL3 : List ChainAcct := wAccts (dexP 2 2000 0 2000) (mktP 2000) [.zeros 976] [.zeros 976] 2000 3000 5000 5000
/-- After `InitPortfolio` W. -/
def wL4 : List ChainAcct :=
  wAccts (dexP 2 2000 0 2000) (mktP 2000) (pflP wOwnerW 0) [.zeros 976] 2000 3000 5000 5000
/-- After `InitPortfolio` L. -/
def wL5 : List ChainAcct :=
  wAccts (dexP 2 2000 0 2000) (mktP 2000) (pflP wOwnerW 0) (pflP wOwnerL 0) 2000 3000 5000 5000
/-- After `DepositCollateral 800` to W. -/
def wL6 : List ChainAcct :=
  wAccts (dexP 2 2800 800 2000) (mktP 2000) (pflP wOwnerW 800) (pflP wOwnerL 0) 2800 3000 4200 5000
/-- After `DepositCollateral 720` to L. -/
def wL7 : List ChainAcct :=
  wAccts (dexP 2 3520 1520 2000) (mktP 2000) (pflP wOwnerW 800) (pflP wOwnerL 720) 3520 3000 4200 4280

/-- The slot-1 chain over an account list. -/
def wCh (l : List ChainAcct) : Chain := mkChain 1 l

/-- `wC0` is the list chain over its accounts. -/
theorem wC0_eq : wC0 = wCh wC0Accts := chain_eq_of_accts_eq rfl rfl rfl rfl rfl rfl fun _ => rfl

/-- Byte arrays with the same byte list are equal. -/
theorem ba_eq {a b : ByteArray} (h : (a.data.toList == b.data.toList) = true) : a = b := by
  rcases a with ⟨⟨la⟩⟩
  rcases b with ⟨⟨lb⟩⟩
  exact congrArg (fun l => ByteArray.mk ⟨l⟩) (eq_of_beq h)

/-- Account equality test that compares the data as byte lists (linear for the kernel). -/
def acctEqL (a b : ChainAcct) : Bool :=
  a.key == b.key && a.owner == b.owner && a.lamports == b.lamports &&
    a.data.data.toList == b.data.data.toList && a.executable == b.executable

/-- `acctEqL` decides equality. -/
theorem acctEqL_eq {a b : ChainAcct} (h : acctEqL a b = true) : a = b := by
  simp only [acctEqL, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hk, ho⟩, hl⟩, hd⟩, he⟩ := h
  have hData := ba_eq (beq_iff_eq.mpr hd)
  rcases a with ⟨k1, o1, l1, d1, e1⟩
  rcases b with ⟨k2, o2, l2, d2, e2⟩
  cases hk
  cases ho
  cases hl
  cases hData
  cases he
  rfl

/-- Two account lists agree position by position, except possibly at keys writable in `metas`. -/
def agree (metas : List TxAccMeta) : List ChainAcct → List ChainAcct → Bool
  | [], [] => true
  | a :: l, b :: l' => a.key == b.key && (metaIsWritable metas a.key || acctEqL a b) && agree metas l l'
  | _, _ => false

/-- Agreeing lists look up every read-only key identically. -/
theorem find_agree {metas : List TxAccMeta} {k : Pubkey} (hk : metaIsWritable metas k = false) :
    ∀ {l l' : List ChainAcct}, agree metas l l' = true →
      l.find? (fun a => a.key == k) = l'.find? (fun a => a.key == k)
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | a :: l, b :: l', h => by
    simp only [agree, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hKey, hEq⟩, hTail⟩ := h
    simp only [List.find?, ← hKey]
    cases hB : (a.key == k) with
    | false => exact find_agree hk hTail
    | true =>
      rw [eq_of_beq hB, hk] at hEq
      exact congrArg some (acctEqL_eq (hEq.resolve_left Bool.false_ne_true))

/-- Piece-backed slots of a transaction, with the specs computed from the chain. -/
def dps (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey) (ps : List (List BufPiece)) :
    List (List BufPiece × Nat × SerializedAccSpec) :=
  (ps.zip (txAccSpecs c metas sg)).map fun x => (x.1, piecesLen x.1, x.2)

/-- Piece-backed entry state of a program transaction. -/
def fastTx (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (ps : List (List BufPiece)) :
    SvmState :=
  fastSerializeTx c (txAccSpecs c metas sg) (dps c metas sg ps) (txAccSpecs c metas sg).length
    (totalAccsBytes (txAccSpecs c metas sg)) ix wPid

/-- The pieces are the account data of the transaction's accounts, in order. -/
def piecesOk (c : Chain) (metas : List TxAccMeta) (ps : List (List BufPiece)) : Bool :=
  metas.length == ps.length &&
    (metas.zip ps).all fun x => (c.acctOrEmpty x.1.key).data.data.toList == (baOfPieces x.2).data.toList

/-- The piece-backed state is the serialized transaction. -/
theorem fast_eq {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {ps : List (List BufPiece)} (h : piecesOk c metas ps = true) :
    serializeTx c metas sg ix wPid = fastTx c metas sg ix ps := by
  rw [piecesOk, Bool.and_eq_true, beq_iff_eq] at h
  have hLen : (metas.zip (txAccSpecs c metas sg)).length = (dps c metas sg ps).length := by
    simp only [dps, List.length_map, List.length_zip, txAccSpecs_length, h.1, Nat.min_self]
  refine fastSerializeMem_eq_serializeTx c metas sg ix wPid _ _ _ _ rfl hLen (fun j h1 h2 => ?_) rfl rfl
  have hj : j < metas.length ∧ j < ps.length := by
    simp only [List.length_zip, txAccSpecs_length, Nat.min_self] at h1
    exact ⟨h1, h.1 ▸ h1⟩
  have hMem : (metas[j], ps[j]) ∈ metas.zip ps :=
    List.mem_iff_getElem.mpr ⟨j, by simp only [List.length_zip, Nat.lt_min]
                                    exact hj, List.getElem_zip⟩
  simp only [dps, List.getElem_map, List.getElem_zip]
  exact ⟨ba_eq (List.all_eq_true.mp h.2 _ hMem), trivial, trivial⟩

/-- Committed accounts read back from the post-memory equal the next chain's on every writable key. -/
def commitOk (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey) (mem : Ptr → UInt8) (target : Chain) :
    Bool :=
  metas.all fun m => !m.isWritable ||
    match (commitTx c metas sg { mem := mem }).accts m.key, target.accts m.key with
    | some a, some b => acctEqL a b
    | none, none => true
    | _, _ => false

/-- One kernel check per transaction: pieces, read-only agreement, successful run and commit readback. -/
def stepCheck (l l' : List ChainAcct) (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (ps : List (List BufPiece)) : Bool :=
  piecesOk (wCh l) metas ps && agree metas l l' &&
    match Core.dispatch ACC_MEM_LO (fastTx (wCh l) metas sg ix ps) with
    | .ok _ t => commitOk (wCh l) metas sg t.mem (wCh l')
    | .err _ _ => false

/-- **Checked step**: compiled `Core.dispatch` succeeds on the serialized transaction and commits to the
    next list chain. -/
theorem step_ok {l l' : List ChainAcct} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {ps : List (List BufPiece)} (h : stepCheck l l' metas sg ix ps = true) :
    ∃ t, Core.dispatch ACC_MEM_LO (serializeTx (wCh l) metas sg ix wPid) = .ok () t ∧
      commitTx (wCh l) metas sg t = wCh l' := by
  rw [stepCheck, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨hP, hA⟩, hR⟩ := h
  rw [fast_eq hP]
  cases hD : Core.dispatch ACC_MEM_LO (fastTx (wCh l) metas sg ix ps) with
  | err _ _ =>
    rw [hD] at hR
    cases hR
  | ok u t =>
    rw [hD] at hR
    refine ⟨t, rfl, chain_eq_of_accts_eq rfl rfl rfl rfl rfl rfl fun k => ?_⟩
    cases hw : metaIsWritable metas k with
    | false => exact (commitTx_readOnly_eq _ metas sg t hw).trans (find_agree hw hA)
    | true =>
      obtain ⟨m, hm, hmk⟩ := List.any_eq_true.mp hw
      simp only [Bool.and_eq_true, beq_iff_eq] at hmk
      have hC := List.all_eq_true.mp hR m hm
      rw [hmk.2, hmk.1, Bool.not_true, Bool.false_or,
        ← congrArg (·.accts k) (commitTx_congr_mem (wCh l) metas sg (s := t) (t := { mem := t.mem }) rfl)] at hC
      revert hC
      cases (commitTx (wCh l) metas sg t).accts k with
      | none =>
        cases (wCh l').accts k with
        | none => exact fun _ => rfl
        | some _ => exact fun hC => Bool.noConfusion hC
      | some a =>
        cases (wCh l').accts k with
        | none => exact fun hC => Bool.noConfusion hC
        | some b => exact fun hC => congrArg some (acctEqL_eq hC)

/-- `DepositInsurance` instruction data. -/
def depInsIx (amount : UInt64) : ByteArray := ⟨([IxOp.depositInsurance] ++ u64ToLeBytes amount).toArray⟩

/-- `CreateMarket` instruction data of the witness market. -/
def wCreateMktIx : ByteArray :=
  ByteArray.mk #[2] ++ encU64 1000 ++ encU64 7200 ++ encU64 6200 ++ encU64 0 ++ encU64 0 ++
    encU64 1000 ++ encU64 10_000_000 ++ encU64 0 ++ encU64 100 ++ encU64 1 ++ zeros 32 ++
    encU64 0 ++ encU16 5000

/-- `InitPortfolio` metas. -/
def initPflMetas (pflKey ownerKey : Pubkey) : List TxAccMeta := [⟨wDex, false⟩, ⟨pflKey, true⟩, ⟨ownerKey, false⟩]

/-- `InitPortfolio` instruction data. -/
def initPflIx : ByteArray := ⟨#[IxOp.initPortfolio]⟩

/-- Metas of the two deposit instructions (insurance into a market, collateral into a portfolio). -/
abbrev depM (tgt owner src : Pubkey) : List TxAccMeta := depositMetas wDex tgt owner src wMint wVlt splTokenProgId

/-- `InitDex` on the genesis accounts commits to `c1`. -/
theorem wRun1 : stepCheck wC0Accts wL1 initMetas [wPayer] initIx [[.zeros 136], [], mintP, [], [], []] = true := by
  decide +kernel

/-- `CreateMarket` commits `c1` to `c2`. -/
theorem wRun2 : stepCheck wL1 wL2 (cmMetas wDex wMkt wMint wOracle) [] wCreateMktIx
    [dexP 1 0 0 0, [.zeros 464], mintP, []] = true := by
  decide +kernel

/-- A funded portfolio image of the witness has only zero leg slots. -/
theorem pflP_legs : ∀ p ∈ [pflP wOwnerW 800, pflP wOwnerL 720], ∀ j, j < 8 →
    portfolioLayout.readSlotBytes (baOfPieces p) j = Core.Kernels.Specs.zeroLeg := by
  decide +kernel

end Percolator.Verify.AbstractResolveDebtWitRun

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtWitRun."
