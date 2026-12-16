import Percolator.Verify.AbstractOracleLinkedCalm
import Percolator.Verify.TypedOracleAdapterSpecs
import LeanSVM.Verify.Hygiene

/-!
`OracleAdapter.handleCrank` split at its Core CPI (Issue #176).

`crank_split` decomposes every successful run of `handleCrank` into: the account parse and its checks on the
entry state, a `Quiet` prefix whose only write above the stack is the adapter EWMA word, the
`invokeOracleUpdate` CPI builder, and the final `commitBasePublication`. All feed formats, the hybrid
fallback, the EWMA arm and the optional quote leg are covered by one syntax-directed search.
-/
namespace Percolator.Verify.AbstractOracleLinkedCrankSplit

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.SymExec
open LeanSVM.CPI LeanSVM.Math Percolator OracleAdapter
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator.Verify.AbstractOracleLinkedCalm

private theorem pure_scale64 (a b : UInt64) : PureM (scaleU64ToE6 a b) := by
  unfold scaleU64ToE6
  exact SvmPeel.PureOp.pureM

private theorem pure_scale64c (a b : UInt64) : PureM (scaleU64ToE6Ceil a b) := by
  haveI : ∀ a b, SvmPeel.PureOp (scaleU64ToE6 a b) := fun a b => ⟨pure_scale64 a b⟩
  unfold scaleU64ToE6Ceil
  exact SvmPeel.PureOp.pureM

private theorem pure_div128 (a b c : UInt64) : PureM (divU128By64 a b c) := by
  unfold divU128By64
  exact SvmPeel.PureOp.pureM

private theorem pure_div128c (a b c : UInt64) : PureM (divU128By64Ceil a b c) := by
  haveI : ∀ a b c, SvmPeel.PureOp (divU128By64 a b c) := fun a b c => ⟨pure_div128 a b c⟩
  unfold divU128By64Ceil
  exact SvmPeel.PureOp.pureM

private theorem pure_scale128 (a b c : UInt64) : PureM (scaleU128ToE6 a b c) := by
  haveI : ∀ a b, SvmPeel.PureOp (scaleU64ToE6 a b) := fun a b => ⟨pure_scale64 a b⟩
  haveI : ∀ a b c, SvmPeel.PureOp (divU128By64 a b c) := fun a b c => ⟨pure_div128 a b c⟩
  unfold scaleU128ToE6
  exact SvmPeel.PureOp.pureM

/-- `parseOracleFeed` only reads. -/
theorem pure_parse (feed : AccountView) (a b c : Ptr) (ft : UInt8)
    (p q : Bool) (m cs ct : UInt64) : PureM (parseOracleFeed feed a b c ft p q m cs ct) := by
  haveI : ∀ a b, SvmPeel.PureOp (scaleU64ToE6 a b) := fun a b => ⟨pure_scale64 a b⟩
  haveI : ∀ a b, SvmPeel.PureOp (scaleU64ToE6Ceil a b) := fun a b => ⟨pure_scale64c a b⟩
  haveI : ∀ a b c, SvmPeel.PureOp (divU128By64 a b c) := fun a b c => ⟨pure_div128 a b c⟩
  haveI : ∀ a b c, SvmPeel.PureOp (divU128By64Ceil a b c) := fun a b c => ⟨pure_div128c a b c⟩
  haveI : ∀ a b c, SvmPeel.PureOp (scaleU128ToE6 a b c) := fun a b c => ⟨pure_scale128 a b c⟩
  unfold parseOracleFeed
  dsimp only
  repeat'
    first
    | exact SvmPeel.PureOp.pureM
    | refine PureM.bind SvmPeel.PureOp.pureM fun _ => ?_
    | refine PureM.ite _ (fun _ => ?_) fun _ => ?_

/-- `prepareHybridBase` only reads. -/
theorem pure_hybrid (adp mkt feed perc : AccountView) (len cs : UInt64) (ft : UInt8) (v : Bool) :
    PureM (prepareHybridBase adp mkt feed perc len cs ft v) := by
  unfold prepareHybridBase basePublicationId requireHybridFallback
  dsimp only
  repeat'
    first
    | exact SvmPeel.PureOp.pureM
    | refine PureM.bind SvmPeel.PureOp.pureM fun _ => ?_
    | refine PureM.ite _ (fun _ => ?_) fun _ => ?_

theorem calm_parse {W : Ptr → Prop} (feed : AccountView) (a b c : Ptr) (ft : UInt8)
    (p q : Bool) (m cs ct : UInt64) : Calm W 0 (parseOracleFeed feed a b c ft p q m cs ct) :=
  haveI : SvmPeel.PureOp (parseOracleFeed feed a b c ft p q m cs ct) := ⟨pure_parse feed a b c ft p q m cs ct⟩
  calm_pureOp _

theorem calm_hybrid {W : Ptr → Prop} (adp mkt feed perc : AccountView) (len cs : UInt64) (ft : UInt8) (v : Bool) :
    Calm W 0 (prepareHybridBase adp mkt feed perc len cs ft v) :=
  haveI : SvmPeel.PureOp (prepareHybridBase adp mkt feed perc len cs ft v) :=
    ⟨pure_hybrid adp mkt feed perc len cs ft v⟩
  calm_pureOp _

theorem calm_mulDiv64Ceil {W : Ptr → Prop} (a b d : UInt64) : Calm W 8 (mulDiv64Ceil a b d) := by
  apply calm_mono
  case h =>
    unfold mulDiv64Ceil
    calm_auto
  case hk => decide

theorem calm_crankStep {W : Ptr → Prop} (o f r fb cfg cs ls : UInt64) (e : Bool) :
    Calm W 24 (computeCrankStep o f r fb cfg cs ls e) := by
  apply calm_mono
  case h =>
    unfold computeCrankStep
    calm_auto
  case hk => decide

/-- The crank continuation at its CPI: the builder and the publication commit. -/
def CrankTail (adp mkt orac perc : AccountView) (T : SolanaM Unit) : Prop :=
  ∃ newP fs fe nb cs, T = (invokeOracleUpdate adp mkt orac perc newP fs fe >>= fun _ =>
    commitBasePublication (dataPtr adp) nb cs)

theorem crank_tail_leads {W : Ptr → Prop} (adp mkt orac perc : AccountView) (newP : UInt64) (fs : UInt8)
    (fe nb cs : UInt64) : Leads W 0 (CrankTail adp mkt orac perc)
      (invokeOracleUpdate adp mkt orac perc newP fs fe >>= fun _ => commitBasePublication (dataPtr adp) nb cs) :=
  leads_tail ⟨_, _, _, _, _, rfl⟩

local macro "leads_auto" : tactic => `(tactic| repeat' first
  | with_reducible exact crank_tail_leads _ _ _ _ _ _ _ _ _
  | with_reducible apply leads_bind | with_reducible apply leads_ite
  | with_reducible exact calm_pureOp _ | with_reducible exact calm_mulDiv64 _ _ _
  | with_reducible exact calm_clock | with_reducible exact calm_storeU64 _ _ _ (fun _ h => h)
  | with_reducible exact calm_parse .. | with_reducible exact calm_hybrid ..
  | with_reducible exact calm_mulDiv64Ceil _ _ _ | with_reducible exact calm_crankStep ..
  | with_reducible apply calm_bind | with_reducible apply calm_ite
  | with_reducible intro _ | with_reducible split
  | (dsimp only
     done))

/-- **Crank split.** A successful `handleCrank` run parses five non-duplicate accounts on the entry state,
    checks the adapter owner and size, runs a prefix that writes above the stack only inside the adapter EWMA
    word, and ends with the Core CPI builder followed by the publication commit. -/
theorem crank_split {input : Ptr} {s t : SvmState} (hRoom : 4096 ≤ s.stackSp.toNat)
    (h : handleCrank input s = .ok () t) :
    ∃ (n : UInt64) (adp : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (mkt feed orac perc : AccountView)
      (u sQ : SvmState) (newP : UInt64) (fs : UInt8) (fe nb cs : UInt64),
      parseIxOnly input s = .ok (n, adp, ix, progId) s ∧ n ≥ 5 ∧ nextCursor adp s = .ok mkt s ∧
      nextCursor mkt s = .ok feed s ∧ nextCursor feed s = .ok orac s ∧ nextCursor orac s = .ok perc s ∧
      (s.readU8 adp = ABI.nonDupMarker ∧ s.readU8 mkt = ABI.nonDupMarker ∧ s.readU8 feed = ABI.nonDupMarker ∧
        s.readU8 orac = ABI.nonDupMarker ∧ s.readU8 perc = ABI.nonDupMarker) ∧
      readPubkey s (ownerPtr adp) = readPubkey s progId ∧
      validAdapterSize (s.readU64 (adp + ABI.accDataLenOffset)) = true ∧
      Quiet (fun x => WSpan (dataPtr adp + AdpOff.ewmaPrice) 8 x) s u ∧
      s.stackSp.toNat ≤ u.stackSp.toNat + 4096 ∧
      invokeOracleUpdate adp mkt orac perc newP fs fe u = .ok () sQ ∧
      commitBasePublication (dataPtr adp) nb cs sQ = .ok () t := by
  obtain ⟨⟨n, adp, ix, progId⟩, hParse, h⟩ := step_parseIxOnly h
  svm_symexec h
  refine Exists.elim (leads_run (n := 4096) (W := fun x => WSpan (dataPtr adp + AdpOff.ewmaPrice) 8 x)
    (Tail := CrankTail adp mkt oracAuthPda percProg) ?L hRoom h) ?hk
  case L =>
    apply leads_mono
    case h => leads_auto
    case hk => decide
  rintro u ⟨T, hQ, hB, ⟨newP, fs, fe, nb, cs, rfl⟩, hT⟩
  obtain ⟨_, sQ, hInv, hCommit⟩ := (bind_ok_iff ..).mp hT
  exact ⟨n, adp, ix, progId, mkt, feed, oracAuthPda, percProg, u, sQ, newP, fs, fe, nb, cs, hParse, hreq, hcursor,
    hcursor_1, hcursor_2, hcursor_3, ⟨hreq_1.1.1.1.1, hreq_1.1.1.1.2, hreq_1.1.1.2, hreq_1.1.2, hreq_1.2⟩, hreq_2,
    hreq_3, hQ, hB, hInv, hCommit⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOracleLinkedCrankSplit."
end Percolator.Verify.AbstractOracleLinkedCrankSplit
