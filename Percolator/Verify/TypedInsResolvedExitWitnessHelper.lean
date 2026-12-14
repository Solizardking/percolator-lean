import Percolator.Verify.TypedInsResolvedExitWitnessFixture
import Percolator.Verify.TypedInsDelayedExitBridge
import LeanSVM.Verify.WitnessAuto
import LeanSVM.Verify.Hygiene

/-!
# Fast `WitnessAuto` Dispatch & `commitTx` Equality Helpers (Issue #163)

Reusable `WitnessAuto.fastSerializeTxWithCpi` helpers for executing real compiled
`InsuranceModule.dispatch` and `Core.dispatch` transactions with zero `#eval` on `serializeTx`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsResolvedExitWitnessHelper

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WitnessAuto
open Percolator Percolator.InsuranceModule
open Percolator.Verify.TypedInsDelayedExitFixture
open Percolator.Verify.TypedInsDelayedExitBridge
open Percolator.Verify.TypedInsResolvedExitWitnessFixture

def mkSpec (k own : Pubkey) (sig wrt exec : Bool) (dlen : UInt64) : SerializedAccSpec :=
  { isDup := false, dupIdx := ABI.nonDupMarker,
    isSigner := if sig then 1 else 0,
    isWritable := if wrt then 1 else 0,
    isExecutable := if exec then 1 else 0,
    key := k, owner := own, lamports := 10000000, dataLen := dlen }

def acctEqb (a b : ChainAcct) : Bool :=
  a.key == b.key && a.owner == b.owner && a.lamports == b.lamports &&
    a.data.data == b.data.data && a.executable == b.executable

theorem acctEqb_eq {a b : ChainAcct} (h : acctEqb a b = true) : a = b := by
  cases a with
  | mk k1 o1 l1 d1 e1 =>
    cases b with
    | mk k2 o2 l2 d2 e2 =>
      unfold acctEqb at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨hk, ho⟩, hl⟩, hd⟩, he⟩ := h
      subst hk ho hl he
      cases d1 with
      | mk arr1 =>
        cases d2 with
        | mk arr2 =>
          dsimp only at hd
          subst hd
          rfl

def optAcctEqb : Option ChainAcct → Option ChainAcct → Bool
  | none, none => true
  | some a, some b => acctEqb a b
  | _, _ => false

theorem optAcctEqb_eq {a b : Option ChainAcct} (h : optAcctEqb a b = true) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some _ => exact Bool.noConfusion h
  | some x =>
    cases b with
    | none => exact Bool.noConfusion h
    | some y => exact congrArg some (acctEqb_eq h)

def checkedResult (result : SvmStep Unit) (post : SvmState → Prop)
    [∀ t, Decidable (post t)] : Bool :=
  match result with
  | .ok _ t => decide (post t)
  | .err _ _ => false

theorem checkedResult_ok {result : SvmStep Unit} {post : SvmState → Prop}
    [∀ t, Decidable (post t)] (h : checkedResult result post = true) :
    ∃ sPost, result = .ok () sPost ∧ post sPost := by
  unfold checkedResult at h
  cases hR : result with
  | err _ _ => simp [hR] at h
  | ok u t =>
    cases u
    simp only [hR, decide_eq_true_eq] at h
    exact ⟨t, rfl, h⟩

theorem chain_eq_of_accts_eq {c1 c2 : Chain}
    (hSl : c1.slot = c2.slot) (hEst : c1.epochStartTimestamp = c2.epochStartTimestamp)
    (hEp : c1.epoch = c2.epoch) (hLse : c1.leaderScheduleEpoch = c2.leaderScheduleEpoch)
    (hUt : c1.unixTimestamp = c2.unixTimestamp) (hRent : c1.rent = c2.rent)
    (hAccts : ∀ k, c1.accts k = c2.accts k) : c1 = c2 := by
  cases c1 with
  | mk a1 sl1 est1 ep1 lse1 ut1 r1 kc1 =>
    cases c2 with
    | mk a2 sl2 est2 ep2 lse2 ut2 r2 kc2 =>
      dsimp only at hSl hEst hEp hLse hUt hRent hAccts
      subst hSl hEst hEp hLse hUt hRent
      have hFun : a1 = a2 := funext hAccts
      subst hFun
      rfl

def fastSerializeLinkedInsTx (c : Chain) (specs : List SerializedAccSpec)
    (dpairs : List (List BufPiece × Nat × SerializedAccSpec)) (specsLen totalAccs : Nat)
    (ix : ByteArray) (modId coreId : Pubkey) : SvmState :=
  { fastSerializeTxWithCpi c specs dpairs specsLen totalAccs ix modId
      (calleeLinkedProgramCpiHandler coreId Core.dispatch defaultCpiHandler) with
    linkedCalleeProgs := [pubkeyToBytes coreId] }

theorem fastSerializeMem_eq_serializeLinkedInsTx (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (modId coreId : Pubkey)
    (specs : List SerializedAccSpec) (dpairs : List (List BufPiece × Nat × SerializedAccSpec))
    (specsLen totalAccs : Nat)
    (hSp : txAccSpecs c metas signers = specs)
    (hPLen : (metas.zip specs).length = dpairs.length)
    (hAll : ∀ j (h1 : j < (metas.zip specs).length) (h2 : j < dpairs.length),
      (c.acctOrEmpty ((metas.zip specs)[j]'h1).1.key).data = baOfPieces (dpairs[j]'h2).1 ∧
      piecesLen (dpairs[j]'h2).1 = (dpairs[j]'h2).2.1 ∧
      ((metas.zip specs)[j]'h1).2 = (dpairs[j]'h2).2.2)
    (hLen : specs.length = specsLen) (hTot : totalAccsBytes specs = totalAccs) :
    serializeLinkedInsTx c metas signers ix modId coreId =
      fastSerializeLinkedInsTx c specs dpairs specsLen totalAccs ix modId coreId := by
  unfold serializeLinkedInsTx fastSerializeLinkedInsTx
  rw [fastSerializeMem_eq_serializeTxWithCpi c metas signers ix modId
    (calleeLinkedProgramCpiHandler coreId Core.dispatch defaultCpiHandler)
    specs dpairs specsLen totalAccs hSp hPLen hAll hLen hTot]

/-- Check that `commitTx` matches `target` on all writable keys in `metas` and preserves
    non-writable keys unchanged when `c` and `target` already agree off `dirty`. -/
theorem commitTx_eq_target {c target : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {sPost : SvmState} (hSl : (commitTx c metas sg sPost).slot = target.slot)
    (hWrt : ∀ k, metaIsWritable metas k = true → (commitTx c metas sg sPost).accts k = target.accts k)
    (hClean : ∀ k, metaIsWritable metas k = false → c.accts k = target.accts k)
    (hEst : (commitTx c metas sg sPost).epochStartTimestamp = target.epochStartTimestamp := by rfl)
    (hEp : (commitTx c metas sg sPost).epoch = target.epoch := by rfl)
    (hLse : (commitTx c metas sg sPost).leaderScheduleEpoch = target.leaderScheduleEpoch := by rfl)
    (hUt : (commitTx c metas sg sPost).unixTimestamp = target.unixTimestamp := by rfl)
    (hRent : (commitTx c metas sg sPost).rent = target.rent := by rfl) :
    commitTx c metas sg sPost = target := by
  apply chain_eq_of_accts_eq hSl hEst hEp hLse hUt hRent
  intro k
  cases hw : metaIsWritable metas k with
  | true => exact hWrt k hw
  | false =>
    have hUnch : (commitTx c metas sg sPost).accts k = c.accts k :=
      TypedWithdrawQueueNiAgave.receipt_readOnly_frame c metas sg sPost
        (fun m hm hmw heq => by
          subst heq
          have : metaIsWritable metas m.key = true := by
            unfold metaIsWritable
            exact List.any_eq_true.mpr ⟨m, hm, by simp [hmw]⟩
          rw [this] at hw
          exact Bool.noConfusion hw)
    exact hUnch.trans (hClean k hw)

/-- Helper to prove `rChainOf` accounts agree at any key not in a given list of changed keys. -/
theorem rChainOf_accts_eq_of_ne (sl1 sl2 : UInt64)
    (d1 m1 p1 a1 b1 da1 sb1 v1 w1 l1 d2 m2 p2 a2 b2 da2 sb2 v2 w2 l2 : List BufPiece)
    {k : Pubkey}
    (hd : d1 = d2 ∨ k ≠ fDexKey) (hm : m1 = m2 ∨ k ≠ fMktKey) (hp : p1 = p2 ∨ k ≠ fInsPool)
    (ha : a1 = a2 ∨ k ≠ fRecA) (hb : b1 = b2 ∨ k ≠ fRecB) (hda : da1 = da2 ∨ k ≠ fDestA)
    (hsb : sb1 = sb2 ∨ k ≠ fSrcB) (hv : v1 = v2 ∨ k ≠ fVaultKey)
    (hw : w1 = w2 ∨ k ≠ rPflW) (hl : l1 = l2 ∨ k ≠ rPflL) :
    (rChainOf sl1 d1 m1 p1 a1 b1 da1 sb1 v1 w1 l1).accts k =
      (rChainOf sl2 d2 m2 p2 a2 b2 da2 sb2 v2 w2 l2).accts k := by
  unfold rChainOf
  rw [mkChain_accts, mkChain_accts]
  have step : ∀ {x y : ChainAcct} {xs ys : List ChainAcct},
      x.key = y.key → (x.key = k → x = y) →
      xs.find? (fun a => a.key == k) = ys.find? (fun a => a.key == k) →
      (x :: xs).find? (fun a => a.key == k) = (y :: ys).find? (fun a => a.key == k) := by
    intro x y xs ys hK hEq hTail
    simp only [List.find?]
    rw [hK]
    cases hB : (y.key == k) with
    | false => exact hTail
    | true =>
      have hk : x.key = k := hK.trans (eq_of_beq hB)
      rw [hEq hk]
  refine step rfl (fun hk => ?_) (step rfl (fun hk => ?_) (step rfl (fun _ => rfl)
    (step rfl (fun hk => ?_) (step rfl (fun hk => ?_) (step rfl (fun _ => rfl)
    (step rfl (fun hk => ?_) (step rfl (fun hk => ?_) (step rfl (fun _ => rfl)
    (step rfl (fun hk => ?_) (step rfl (fun _ => rfl) (step rfl (fun hk => ?_)
    (step rfl (fun _ => rfl) (step rfl (fun _ => rfl) (step rfl (fun hk => ?_)
    (step rfl (fun hk => ?_) rfl)))))))))))))))
  · rcases hm with rfl | hne
    · rfl
    · exact absurd hk.symm hne
  · rcases hp with rfl | hne
    · rfl
    · exact absurd hk.symm hne
  · rcases hd with rfl | hne
    · rfl
    · exact absurd hk.symm hne
  · rcases ha with rfl | hne
    · rfl
    · exact absurd hk.symm hne
  · rcases hda with rfl | hne
    · rfl
    · exact absurd hk.symm hne
  · rcases hb with rfl | hne
    · rfl
    · exact absurd hk.symm hne
  · rcases hsb with rfl | hne
    · rfl
    · exact absurd hk.symm hne
  · rcases hv with rfl | hne
    · rfl
    · exact absurd hk.symm hne
  · rcases hw with rfl | hne
    · rfl
    · exact absurd hk.symm hne
  · rcases hl with rfl | hne
    · rfl
    · exact absurd hk.symm hne

theorem metaIsWritable_mem_dirty {metas : List TxAccMeta} {dirty : List Pubkey} {k : Pubkey}
    (hSub : metas.all (fun m => !m.isWritable || dirty.contains m.key) = true)
    (hw : metaIsWritable metas k = true) : k ∈ dirty := by
  unfold metaIsWritable at hw
  obtain ⟨m, hm, hmk⟩ := List.any_eq_true.mp hw
  simp only [Bool.and_eq_true, beq_iff_eq] at hmk
  have hM := List.all_eq_true.mp hSub m hm
  simp only [hmk.2, Bool.not_true, Bool.false_or] at hM
  rw [← hmk.1]
  exact List.mem_of_elem_eq_true hM

theorem metaIsWritable_false_ne {metas : List TxAccMeta} {k target : Pubkey}
    (hw : metaIsWritable metas k = false) (ht : metaIsWritable metas target = true) :
    k ≠ target := fun eq => by
  subst eq
  exact Bool.noConfusion (hw.symm.trans ht)

#print axioms checkedResult_ok
#print axioms chain_eq_of_accts_eq
#print axioms fastSerializeMem_eq_serializeLinkedInsTx
#print axioms commitTx_eq_target
#print axioms rChainOf_accts_eq_of_ne

end Percolator.Verify.TypedInsResolvedExitWitnessHelper

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsResolvedExitWitnessHelper."
