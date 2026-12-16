import Percolator.Verify.AbstractRewardBurnStage
import Percolator.Verify.AbstractRewardDbPres
import Percolator.Verify.AbstractRewardOpenForeign
import Percolator.Verify.AbstractRewardOpenOp2
import Percolator.Verify.AbstractRewardOpenOp3
import Percolator.Verify.AbstractRewardOpenOp4
import Percolator.Verify.AbstractRewardOpenOp1Mask

/-!
Capstone closure for Percolator Issue `#151`:
1. `op1_linked_preserves_inv`: real-funding `StartEpoch` preserves `CompleteRewardDbInv`.
2. `openRewardDbStep_preserves_inv` / `openRewardDbTrace_preserves_inv`: every step and arbitrary-length
   open-world trace (real linked Core `StartEpoch`, `RewardDbForeignStep`, Ops 0/2/3/4, `revert`,
   `slot`) preserves `CompleteRewardDbInv`.
3. `openRewardDbTrace_quote_and_escrow_safety`: quote pot conservation, pending liability backing,
   per-receipt bidder claim bounds, and active-epoch target escrow backing.
4. `openRewardDbTrace_claimQuote_liveness` & `openRewardDbTrace_settleEpoch_liveness_spl_burn`.
-/
namespace Percolator.Verify.AbstractRewardOpenTrace

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountTrace
open Percolator.Verify.AbstractRewardAccountComplete
open Percolator.Verify.AbstractRewardAccountOpStart Percolator.Verify.AbstractRewardAccountOpBid
open Percolator.Verify.AbstractRewardAccountOpSettle Percolator.Verify.AbstractRewardAccountOpClaim
open Percolator.Verify.AbstractRewardAccountVerifiedTrace Percolator.Verify.AbstractRewardAccountLiveness
open Percolator.Verify.AbstractRewardAccountNativePost Percolator.Verify.AbstractRewardAccountBurnSettle
open Percolator.Verify.AbstractRewardAccountNativeStage Percolator.Verify.AbstractRewardAccountNativeSettle
open Percolator.Verify.TypedRewardCompiledTrace
open Percolator.Verify.AbstractRewardClaimTail
open Percolator.Verify.AbstractRewardTraceInv
open Percolator.Verify.AbstractRewardClaimExists
open Percolator.Verify.AbstractRewardSettleAndTrace
open Percolator.Verify.AbstractRewardBurnPre
open Percolator.Verify.AbstractRewardBurnStage
open Percolator.Verify.AbstractRewardDbWorld
open Percolator.Verify.AbstractRewardDbPres
open Percolator.Verify.AbstractRewardOpenDefs
open Percolator.Verify.AbstractRewardOpenStrip
open Percolator.Verify.AbstractRewardOpenForeign
open Percolator.Verify.AbstractRewardOpenOp2
open Percolator.Verify.AbstractRewardOpenOp3
open Percolator.Verify.AbstractRewardOpenOp4
open Percolator.Verify.AbstractRewardOpenOp1Slots
open Percolator.Verify.AbstractRewardOpenOp1Mask

theorem op1_linked_preserves_inv {a e coreProgId : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    {t : RewardDbTxn}
    (inv : CompleteRewardDbInv a L c) (hDist : CoreProgramIdsDistinct L coreProgId)
    (hb : t.Bound L c) (ho : byteArrayRead t.ix 0 = 1) (ep : AtKey t 1 e)
    (idle : L.activeEpoch? = none) (fresh : e ∉ L.settledEpochs.map Prod.fst)
    (ok : SucceedsLinked t L coreProgId c d) :
    CompleteRewardDbInv a (L.start e) d := by
  obtain ⟨_, u, hDisp, eq⟩ := ok
  obtain ⟨fr, obs⟩ := mask1_and_obs1_linked inv hDist hb ho ep hDisp eq
  have hNeC := inv.accounting.binding.not_vault inv.accounting.binding.cfgOwner
  have hNeE := inv.accounting.binding.not_vault obs.1
  refine op1_preserves_of_pull inv idle fresh fr.owner ?_ ?_ ?_
    obs.1 obs.2.1 obs.2.2.1 obs.2.2.2.1 obs.2.2.2.2.1 obs.2.2.2.2.2.1
    obs.2.2.2.2.2.2.1 obs.2.2.2.2.2.2.2.1 obs.2.2.2.2.2.2.2.2.1 obs.2.2.2.2.2.2.2.2.2.1
    obs.2.2.2.2.2.2.2.2.2.2.2
  · intro i hi
    apply fr.byte
    intro hw
    have hNe : L.cfgKey ≠ e := fun hEq =>
      (by decide : MAGIC_REWARD ≠ 0) (inv.epochs.cfgMagic.symm.trans (hEq ▸ obs.2.1))
    rcases hw with (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩) | ⟨_, a1, a2⟩ | hE
    · exact h1 inv.accounting.binding.cfgOwner
    · exact hNeC.1 h1
    · exact hNeC.2 h1
    · omega
    · exact hNe hE
  · intro k hOwn hC hE
    have hNeV := inv.accounting.binding.not_vault hOwn
    apply fr.same
    intro _ hw
    rcases hw with (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩) | ⟨h1, _⟩ | h1
    · exact h1 hOwn
    · exact hNeV.1 h1
    · exact hNeV.2 h1
    · exact hC h1
    · exact hE h1
  · intro k hk i hi
    apply fr.byte
    intro hw
    rcases hw with (⟨_, h1, h2⟩ | ⟨_, a1, a2⟩ | ⟨_, a1, a2⟩) | ⟨h1, _⟩ | h1
    · exact hk.elim h1 h2
    · omega
    · omega
    · exact hk.elim (fun h => hNeC.1 (h1.symm.trans h)) (fun h => hNeC.2 (h1.symm.trans h))
    · exact hk.elim (fun h => hNeE.1 (h1.symm.trans h)) (fun h => hNeE.2 (h1.symm.trans h))

theorem openRewardDbStep_distinct {authPda coreProgId : Pubkey}
    {L L' : RewardDbLayout} {c d : AccountDb}
    (hDist : CoreProgramIdsDistinct L coreProgId)
    (step : OpenRewardDbStep authPda coreProgId L c L' d) :
    CoreProgramIdsDistinct L' coreProgId := by
  cases step with
  | init _ _ _ _ => exact hDist
  | startEpoch _ _ _ _ _ _ _ _ => exact hDist
  | submitBid _ _ _ _ _ _ _ _ _ => exact hDist
  | settleEpoch _ _ _ _ _ _ _ => exact hDist
  | claimQuote _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hDist
  | revert _ _ _ _ _ => exact hDist
  | slot _ _ => exact hDist
  | foreign _ => exact hDist

theorem openRewardDbStep_preserves_inv {authPda coreProgId : Pubkey}
    {L L' : RewardDbLayout} {c d : AccountDb}
    (inv : CompleteRewardDbInv authPda L c)
    (hDist : CoreProgramIdsDistinct L coreProgId)
    (step : OpenRewardDbStep authPda coreProgId L c L' d) :
    CompleteRewardDbInv authPda L' d := by
  cases step with
  | init _ opcode bound run =>
    exact False.elim (op0_linked_impossible inv bound opcode run)
  | startEpoch epKey _ idle fresh epochMeta opcode bound run =>
    exact op1_linked_preserves_inv inv hDist bound opcode epochMeta idle fresh run
  | submitBid epKey rcKey unsigned active epochMeta receiptMeta opcode bound run =>
    exact op2_linked_preserves_inv inv hDist unsigned bound opcode active epochMeta receiptMeta run
  | settleEpoch epKey unsigned active epochMeta opcode bound run =>
    exact op3_linked_preserves_inv inv hDist unsigned bound opcode active epochMeta run
  | claimQuote epKey rcKey before after pre rest unsigned split epochMeta receiptMeta
      opcode bound run =>
    exact op4_linked_preserves_inv inv hDist unsigned bound opcode split epochMeta receiptMeta run
  | revert _ _ _ _ _ =>
    exact inv
  | slot next _ =>
    exact inv.slot next
  | foreign fStep =>
    exact completeRewardDb_foreignStep_preserves_inv inv fStep

theorem openRewardDbTrace_preserves_inv {authPda coreProgId : Pubkey}
    {L₀ L : RewardDbLayout} {c₀ c : AccountDb}
    (initial : CompleteRewardDbInv authPda L₀ c₀)
    (hDist : CoreProgramIdsDistinct L₀ coreProgId)
    (trace : OpenRewardDbTrace authPda coreProgId L₀ c₀ L c) :
    CompleteRewardDbInv authPda L c ∧ CoreProgramIdsDistinct L coreProgId := by
  induction trace with
  | refl => exact ⟨initial, hDist⟩
  | step _ s ih =>
    obtain ⟨hInv, hD⟩ := ih initial
    exact ⟨openRewardDbStep_preserves_inv hInv hD s, openRewardDbStep_distinct hD s⟩

theorem openRewardDbTrace_quote_and_escrow_safety {authPda coreProgId : Pubkey}
    {L₀ L : RewardDbLayout} {c₀ c : AccountDb}
    (initial : CompleteRewardDbInv authPda L₀ c₀)
    (hDist : CoreProgramIdsDistinct L₀ coreProgId)
    (trace : OpenRewardDbTrace authPda coreProgId L₀ c₀ L c) :
    (dbWord c L.cfgKey RewOff.activeQuote).toNat +
      (dbWord c L.cfgKey RewOff.rolloverQuote).toNat +
      (dbWord c L.cfgKey RewOff.pendingClaims).toNat ≤
        (dbWord c L.quoteVaultKey SPL_TOKEN_AMOUNT_OFF).toNat ∧
    L.liability c ≤ (dbWord c L.cfgKey RewOff.pendingClaims).toNat ∧
    (∀ {ep rc : Pubkey} {rs : List Pubkey}, (ep, rs) ∈ L.settledEpochs → rc ∈ rs →
      let e := dbEpoch c ep rs
      let b := (dbWord c rc BidOff.amount).toNat
      e.claimedBids + b ≤ e.totalBids ∧ e.claimedQuote + e.payout b ≤ e.quotePaid ∧
      e.payout b ≤ (dbWord c L.cfgKey RewOff.pendingClaims).toNat ∧
      e.payout b ≤ (dbWord c L.quoteVaultKey SPL_TOKEN_AMOUNT_OFF).toNat) ∧
    (∀ ep, L.activeEpoch? = some ep →
      (dbWord c ep EpochOff.totalBids).toNat ≤
        (dbWord c L.targetEscrowKey SPL_TOKEN_AMOUNT_OFF).toNat) := by
  have h := (openRewardDbTrace_preserves_inv initial hDist trace).1
  exact ⟨h.accounting.quoteBacking, h.accounting.pendingBacking,
    fun hp hr => h.accounting.claim_bounds hp hr, h.accounting.targetBacking⟩

private theorem claimPost_setLink {h : VerifyCpiHandler} {l : List (List UInt8)}
    {cfg ep rc bd qv dt : AccountView} {s u : SvmState}
    (hp : ClaimPost cfg ep rc bd qv dt s u) :
    ClaimPost cfg ep rc bd qv dt (setLink h l s) (setLink h l u) := hp

private theorem settlePost_setLink {h : VerifyCpiHandler} {l : List (List UInt8)}
    {cfg ep esc tm sink : AccountView} {s u : SvmState}
    (hp : SettlePost cfg ep esc tm sink s u) :
    SettlePost cfg ep esc tm sink (setLink h l s) (setLink h l u) := hp

theorem openRewardDbTrace_claimQuote_liveness {authPda coreProgId : Pubkey}
    {L₀ L : RewardDbLayout} {c₀ c : AccountDb} {tx : RewardDbTxn}
    {view : Pubkey → AccountView} {ep rc bd au dt qm tp : AccountView}
    {before after : List (AccountView × List AccountView)} {pre rest : List AccountView}
    (initial : CompleteRewardDbInv authPda L₀ c₀)
    (hDist : CoreProgramIdsDistinct L₀ coreProgId)
    (trace : OpenRewardDbTrace authPda coreProgId L₀ c₀ L c)
    (bound : tx.Bound L c) (opcode : byteArrayRead tx.ix 0 = 4)
    (reads : RewardDbReadback L c view (tx.serialize L c))
    (cfgMeta : (tx.metas[0]?).map TxAccMeta.key = some L.cfgKey)
    (inputs : CompiledClaimInput (tx.serialize L c) (L.atViews view)
      ep rc bd au dt qm tp before after pre rest) :
    ∃ postL, RewardModule.dispatch ACC_MEM_LO (serializeLinked tx L coreProgId c) = .ok () postL ∧
      SucceedsLinked tx L coreProgId c (commitTx c tx.metas tx.signers postL) ∧
      executeLinked tx L coreProgId c = commitTx c tx.metas tx.signers postL ∧
      ClaimPost (view L.cfgKey) ep rc bd (view L.quoteVaultKey) dt
        (serializeLinked tx L coreProgId c) postL := by
  obtain ⟨hInv, hDistL⟩ := openRewardDbTrace_preserves_inv initial hDist trace
  obtain ⟨post, hDisp, _, _, hPost⟩ := hInv.claimQuote_liveness reads cfgMeta inputs
  have hEq := dispatch_linked_eq_op4 hDistL bound opcode
  let postL := setLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId] post
  have hDispL : RewardModule.dispatch ACC_MEM_LO (serializeLinked tx L coreProgId c) =
      .ok () postL := by
    rw [hEq, hDisp]
    rfl
  refine ⟨postL, hDispL, ⟨cfgMeta, postL, hDispL, rfl⟩, ?_, ?_⟩
  · unfold executeLinked
    rw [hDispL]
  · rw [← addLink_serialize]
    exact claimPost_setLink hPost

theorem openRewardDbTrace_settleEpoch_liveness_spl_burn {a e coreProgId : Pubkey}
    {K L : RewardDbLayout} {d c : AccountDb} {t : RewardDbTxn}
    {v : Pubkey → AccountView} {au m p y : AccountView}
    (pre : BurnPre a e L c t v au m p y)
    (init : CompleteRewardDbInv a K d)
    (hDist : CoreProgramIdsDistinct K coreProgId)
    (tr : OpenRewardDbTrace a coreProgId K d L c)
    (bound : t.Bound L c) (opcode : byteArrayRead t.ix 0 = 3)
    (req : VerifiedSettleRequest (t.serialize L c) (v L.cfgKey) (v e) (v L.targetEscrowKey) m p)
    (j : DispatchAt ACC_MEM_LO (t.serialize L c) (v L.cfgKey) 3)
    (g : SettleGuards (t.serialize L c) j.n (v L.cfgKey) (v e) au (v L.targetEscrowKey) m p j.pid)
    (cs : (v L.cfgKey).nextCursor (t.serialize L c) = .ok (v e) (t.serialize L c) ∧
      (v e).nextCursor (t.serialize L c) = .ok au (t.serialize L c) ∧
      au.nextCursor (t.serialize L c) = .ok (v L.targetEscrowKey) (t.serialize L c) ∧
      (v L.targetEscrowKey).nextCursor (t.serialize L c) = .ok m (t.serialize L c) ∧
      m.nextCursor (t.serialize L c) = .ok p (t.serialize L c))
    (mode : (t.serialize L c).readU8 ((v L.cfgKey).dataPtr + RewOff.burnMode) = 0) :
    ∃ wL, RewardModule.dispatch ACC_MEM_LO (serializeLinked t L coreProgId c) = .ok () wL ∧
      SettlePost (v L.cfgKey) (v e) (v L.targetEscrowKey) m y
        (serializeLinked t L coreProgId c) wL := by
  obtain ⟨hInv, hDistL⟩ := openRewardDbTrace_preserves_inv init hDist tr
  have core := complete_settleCore hInv pre.active pre.reads req
  obtain ⟨c1, c2, c3, c4, c5⟩ := cs
  obtain ⟨w, hDisp, hPost⟩ := settleEpoch_dispatch_spl_burn j.parse c1 c2 c3 c4 c5 g pre.geo core
    j.len j.op mode rfl (fun z room eq mt => stageBurn hInv pre ⟨room, eq, mt⟩)
  have hEq := dispatch_linked_eq_op3 hInv hDistL bound opcode
  let wL := setLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId] w
  have hDispL : RewardModule.dispatch ACC_MEM_LO (serializeLinked t L coreProgId c) =
      .ok () wL := by
    rw [hEq, hDisp]
    rfl
  refine ⟨wL, hDispL, ?_⟩
  rw [← addLink_serialize]
  exact settlePost_setLink hPost

end Percolator.Verify.AbstractRewardOpenTrace

#print axioms Percolator.Verify.AbstractRewardOpenTrace.op1_linked_preserves_inv
#print axioms Percolator.Verify.AbstractRewardOpenTrace.openRewardDbStep_preserves_inv
#print axioms Percolator.Verify.AbstractRewardOpenTrace.openRewardDbTrace_preserves_inv
#print axioms Percolator.Verify.AbstractRewardOpenTrace.openRewardDbTrace_quote_and_escrow_safety
#print axioms Percolator.Verify.AbstractRewardOpenTrace.openRewardDbTrace_claimQuote_liveness
#print axioms Percolator.Verify.AbstractRewardOpenTrace.openRewardDbTrace_settleEpoch_liveness_spl_burn
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardOpenTrace."
