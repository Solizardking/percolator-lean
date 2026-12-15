import Percolator.Verify.TypedRewardDbOp4Acc

/-!
Pure invariant reconstruction for `op4` (`claimQuote`), closing
`CompleteRewardDbInv a (cut L e b f p q) d` with zero assumed premises.
-/
namespace Percolator.Verify.TypedRewardDbOp4Pres

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountTrace
open Percolator.Verify.AbstractRewardAccountComplete
open Percolator.Verify.TypedRewardDbFrame
open Percolator.Verify.TypedRewardDbOp4Exec
open Percolator.Verify.TypedRewardDbOp4Frame
open Percolator.Verify.TypedRewardDbOp4Acc

/-- `op4` (`claimQuote`) preserves `CompleteRewardDbInv` with zero assumed premises. -/
theorem op4 {a e r : Pubkey} {L : RewardDbLayout} {c d : AccountDb} {t : RewardDbTxn}
    {b f : Rows} {p q : List Pubkey}
    (h : Run a L c d t 4) (sp : Split L e r b f p q) (ep : AtKey t 1 e) (rc : AtKey t 2 r) :
    CompleteRewardDbInv a (cut L e b f p q) d := by
  have inv := h.1
  obtain ⟨u, ok, eq⟩ := h.2.2.2.2.2
  obtain ⟨fr, obs⟩ := mask4_and_obs4 h sp ep rc ok eq
  have hMgR := obs.1
  have hRowMem := op4_row_mem sp
  have hRecR := op4_rc_bound inv sp
  have hFstEq := cut_fst_eq L e r b f p q sp
  have hRowNd := (inv.receipts.settled _ hRowMem).1
  have hEpWord (off : UInt64) (hf : off.toNat + 8 ≤ 96) : dbWord d e off = dbWord c e off :=
    byteArrayReadU64_eq_of_bytes fun i hi => op4_ep_frozen inv fr sp (off.toNat + i) (by omega)
  have hAcc : RewardDbInv (cut L e b f p q) d := op4_accounting inv fr sp obs
  have hRec : RewardReceiptExact (cut L e b f p q) d := by
    have hR := receipt4 inv fr sp hMgR
    have hRowSett (row : Pubkey × List Pubkey) (hm : row ∈ b ++ f) :
        row.2.Nodup ∧ ∀ k, k ∈ row.2 ↔
          RewardReceiptBound (cut L e b f p q) d k row.1 (dbWord d row.1 EpochOff.epochId) := by
      have hMem := op4_row_in_old sp row hm
      have hId : dbWord d row.1 EpochOff.epochId = dbWord c row.1 EpochOff.epochId := by
        unfold dbWord
        rw [(op4_other_row_same inv fr sp row hm).1]
      refine ⟨(inv.receipts.settled row hMem).1, fun k => ?_⟩
      rw [hR, hId, ← (inv.receipts.settled row hMem).2 k]
      exact ⟨fun hk => ⟨fun hEq => op4_no_e_bf inv sp row hm
        ((recUniq hRecR).mp (hEq ▸ ((inv.receipts.settled row hMem).2 k).mp hk)).1, hk⟩,
        fun hk => hk.2⟩
    refine ⟨?_, ?_, inv.receipts.inactive, ?_, ?_, ?_⟩
    · intro aEp hAct k
      have hId : dbWord d aEp EpochOff.epochId = dbWord c aEp EpochOff.epochId := by
        unfold dbWord
        rw [(op4_act_ep_same inv fr sp hAct).1]
      rw [hR, hId, ← inv.receipts.active aEp hAct k]
      have hNeE : aEp ≠ e := fun hEq =>
        (inv.epochs.active aEp hAct).2.2.2.2.1 (hEq ▸ List.mem_map_of_mem hRowMem)
      exact ⟨fun hk => ⟨fun hEq => hNeE
        ((recUniq hRecR).mp (hEq ▸ (inv.receipts.active aEp hAct k).mp hk)).1, hk⟩,
        fun hk => hk.2⟩
    · intro aEp hAct k j hB
      exact inv.receipts.activeComplete aEp hAct k j ((hR k aEp j).mp hB).2
    · intro row hrow
      rcases List.mem_append.mp hrow with h1 | h2
      · exact hRowSett row (List.mem_append_left f h1)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · refine ⟨nodup_drop_mid hRowNd, fun k => ?_⟩
          rw [hR, hEpWord EpochOff.epochId (by decide), ← (inv.receipts.settled _ hRowMem).2 k]
          constructor
          · intro hk
            refine ⟨mem_split_ne_r hRowNd hk, ?_⟩
            rcases List.mem_append.mp hk with h1 | h2
            · exact List.mem_append_left _ h1
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
          · rintro ⟨hNe, hk⟩
            rcases List.mem_append.mp hk with h1 | h2
            · exact List.mem_append_left _ h1
            · rcases List.mem_cons.mp h2 with rfl | h3
              · exact False.elim (hNe rfl)
              · exact List.mem_append_right _ h3
        · exact hRowSett row (List.mem_append_right b h3)
    · intro row hrow k j hB
      obtain ⟨hNe, hBOld⟩ := (hR k row.1 j).mp hB
      rcases List.mem_append.mp hrow with h1 | h2
      · exact inv.receipts.settledComplete row (op4_row_in_old sp row (List.mem_append_left _ h1)) k j hBOld
      · rcases List.mem_cons.mp h2 with rfl | h3
        · have hk := inv.receipts.settledComplete _ hRowMem k j hBOld
          rcases List.mem_append.mp hk with h1 | h2
          · exact List.mem_append_left _ h1
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact False.elim (hNe rfl)
            · exact List.mem_append_right _ h3
        · exact inv.receipts.settledComplete row (op4_row_in_old sp row (List.mem_append_right _ h3)) k j hBOld
    · intro ep' hNotA hNotS k j hB
      rw [hFstEq] at hNotS
      exact inv.receipts.untracked ep' hNotA hNotS k j ((hR k ep' j).mp hB).2
  have hEps : RewardEpochBinding (cut L e b f p q) d := by
    have hRowEp (row : Pubkey × List Pubkey) (hm : row ∈ b ++ f) :
        dbOwner d row.1 = L.progId ∧ (dbWord d row.1 EpochOff.magic).toUInt32 = MAGIC_EPOCH ∧
        dbPubkey d row.1 EpochOff.cfg = L.cfgKey ∧ dbByte d row.1 EpochOff.settled ≠ 0 := by
      have hSp := inv.epochs.settled row (op4_row_in_old sp row hm)
      have hEq := (op4_other_row_same inv fr sp row hm).1
      refine ⟨(fr.owner _).trans hSp.1, ?_, ?_, ?_⟩
      · unfold dbWord
        rw [hEq]
        exact hSp.2.1
      · unfold dbPubkey dbWord
        rw [hEq]
        exact hSp.2.2.1
      · unfold dbByte
        rw [hEq]
        exact hSp.2.2.2
    refine ⟨?_, ?_, ?_, hFstEq.symm ▸ inv.epochs.settledDistinct⟩
    · change (dbWord d L.cfgKey RewOff.magic).toUInt32 = MAGIC_REWARD
      have hMg : dbWord d L.cfgKey RewOff.magic = dbWord c L.cfgKey RewOff.magic :=
        byteArrayReadU64_eq_of_bytes fun i hi => op4_cfg_frozen inv fr sp (0 + i) (Or.inl (by omega))
      rw [hMg]
      exact inv.epochs.cfgMagic
    · intro aEp hAct
      have hA := inv.epochs.active aEp hAct
      have hEq := (op4_act_ep_same inv fr sp hAct).1
      refine ⟨(fr.owner _).trans hA.1, ?_, ?_, ?_, hFstEq.symm ▸ hA.2.2.2.2.1,
        (op4_cfg_pk inv fr sp RewOff.activeEpochAcc (by decide)).trans hA.2.2.2.2.2⟩
      · unfold dbWord
        rw [hEq]
        exact hA.2.1
      · unfold dbPubkey dbWord
        rw [hEq]
        exact hA.2.2.1
      · unfold dbByte
        rw [hEq]
        exact hA.2.2.2.1
    · intro row hrow
      rcases List.mem_append.mp hrow with h1 | h2
      · exact hRowEp row (List.mem_append_left f h1)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · have hSp := inv.epochs.settled _ hRowMem
          refine ⟨(fr.owner _).trans hSp.1, ?_, ?_, ?_⟩
          · rw [hEpWord EpochOff.magic (by decide)]
            exact hSp.2.1
          · unfold dbPubkey
            rw [hEpWord EpochOff.cfg (by decide), hEpWord (EpochOff.cfg + 8) (by decide),
              hEpWord (EpochOff.cfg + 16) (by decide), hEpWord (EpochOff.cfg + 24) (by decide)]
            exact hSp.2.2.1
          · change byteArrayRead (dbData d e) EpochOff.settled.toNat ≠ 0
            rw [op4_ep_frozen inv fr sp EpochOff.settled.toNat (by decide)]
            exact hSp.2.2.2
        · exact hRowEp row (List.mem_append_right b h3)
  exact ⟨hAcc, hRec, hEps,
    AbstractRewardAccountOpStart.custody_rebuild inv.custody L.activeEpoch? L.activeReceipts
      (b ++ (e, p ++ q) :: f) (fr.owner _)
      (fun off ho => op4_cfg_frozen inv fr sp off (Or.inl (by omega)))
      (op4_vault_frozen inv fr sp (Or.inl rfl))
      (op4_vault_frozen inv fr sp (Or.inr rfl))⟩

end Percolator.Verify.TypedRewardDbOp4Pres

#print axioms Percolator.Verify.TypedRewardDbOp4Pres.op4
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardDbOp4Pres."
