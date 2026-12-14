import Percolator.Verify.TypedVaultQueueCpiBind
import Percolator.Verify.TypedShareLedgerVaultDeposit
import LeanSVM.Verify.Hygiene

/-!
Universal `AuthenticCpi` bridge (`authentic_cpi_of_wire`) lifting any staged `CpiInvokeSpec`
+ `SignedCpiCallSpec` over an `OriginalSlotLayout` directly through `authenticCpi_sysInvoke_collateral`
in BOTH `.direct` and `.committed` writeback modes.
-/

namespace Percolator.Verify.TypedVaultQueueCpiTransfer

open LeanSVM LeanSVM.Verify LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.Core Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerVaultOps Percolator.Verify.TypedAuthenticCorePoolCpi
open Percolator.Verify.TypedVaultQueueCpiSys Percolator.Verify.TypedVaultQueueCpiBind

private theorem expectedCpiInfos_bind {ι : Type} [DecidableEq ι] {L : OriginalSlotLayout ι}
    {s : SvmState} {p : Ptr} {views : List AccountView}
    (lengths : ∀ i, (s.readU64 (L.lamportsPtr i + 8)).toNat = L.origLen i)
    (room : p.toNat + 56 * views.length ≤ STACK_MEM_HI.toNat)
    (slots : ∀ a ∈ views, ∃ i, a = L.slotPtr i) :
    ∀ info ∈ expectedCpiInfosList s p views, ∃ i, L.Binds info i ∧ info.dataLen.toNat = L.origLen i := by
  induction views generalizing p with
  | nil => simp [expectedCpiInfosList]
  | cons a rest ih =>
    intro info member
    have limit : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    simp only [List.length_cons, Nat.mul_succ] at room
    rcases List.mem_cons.mp member with head | tail
    · subst info
      obtain ⟨i, rfl⟩ := slots a List.mem_cons_self
      refine ⟨i, ⟨rfl, rfl, rfl, rfl, ?_⟩, ?_⟩
      · change (p + 16).toNat + 8 ≤ STACK_MEM_HI.toNat
        rw [u64_add_toNat_noWrap (by change p.toNat + 16 < 2 ^ 64
                                     omega)]
        change p.toNat + 16 + 8 ≤ STACK_MEM_HI.toNat
        omega
      · simpa only [expectedCpiInfo, OriginalSlotLayout.lamportsPtr, u64_add_assoc,
          show ABI.accLamportsOffset + 8 = ABI.accDataLenOffset from rfl] using lengths i
    · have addr : (p + 56).toNat = p.toNat + 56 := u64_add_ofNat_toNat_noWrap (k := 56) (by omega)
      exact ih (by omega) (fun b hb => slots b (List.mem_cons_of_mem a hb)) info tail

private theorem expectedCpiInfos_mem_dataPtr {s : SvmState} {p : Ptr} {views : List AccountView}
    {info : CpiAccountInfo} (h : info ∈ expectedCpiInfosList s p views) :
    ∃ v ∈ views, info.dataPtr = v.dataPtr := by
  induction views generalizing p with
  | nil => simp [expectedCpiInfosList] at h
  | cons a rest ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · exact ⟨a, List.mem_cons_self, rfl⟩
    · obtain ⟨v, hv, he⟩ := ih ht
      exact ⟨v, List.mem_cons_of_mem a hv, he⟩

private theorem layout_dataPtr_inj {ι : Type} [DecidableEq ι] {L : OriginalSlotLayout ι} {i j : ι}
    (h : L.dataPtr i = L.dataPtr j) : i = j := by
  by_cases hEq : i = j
  · exact hEq
  · have hd := L.disjoint i j hEq
    have h1 := L.dataPtr_toNat i
    have h2 := L.dataPtr_toNat j
    have hEqN := congrArg UInt64.toNat h
    have hFi := L.fits i
    omega

private theorem expectedCpiInfos_inj_of_nodup {ι : Type} [DecidableEq ι] {L : OriginalSlotLayout ι}
    {s : SvmState} {p : Ptr} {views : List AccountView} (hNd : views.Nodup)
    (slots : ∀ a ∈ views, ∃ i, a = L.slotPtr i) :
    ∀ a ∈ expectedCpiInfosList s p views, ∀ b ∈ expectedCpiInfosList s p views,
      ∀ i, L.Binds a i → L.Binds b i → a = b := by
  induction views generalizing p with
  | nil => simp [expectedCpiInfosList]
  | cons v rest ih =>
    intro a ha b hb i hba hbb
    rw [List.nodup_cons] at hNd
    have hVNot : ∀ x ∈ expectedCpiInfosList s (p + 56) rest, x.dataPtr ≠ v.dataPtr := by
      intro x hx he
      obtain ⟨w, hw, hwEq⟩ := expectedCpiInfos_mem_dataPtr hx
      obtain ⟨iv, hiv⟩ := slots v List.mem_cons_self
      obtain ⟨iw, hiw⟩ := slots w (List.mem_cons_of_mem v hw)
      have hDpEq : L.dataPtr iw = L.dataPtr iv := by
        change AccountView.dataPtr (L.slotPtr iw) = AccountView.dataPtr (L.slotPtr iv)
        rw [← hiw, ← hiv]
        exact hwEq.symm.trans he
      have hSame : iw = iv := layout_dataPtr_inj hDpEq
      rw [hSame, ← hiv] at hiw
      exact hNd.1 (hiw ▸ hw)
    rcases List.mem_cons.mp ha with rfl | hat
    · rcases List.mem_cons.mp hb with rfl | hbt
      · rfl
      · exact False.elim (hVNot b hbt (hbb.2.2.2.1.trans hba.2.2.2.1.symm))
    · rcases List.mem_cons.mp hb with rfl | hbt
      · exact False.elim (hVNot a hat (hba.2.2.2.1.trans hbb.2.2.2.1.symm))
      · exact ih hNd.2 (fun w hw => slots w (List.mem_cons_of_mem v hw)) a hat b hbt i hba hbb

private theorem slot_above_agree {ι : Type} {L : OriginalSlotLayout ι} {s u : SvmState}
    (hSp : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAb : ∀ p, s.stackSp.toNat ≤ p.toNat → u.mem p = s.mem p) (i : ι) :
    ∀ x : Ptr, (L.slotPtr i).toNat ≤ x.toNat → u.mem x = s.mem x := fun x hx =>
  hAb x (Nat.le_trans hSp (Nat.le_trans (L.above i) hx))

/-- Universal `AuthenticCpi` postcondition from any staged `CpiInvokeSpec` + `SignedCpiCallSpec`
over an `OriginalSlotLayout` (works in BOTH `.direct` and `.committed` modes). -/
theorem authentic_cpi_of_wire {ι : Type} [DecidableEq ι] {L : OriginalSlotLayout ι}
    {percProgId : Pubkey} {s u t : SvmState} {call : CpiCallArgs} {perc : AccountView}
    {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    {isWithdraw : Bool} {amt : UInt64} {iPfl : ι}
    (hAuth : s.cpiHandler = calleeLinkedProgramCpiHandler percProgId Core.dispatch defaultCpiHandler)
    (wire : CpiInvokeSpec s u call perc ix entries views)
    (ok : SignedCpiCallSpec call u t)
    (hSp : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hPercAb : STACK_MEM_HI.toNat ≤ perc.toNat ∧ perc.toNat + 88 < 2 ^ 64)
    (hProg : readPubkey s (AccountView.keyPtr perc) = percProgId)
    (hIxLen : ix.len = 9) (hDataNW : ix.ptr.toNat + 9 ≤ 2 ^ 64)
    (hOp : u.mem (call.inv u).dataPtr =
      if isWithdraw then IxOp.withdrawCollateral else IxOp.depositCollateral)
    (hAmt : u.readU64 ((call.inv u).dataPtr + 1) = amt)
    (hE : ∃ v0 w0 s0 w1 s1 restE restV,
      entries = (v0, w0, s0) :: (L.slotPtr iPfl, w1, s1) :: restE ∧
      views = v0 :: L.slotPtr iPfl :: restV ∧
      readPubkey s (AccountView.keyPtr v0) ≠ readPubkey s (AccountView.keyPtr (L.slotPtr iPfl)))
    (hMap : ∀ v ∈ views, ∃ i, v = L.slotPtr i) (hNd : views.Nodup)
    (hLens : ∀ i, (s.readU64 (L.lamportsPtr i + 8)).toNat = L.origLen i) :
    cpiPrivilegesValid u.mem (call.inv u) = true ∧
    cpiMetaAllowsWrite u.mem (call.inv u) (expectedCpiInfo s (call.infosPtr + 56) (L.slotPtr iPfl)) = true ∧
    (let cap := s.readU64 (L.dataPtr iPfl + PflOff.capital)
     if isWithdraw then amt.toNat ≤ cap.toNat ∧ t.readU64 (L.dataPtr iPfl + PflOff.capital) = cap - amt
     else cap.toNat + amt.toNat < 2 ^ 64 ∧ t.readU64 (L.dataPtr iPfl + PflOff.capital) = cap + amt) ∧
    (∀ off : Nat, off < PflOff.size.toNat → (off < PflOff.capital.toNat ∨ PflOff.capital.toNat + 8 ≤ off) →
      t.mem (L.dataPtr iPfl + UInt64.ofNat off) = s.mem (L.dataPtr iPfl + UInt64.ofNat off)) ∧
    readPubkey t (L.ownerPtr iPfl) = percProgId ∧
    t.readU64 (L.lamportsPtr iPfl + 8) = PflOff.size ∧
    (∀ k : ι, L.slotPtr k ∉ views → ∀ x : Ptr, (L.slotPtr k).toNat ≤ x.toNat →
      x.toNat < (L.slotPtr k).toNat + 88 + L.origLen k + 10240 → t.mem x = s.mem x) := by
  have hBindAll : ∀ info ∈ (call.inv u).infos, ∃ i, L.Binds info i ∧ info.dataLen.toNat ≤ L.origLen i := by
    rw [wire.infos]
    intro info hIn
    obtain ⟨i, hb, he⟩ := expectedCpiInfos_bind hLens wire.infosEnd hMap info hIn
    exact ⟨i, hb, Nat.le_of_eq he⟩
  have hInj : ∀ a ∈ (call.inv u).infos, ∀ b ∈ (call.inv u).infos, ∀ i,
      L.Binds a i → L.Binds b i → a = b := by
    rw [wire.infos]
    exact expectedCpiInfos_inj_of_nodup hNd hMap
  have hWfB := wellFormed_of_slot_binding (L := L) (mem := u.mem) (inv := call.inv u)
    (wire.dataPtr ▸ hDataNW) hBindAll hInj
  have hPercKP : (AccountView.keyPtr perc).toNat = perc.toNat + 8 :=
    u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  have hProgU : isProgInv percProgId u.mem (call.inv u) := by
    unfold isProgInv
    rw [wire.programPtr]
    have hEq : readPubkey u (AccountView.keyPtr perc) = percProgId :=
      (readPubkey_eq_of_memEqRange (by omega) (fun x hx => by
        unfold inSpan at hx
        exact wire.above x (by omega))).trans hProg
    simp only [memReadU64_eq_readU64]
    exact ⟨congrArg Pubkey.w0 hEq, congrArg Pubkey.w1 hEq,
      congrArg Pubkey.w2 hEq, congrArg Pubkey.w3 hEq⟩
  obtain ⟨v0, w0, s0, w1, s1, restE, restV, hEnt, hVw, hNe01⟩ := hE
  obtain ⟨i0, hi0⟩ := hMap v0 (hVw ▸ List.mem_cons_self)
  have hKeyEq (i : ι) :
      readPubkey u (AccountView.keyPtr (L.slotPtr i)) =
        readPubkey s (AccountView.keyPtr (L.slotPtr i)) := by
    have hF := L.fits i
    have hKP : (AccountView.keyPtr (L.slotPtr i)).toNat = (L.slotPtr i).toNat + 8 :=
      u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    exact readPubkey_eq_of_memEqRange (by omega) (fun x hx => by
      unfold inSpan at hx
      exact slot_above_agree (L := L) hSp wire.above i x (by omega))
  have hMi1 : TypedInsuranceSpecs.cpiMetaInfo u.mem (call.inv u) 1 =
      some (expectedCpiInfo s (call.infosPtr + 56) (L.slotPtr iPfl)) := by
    unfold TypedInsuranceSpecs.cpiMetaInfo
    rw [wire.metas, hEnt]
    simp only [expectedCpiMetasList, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some]
    unfold resolveCpiInfo
    rw [wire.infos, hVw]
    simp only [expectedCpiInfosList, expectedCpiInfo, expectedCpiMeta, resolveKey, cpiInfoKey,
      List.find?, memReadPubkey_eq_readPubkey, beq_self_eq_true]
    split
    · rename_i hT
      have hEq : readPubkey u (AccountView.keyPtr v0) =
          readPubkey u (AccountView.keyPtr (L.slotPtr iPfl)) := of_decide_eq_true hT
      rw [hi0, hKeyEq i0, hKeyEq iPfl, ← hi0] at hEq
      exact False.elim (hNe01 hEq)
    · rfl
  have hSys := authenticCpi_sysInvoke_collateral (wire.handler.trans hAuth) ok.run isWithdraw
    hWfB.1 hProgU (wire.dataLen.trans hIxLen) hOp hMi1 hWfB.2
  have hPflF := L.fits iPfl
  have hPflDP := L.dataPtr_toNat iPfl
  have hCapU : u.readU64 (L.dataPtr iPfl + PflOff.capital) = s.readU64 (L.dataPtr iPfl + PflOff.capital) := by
    have hAdd : (L.dataPtr iPfl + PflOff.capital).toNat = (L.slotPtr iPfl).toNat + 88 + 88 := by
      rw [u64_add_toNat_noWrap (by rw [hPflDP]
                                   change _ + 88 + 88 < 2 ^ 64
                                   omega), hPflDP]
      rfl
    exact readU64_eq_of_memEqRange (by omega) (fun x hx => by
      unfold inSpan at hx
      exact slot_above_agree (L := L) hSp wire.above iPfl x (by omega))
  refine ⟨hSys.1, hSys.2.2.1, ?_, ?_, hSys.2.2.2.2.2.1, hSys.2.2.2.2.2.2.1, ?_⟩
  · have hCapOp := hSys.2.2.2.1
    dsimp only [expectedCpiInfo] at hCapOp ⊢
    change (if isWithdraw = true then
        (u.readU64 ((call.inv u).dataPtr + 1)).toNat ≤ (u.readU64 (L.dataPtr iPfl + PflOff.capital)).toNat ∧
        t.readU64 (L.dataPtr iPfl + PflOff.capital) =
          u.readU64 (L.dataPtr iPfl + PflOff.capital) - u.readU64 ((call.inv u).dataPtr + 1)
      else (u.readU64 (L.dataPtr iPfl + PflOff.capital)).toNat +
          (u.readU64 ((call.inv u).dataPtr + 1)).toNat < 2 ^ 64 ∧
        t.readU64 (L.dataPtr iPfl + PflOff.capital) =
          u.readU64 (L.dataPtr iPfl + PflOff.capital) + u.readU64 ((call.inv u).dataPtr + 1)) at hCapOp
    rw [hAmt, hCapU] at hCapOp
    exact hCapOp
  · intro off hOff hOut
    have hKeep := hSys.2.2.2.2.1 off hOff hOut
    have hU : u.mem (L.dataPtr iPfl + UInt64.ofNat off) = s.mem (L.dataPtr iPfl + UInt64.ofNat off) := by
      have hAdd : (L.dataPtr iPfl + UInt64.ofNat off).toNat = (L.slotPtr iPfl).toNat + 88 + off := by
        rw [u64_add_ofNat_toNat_noWrap (by rw [hPflDP]
                                           have : PflOff.size.toNat = 976 := rfl
                                           omega), hPflDP]
      exact slot_above_agree (L := L) hSp wire.above iPfl _ (by omega)
    exact hKeep.trans hU
  · intro k hk x hxLo hxHi
    have hBindNe : ∀ info ∈ (call.inv u).infos,
        ∃ i, i ≠ k ∧ L.Binds info i ∧ info.dataLen.toNat ≤ L.origLen i := by
      rw [wire.infos]
      intro info hIn
      obtain ⟨i, hb, hdl⟩ := expectedCpiInfos_bind hLens wire.infosEnd hMap info hIn
      obtain ⟨v, hv, hvEq⟩ := expectedCpiInfos_mem_dataPtr hIn
      obtain ⟨iv, hiv⟩ := hMap v hv
      have hSame : i = iv := layout_dataPtr_inj (by
        have h1 : L.dataPtr i = v.dataPtr := hb.2.2.2.1.symm.trans hvEq
        rw [hiv] at h1
        exact h1)
      subst hSame
      refine ⟨i, fun he => hk (he ▸ (hiv ▸ hv)), hb, Nat.le_of_eq hdl⟩
    have hT := hSys.2.2.2.2.2.2.2 x (slot_outside_cpi_infos hBindNe hxLo hxHi)
    exact hT.trans (slot_above_agree hSp wire.above k x hxLo)

#print axioms authentic_cpi_of_wire

end Percolator.Verify.TypedVaultQueueCpiTransfer

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueCpiTransfer."
