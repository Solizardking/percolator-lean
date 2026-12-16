import Percolator.Verify.TypedGovDispatchStep

/-!
# Governance Safety Definitions, `Pubkey` Ledger Injection, and `SlotBody` Helpers

Provides:
1. Canonical total injection `pubkeyToNat` / `natToPubkey` mapping every `Pubkey` into `0 .. 2^256 - 1`.
2. `liveEscrowAmt` and `pubkeyLedger` extracting a realm's live escrow ledger directly from `Chain`.
3. `escrowTrace_add_donation` and `escrowTrace_list_sum_le` lifting `AbstractGovernanceSpecs.EscrowTrace`
   to mid-trace donations and arbitrary finite `Nodup` sets of voter escrow keys.
4. General `SlotBody` preservation helpers proving `(isSome, owner, data)` invariance across `commitTx`.
-/

namespace Percolator.Verify.TypedGovSafetyDefs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.GovernanceModule
open Percolator.Verify.AbstractGovernanceSpecs
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.AbstractGovOpTailA Percolator.Verify.TypedGovSplTailHelpers

def pubkeyToNat (k : Pubkey) : Nat :=
  k.w0.toNat + 2 ^ 64 * (k.w1.toNat + 2 ^ 64 * (k.w2.toNat + 2 ^ 64 * k.w3.toNat))

def natToPubkey (n : Nat) : Pubkey :=
  ⟨UInt64.ofNat (n % 2 ^ 64), UInt64.ofNat ((n / 2 ^ 64) % 2 ^ 64),
   UInt64.ofNat ((n / 2 ^ 128) % 2 ^ 64), UInt64.ofNat ((n / 2 ^ 192) % 2 ^ 64)⟩

private theorem pack_mod_div {a b : Nat} (ha : a < 2 ^ 64) :
    (a + 2 ^ 64 * b) % 2 ^ 64 = a ∧ (a + 2 ^ 64 * b) / 2 ^ 64 = b := by
  have hpos : 0 < 2 ^ 64 := by decide
  refine ⟨?_, ?_⟩
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  · rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt ha, Nat.zero_add]

theorem pubkeyToNat_lt (k : Pubkey) : pubkeyToNat k < 2 ^ 256 := by
  have h0 := k.w0.toNat_lt
  have h1 := k.w1.toNat_lt
  have h2 := k.w2.toNat_lt
  have h3 := k.w3.toNat_lt
  unfold pubkeyToNat
  omega

theorem natToPubkey_pubkeyToNat (k : Pubkey) : natToPubkey (pubkeyToNat k) = k := by
  cases k with
  | mk w0 w1 w2 w3 =>
    unfold natToPubkey pubkeyToNat
    have p0 := pack_mod_div (b := w1.toNat + 2 ^ 64 * (w2.toNat + 2 ^ 64 * w3.toNat)) w0.toNat_lt
    have p1 := pack_mod_div (b := w2.toNat + 2 ^ 64 * w3.toNat) w1.toNat_lt
    have p2 := pack_mod_div (b := w3.toNat) w2.toNat_lt
    have h128 : ∀ x : Nat, x / 2 ^ 128 = (x / 2 ^ 64) / 2 ^ 64 := fun x => by
      rw [Nat.div_div_eq_div_mul]
    have h192 : ∀ x : Nat, x / 2 ^ 192 = ((x / 2 ^ 64) / 2 ^ 64) / 2 ^ 64 := fun x => by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
    rw [p0.1, h128, h192, p0.2, p1.1, p1.2, p2.1, p2.2, Nat.mod_eq_of_lt w3.toNat_lt]
    simp only [UInt64.ofNat_toNat]

theorem pubkeyToNat_injective : Function.Injective pubkeyToNat := by
  intro a b h
  have := congrArg natToPubkey h
  rwa [natToPubkey_pubkeyToNat, natToPubkey_pubkeyToNat] at this

private theorem pubkeyToNat_natToPubkey {x : Nat} (hlt : x < 2 ^ 256) :
    pubkeyToNat (natToPubkey x) = x := by
  unfold pubkeyToNat natToPubkey
  have hMod : ∀ y : Nat, (UInt64.ofNat (y % 2 ^ 64)).toNat = y % 2 ^ 64 := fun y => by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  rw [hMod, hMod, hMod, hMod, Nat.mod_eq_of_lt (show x / 2 ^ 192 < 2 ^ 64 by omega)]
  have d3 : x / 2 ^ 128 = x / 2 ^ 128 % 2 ^ 64 + 2 ^ 64 * (x / 2 ^ 192) := by
    have hq : (x / 2 ^ 128) / 2 ^ 64 = x / 2 ^ 192 := by rw [Nat.div_div_eq_div_mul]
    have hdm := Nat.mod_add_div (x / 2 ^ 128) (2 ^ 64)
    rw [hq] at hdm
    omega
  have d2 : x / 2 ^ 64 = x / 2 ^ 64 % 2 ^ 64 + 2 ^ 64 * (x / 2 ^ 128) := by
    have hq : (x / 2 ^ 64) / 2 ^ 64 = x / 2 ^ 128 := by rw [Nat.div_div_eq_div_mul]
    have hdm := Nat.mod_add_div (x / 2 ^ 64) (2 ^ 64)
    rw [hq] at hdm
    omega
  have d1 : x = x % 2 ^ 64 + 2 ^ 64 * (x / 2 ^ 64) := by
    have hdm := Nat.mod_add_div x (2 ^ 64)
    omega
  rw [← d3, ← d2, ← d1]

/-- Live escrowed balance of key `k` in realm `cfg` (`0` if `k` is not a live `VoteEscrow` of `cfg`). -/
def liveEscrowAmt (cfg : GovRealmCfg) (c : Chain) (k : Pubkey) : Nat :=
  let a := c.acctOrEmpty k
  let e := VoteEscrow.readBytes a.data
  if a.owner = cfg.govProg ∧ a.data.size = VoteEscrow.size.toNat ∧
      e.magic = GOV_ESCROW_MAGIC ∧ e.realm = cfg.realmKey then
    e.amount.toNat
  else 0

theorem liveEscrowAmt_of_live {cfg : GovRealmCfg} {escrowKey ownerKey : Pubkey} {c : Chain}
    (hE : GovEscrowLive cfg escrowKey ownerKey c) :
    liveEscrowAmt cfg c escrowKey = (escrowAmount c escrowKey).toNat := by
  unfold liveEscrowAmt escrowAmount escrowRecord
  exact ite_eq_left ⟨hE.ownerProg, hE.size, hE.magic, hE.realm⟩

/-- Total `Nat → Nat` escrow ledger indexed by `pubkeyToNat`. -/
def pubkeyLedger (cfg : GovRealmCfg) (c : Chain) (i : Nat) : Nat :=
  if i < 2 ^ 256 then liveEscrowAmt cfg c (natToPubkey i) else 0

theorem pubkeyLedger_at (cfg : GovRealmCfg) (c : Chain) (k : Pubkey) :
    pubkeyLedger cfg c (pubkeyToNat k) = liveEscrowAmt cfg c k := by
  unfold pubkeyLedger
  rw [ite_eq_left (pubkeyToNat_lt k), natToPubkey_pubkeyToNat]

theorem pubkeyLedger_eq_update {cfg : GovRealmCfg} {c c' : Chain} {eKey : Pubkey} {v : Nat}
    (hAt : liveEscrowAmt cfg c' eKey = v)
    (hOther : ∀ k, k ≠ eKey → liveEscrowAmt cfg c' k = liveEscrowAmt cfg c k) :
    pubkeyLedger cfg c' = fun x => if x = pubkeyToNat eKey then v else pubkeyLedger cfg c x := by
  funext x
  by_cases hx : x = pubkeyToNat eKey
  · subst hx
    rw [ite_eq_left rfl, pubkeyLedger_at, hAt]
  · rw [ite_eq_right hx]
    unfold pubkeyLedger
    split
    · rename_i hlt
      exact hOther (natToPubkey x) fun hEq => hx (by rw [← pubkeyToNat_natToPubkey hlt, hEq])
    · rfl

/-- Any mid-trace donation `+d` into the vault preserves `AbstractGovernanceSpecs.EscrowTrace`. -/
theorem escrowTrace_add_donation {v d : Nat} {ledger : Nat → Nat}
    (tr : EscrowTrace v ledger) : EscrowTrace (v + d) ledger := by
  induction tr with
  | genesis donated => exact EscrowTrace.genesis (donated + d)
  | @lock vault l i amt _ ih =>
    have hEq : vault + amt + d = vault + d + amt := by omega
    rw [hEq]
    exact EscrowTrace.lock i amt ih
  | @unlock vault l i amt htr hle ih =>
    have hcov := (gov_escrow_solvency_trace htr).2 i
    have hEq : vault - amt + d = vault + d - amt := by omega
    rw [hEq]
    exact EscrowTrace.unlock i amt ih hle

private theorem list_sum_le_sumTo {f : Nat → Nat} :
    ∀ (ks : List Nat) (N : Nat), ks.Nodup → (∀ i ∈ ks, i < N) → (ks.map f).sum ≤ sumTo f N := by
  intro ks N hNd hLt
  induction ks generalizing f with
  | nil => exact Nat.zero_le _
  | cons a tl ih =>
    obtain ⟨hNotIn, hNdTl⟩ := List.nodup_cons.mp hNd
    have hAlt : a < N := hLt a List.mem_cons_self
    let f' : Nat → Nat := fun x => if x = a then 0 else f x
    have hTlEq : tl.map f = tl.map f' := by
      refine List.map_congr_left fun y hy => ?_
      have hNe : y ≠ a := fun hEq => hNotIn (hEq ▸ hy)
      simp [f', hNe]
    have hUpd : sumTo f' N + f a = sumTo f N := by
      have h := sumTo_update f a 0 N
      simp only [hAlt, ↓reduceIte, Nat.add_zero] at h
      exact h
    have hTlLe : (tl.map f').sum ≤ sumTo f' N :=
      ih hNdTl (fun i hi => hLt i (List.mem_cons_of_mem a hi))
    simp only [List.map_cons, List.sum_cons, hTlEq]
    omega

theorem nodup_map_of_inj {α β : Type} {f : α → β} (hinj : Function.Injective f) :
    ∀ {xs : List α}, xs.Nodup → (xs.map f).Nodup := by
  intro xs hNd
  induction xs with
  | nil => exact List.nodup_nil
  | cons a tl ih =>
    obtain ⟨hNot, hTl⟩ := List.nodup_cons.mp hNd
    refine List.nodup_cons.mpr ⟨fun hMem => ?_, ih hTl⟩
    obtain ⟨b, hb, hEq⟩ := List.mem_map.mp hMem
    exact hNot (hinj hEq ▸ hb)

/-- From `EscrowTrace v (pubkeyLedger cfg c)`, the sum of ANY finite `Nodup` list of escrow keys
    is backed by `v`. -/
theorem escrowTrace_list_sum_le {cfg : GovRealmCfg} {c : Chain} {v : Nat}
    (tr : EscrowTrace v (pubkeyLedger cfg c)) (ks : List Pubkey) (hNd : ks.Nodup) :
    (ks.map (liveEscrowAmt cfg c)).sum ≤ v := by
  have hMap : ks.map (liveEscrowAmt cfg c) = (ks.map pubkeyToNat).map (pubkeyLedger cfg c) := by
    rw [List.map_map]
    refine List.map_congr_left fun k _ => (pubkeyLedger_at cfg c k).symm
  have hNdNat : (ks.map pubkeyToNat).Nodup := nodup_map_of_inj pubkeyToNat_injective hNd
  have hBound : ∀ i ∈ ks.map pubkeyToNat, i < 2 ^ 256 := fun i hi => by
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hi
    exact pubkeyToNat_lt k
  rw [hMap]
  exact Nat.le_trans (list_sum_le_sumTo _ (2 ^ 256) hNdNat hBound)
    ((gov_escrow_solvency_trace tr).1 (2 ^ 256))

/-- Owner (`+40..72`), `dataLen` (`+80..88`), and `sz`-byte data (`+88..88+sz`) of a slot,
    excluding lamports (`+72..80`). -/
def SlotBody (slot : Ptr) (sz : Nat) (x : Ptr) : Prop :=
  slot.toNat + 40 ≤ x.toNat ∧ x.toNat < slot.toNat + 88 + sz ∧
  ¬ inSpan (slot + ABI.accLamportsOffset) 8 x

theorem slotBody_ge_stackHi {slot x : Ptr} {sz : Nat} (hLo : ACC_MEM_LO.toNat ≤ slot.toNat)
    (hx : SlotBody slot sz x) : STACK_MEM_HI.toNat ≤ x.toNat := by
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have := hx.1
  omega

theorem slotBody_sub_inSlotFull {slot x : Ptr} {sz : Nat} (hx : SlotBody slot sz x) :
    inSlotFull slot sz x := ⟨Nat.le_trans (Nat.le_add_right _ 40) hx.1, by
      have := hx.2.1
      omega⟩

theorem commitTx_isSome_of_isSome (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey)
    (sPost : SvmState) (k : Pubkey) (h : (c.accts k).isSome = true) :
    ((commitTx c metas sg sPost).accts k).isSome = true := by
  rcases commitTx_accts_cases c metas sg sPost k with hEq | ⟨j, _, _, _, _, hSlot⟩
  · rw [hEq]
    exact h
  · rw [hSlot]
    rfl

theorem slotBody_preserves_owner_and_data {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {j : Nat} (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    {k : Pubkey} (hkj : (metas[j]'hj).key = k) {sPost : SvmState} (exec : Bool)
    (hBody : ∀ x, SlotBody (slotOf c metas sg j) (c.acctOrEmpty k).data.size x →
      sPost.mem x = (serializeTx c metas sg ix pid).mem x) :
    (readChainAcctFromSlot sPost k (slotOf c metas sg j) exec).owner = (c.acctOrEmpty k).owner ∧
    (readChainAcctFromSlot sPost k (slotOf c metas sg j) exec).data = (c.acctOrEmpty k).data := by
  have hInfo := serializeTx_slot_info c metas sg ix pid hB hj hndj
  let sz := (c.acctOrEmpty k).data.size
  have hSz' : (c.acctOrEmpty (metas[j]'hj).key).data.size = sz := by rw [hkj]
  have hHi : (slotOf c metas sg j).toNat + 88 + sz + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
    hSz' ▸ hInfo.2.1
  have hLamNW : (slotOf c metas sg j + ABI.accLamportsOffset).toNat = (slotOf c metas sg j).toNat + 72 := by
    have : ABI.accLamportsOffset.toNat = 72 := rfl
    rw [u64_add_toNat_noWrap (by omega), this]
  have hOwnNW : (AccountView.ownerPtr (slotOf c metas sg j)).toNat = (slotOf c metas sg j).toNat + 40 := by
    have : ABI.accOwnerOffset.toNat = 40 := rfl
    rw [AccountView.ownerPtr, u64_add_toNat_noWrap (by omega), this]
  have hLenNW : (slotOf c metas sg j + ABI.accDataLenOffset).toNat = (slotOf c metas sg j).toNat + 80 := by
    have : ABI.accDataLenOffset.toNat = 80 := rfl
    rw [u64_add_toNat_noWrap (by omega), this]
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hOwn : readPubkey sPost (AccountView.ownerPtr (slotOf c metas sg j)) = (c.acctOrEmpty k).owner := by
    refine (slot_pubkey_eq_of_mem_agree (by omega) fun x hx1 hx2 => hBody x ⟨by omega, by omega, fun hL => ?_⟩).trans ?_
    · unfold inSpan at hL
      omega
    · simpa [hkj] using hInfo.2.2.2.2.1
  have hLenEq : sPost.readU64 (slotOf c metas sg j + ABI.accDataLenOffset) = UInt64.ofNat sz := by
    refine (slot_u64_eq_of_mem_agree (by omega) fun x hx1 hx2 => hBody x ⟨by omega, by omega, fun hL => ?_⟩).trans ?_
    · unfold inSpan at hL
      omega
    · exact hSz' ▸ hInfo.2.2.2.2.2.2.1
  have hSzLt : sz < 2 ^ 64 := by
    have := hB.2.1 (metas[j]'hj) (List.getElem_mem hj)
    have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
    omega
  have hLenNat : (sPost.readU64 (slotOf c metas sg j + ABI.accDataLenOffset)).toNat = sz := by
    rw [hLenEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSzLt]
  have hNewSz : (readChainAcctFromSlot sPost k (slotOf c metas sg j) exec).data.size = sz :=
    (readChainAcctFromSlot_size ..).trans hLenNat
  refine ⟨hOwn, ?_⟩
  apply ByteArray.ext
  apply Array.ext
  · exact hNewSz
  · intro idx h1 h2
    have hIdx : idx < sz := h2
    have hB1 := readChainAcctFromSlot_byte sPost k (slotOf c metas sg j) exec idx (hLenNat.symm ▸ hIdx)
    have hPD := dataPtr_toNat_of_lt (a := slotOf c metas sg j) (by omega)
    have hAdd : (AccountView.dataPtr (slotOf c metas sg j) + UInt64.ofNat idx).toNat =
        (slotOf c metas sg j).toNat + 88 + idx := by
      rw [u64_add_ofNat_toNat_noWrap (by omega), hPD]
    have hMemEq := hBody (AccountView.dataPtr (slotOf c metas sg j) + UInt64.ofNat idx)
      ⟨by omega, by omega, fun hL => by
        unfold inSpan at hL
        omega⟩
    have hB2 : byteArrayRead (c.acctOrEmpty k).data idx =
        (serializeTx c metas sg ix pid).mem (AccountView.dataPtr (slotOf c metas sg j) + UInt64.ofNat idx) := by
      simpa [hkj] using (hInfo.2.2.2.2.2.2.2.2.2 idx (by omega)).symm
    have hEq := hB1.trans (hMemEq.trans hB2.symm)
    unfold byteArrayRead at hEq
    simp only [show idx < (readChainAcctFromSlot sPost k (slotOf c metas sg j) exec).data.size from h1,
      show idx < (c.acctOrEmpty k).data.size from h2, ↓reduceDIte] at hEq
    exact hEq

theorem commitTx_owner_data_of_slotBody {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost : SvmState} {k : Pubkey}
    (hB : AgaveTxBounds c metas sg ix)
    (hStep : ∀ j (hj : j < metas.length), (metas[j]'hj).key = k →
      ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false →
      ∀ x, SlotBody (slotOf c metas sg j) (c.acctOrEmpty k).data.size x →
        sPost.mem x = (serializeTx c metas sg ix pid).mem x) :
    ((commitTx c metas sg sPost).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
    ((commitTx c metas sg sPost).acctOrEmpty k).data = (c.acctOrEmpty k).data := by
  rcases commitTx_accts_cases c metas sg sPost k with hEq | ⟨j, hj, hkj, -, hndj, hSlot⟩
  · simp only [Chain.acctOrEmpty, hEq, and_self]
  · unfold Chain.acctOrEmpty
    rw [hSlot]
    exact slotBody_preserves_owner_and_data (pid := pid) hB hj hndj hkj _ (hStep j hj hkj hndj)

end Percolator.Verify.TypedGovSafetyDefs

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovSafetyDefs."
