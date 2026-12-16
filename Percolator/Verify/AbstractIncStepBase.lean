import Percolator.Verify.TypedIncDrainFrame

/-! # Shared Frame, Byte-Readback & Safety Helpers for Incentives Dispatch Steps -/

namespace Percolator.Verify.AbstractIncStepBase

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule Percolator.GovernanceModule
open Percolator.Verify.AbstractIncentivesSpecs Percolator.Verify.AbstractGovernanceSpecs
open Percolator.Verify.TypedGovSafetyDefs Percolator.Verify.AbstractGovOpTailA
open Percolator.Verify.TypedGovEscrowCpiFrame Percolator.Verify.TypedGovSlotFrame
open Percolator.Verify.TypedIncSafetyDefs Percolator.Verify.TypedIncDrainFrame

theorem parseIxOnly_n_a0 {input : Ptr} {s s' : SvmState} {n : UInt64}
    {a0 : AccountView} {ix' : LeanSVM.ByteSlice} {pid' : Ptr}
    (h : parseIxOnly input s = .ok (n, a0, ix', pid') s') :
    n = s.readU64 input ∧ a0 = input + 8 ∧ s' = s := by
  unfold parseIxOnly numAccounts firstAccount rawLoadU64 at h
  obtain ⟨_, _, hN, h1⟩ := (bind_ok_iff ..).mp h
  cases hN
  obtain ⟨aft, s2, hSk, h2⟩ := (bind_ok_iff ..).mp h1
  have hSq := PureM.skipAccounts _ _ s aft s2 hSk
  subst hSq
  obtain ⟨_, _, hL, h3⟩ := (bind_ok_iff ..).mp h2
  cases hL
  cases h3
  exact ⟨rfl, rfl, rfl⟩

theorem wspan_to_inSpan {a x : Ptr} {w : Nat} (hNW : a.toNat + w < 2 ^ 64)
    (hW : SymExec.WSpan a w x) : inSpan a (UInt64.ofNat w) x := by
  have hwN : (UInt64.ofNat w).toNat = w := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hXlt := x.toNat_lt
  unfold SymExec.WSpan at hW
  have hSub := UInt64.toNat_sub x a
  unfold inSpan
  omega

theorem out_u64 {s : SvmState} {p x : Ptr} {v : UInt64}
    (hp : p.toNat + 8 ≤ 2 ^ 64) (hOut : x.toNat < p.toNat ∨ p.toNat + 8 ≤ x.toNat) :
    (s.writeU64 p v).mem x = s.mem x :=
  mem_writeU64_outside_span s p x v hp fun hIn => by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    unfold inSpan at hIn
    omega

theorem out_u32 {s : SvmState} {p x : Ptr} {v : UInt32}
    (hp : p.toNat + 4 ≤ 2 ^ 64) (hOut : x.toNat < p.toNat ∨ p.toNat + 4 ≤ x.toNat) :
    (s.writeU32 p v).mem x = s.mem x := by
  have h2 : (2 : UInt64).toNat = 2 := rfl
  have hne : ∀ k : UInt64, k.toNat < 4 → x ≠ p + k := fun k hk e => by
    have := congrArg UInt64.toNat e
    rw [u64_add_toNat_noWrap (by omega)] at this
    omega
  have h0 : x ≠ p := by simpa only [UInt64.add_zero] using hne 0 (by decide)
  have hp2 : (p + 2).toNat + 1 < 2 ^ 64 := by
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  unfold SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  rw [UInt64.add_assoc p 2 1]
  simp [h0, hne 1 (by decide), hne 2 (by decide), hne 3 (by decide)]

theorem off_toNat {p off : Ptr} {sz : Nat}
    (hHi : p.toNat + 88 + sz + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64)
    (hOff : off.toNat ≤ sz) :
    (AccountView.dataPtr p + off).toNat = p.toNat + 88 + off.toNat := by
  simp only [AccountView.dataPtr]
  have h1 : (p + 88).toNat = p.toNat + 88 := by
    simp
    omega
  have h2 : (p + 88 + off).toNat = (p + 88).toNat + off.toNat := by
    simp
    have : (p + 88).toNat + off.toNat < 2 ^ 64 := by
      have h3 : (p + 88).toNat = p.toNat + 88 := by
        simp
        omega
      have h4 : off.toNat ≤ sz := hOff
      have h5 : p.toNat + 88 + sz + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hHi
      have h6 : ABI.maxPermittedDataIncrease.toNat ≥ 0 := Nat.zero_le _
      omega
    omega
  rw [h2, h1]

theorem rdU32_eq_of_bytes {a b : ByteArray} {off : Nat}
    (h : ∀ i, i < 4 → byteArrayRead a (off + i) = byteArrayRead b (off + i)) :
    byteArrayReadU32 a off = byteArrayReadU32 b off := by
  simp only [byteArrayReadU32]
  have h0 : byteArrayRead a off = byteArrayRead b off := by
    have := h 0 (by decide)
    simpa using this
  have h1 : byteArrayRead a (off + 1) = byteArrayRead b (off + 1) := h 1 (by decide)
  have h2 : byteArrayRead a (off + 2) = byteArrayRead b (off + 2) := h 2 (by decide)
  have h3 : byteArrayRead a (off + 3) = byteArrayRead b (off + 3) := h 3 (by decide)
  rw [h0, h1, h2, h3]

theorem rdU64_eq_of_bytes {a b : ByteArray} {off : Nat}
    (h : ∀ i, i < 8 → byteArrayRead a (off + i) = byteArrayRead b (off + i)) :
    byteArrayReadU64 a off = byteArrayReadU64 b off := by
  have h0 : byteArrayRead a off = byteArrayRead b off := by
    have := h 0 (by omega)
    simpa using this
  have h1 : byteArrayRead a (off + 1) = byteArrayRead b (off + 1) := h 1 (by omega)
  have h2 : byteArrayRead a (off + 2) = byteArrayRead b (off + 2) := h 2 (by omega)
  have h3 : byteArrayRead a (off + 3) = byteArrayRead b (off + 3) := h 3 (by omega)
  have h4 : byteArrayRead a (off + 4) = byteArrayRead b (off + 4) := h 4 (by omega)
  have h5 : byteArrayRead a (off + 5) = byteArrayRead b (off + 5) := h 5 (by omega)
  have h6 : byteArrayRead a (off + 6) = byteArrayRead b (off + 6) := h 6 (by omega)
  have h7 : byteArrayRead a (off + 7) = byteArrayRead b (off + 7) := h 7 (by omega)
  have u32a : byteArrayReadU32 a off = byteArrayReadU32 b off := by
    apply rdU32_eq_of_bytes
    intro i hi
    have : off + i = off + i := rfl
    rw [this]
    exact h i (by omega)
  have u32b : byteArrayReadU32 a (off + 4) = byteArrayReadU32 b (off + 4) := by
    apply rdU32_eq_of_bytes
    intro i hi
    have : off + 4 + i = off + (4 + i) := by omega
    rw [this]
    exact h (4 + i) (by omega)
  simp only [byteArrayReadU64]
  rw [u32a, u32b]

theorem rdPk_eq_of_bytes {a b : ByteArray} {off : Nat}
    (h : ∀ i, i < 32 → byteArrayRead a (off + i) = byteArrayRead b (off + i)) :
    byteArrayReadPubkey a off = byteArrayReadPubkey b off := by
  unfold byteArrayReadPubkey
  have step := fun k (hk : k + 8 ≤ 32) => rdU64_eq_of_bytes (a := a) (b := b) (off := off + k)
    fun i hi => Nat.add_assoc off k i ▸ h (k + i) (by omega)
  rw [show off = off + 0 from rfl, step 0 (by decide), step 8 (by decide),
    step 16 (by decide), step 24 (by decide)]

theorem pool_nonScore_eq_of_bytes {a b : ByteArray}
    (h : ∀ i, i < 104 → (i < 56 ∨ 64 ≤ i) → byteArrayRead a i = byteArrayRead b i) :
    (EpochPool.readBytes a).magic = (EpochPool.readBytes b).magic ∧
    (EpochPool.readBytes a).cfg = (EpochPool.readBytes b).cfg ∧
    (EpochPool.readBytes a).epoch = (EpochPool.readBytes b).epoch ∧
    (EpochPool.readBytes a).epochMintCap = (EpochPool.readBytes b).epochMintCap ∧
    (EpochPool.readBytes a).totalMinted = (EpochPool.readBytes b).totalMinted :=
  ⟨rdU32_eq_of_bytes (off := 0) fun i hi => by
      simpa only [Nat.zero_add] using h i (by omega) (Or.inl (by omega)),
    rdPk_eq_of_bytes (off := 8) fun i hi => h (8 + i) (by omega) (Or.inl (by omega)),
    rdU64_eq_of_bytes (off := 40) fun i hi => h (40 + i) (by omega) (Or.inl (by omega)),
    rdU64_eq_of_bytes (off := 48) fun i hi => h (48 + i) (by omega) (Or.inl (by omega)),
    rdU64_eq_of_bytes (off := 64) fun i hi => h (64 + i) (by omega) (Or.inr (by omega))⟩

theorem pool_nonMinted_eq_of_bytes {a b : ByteArray}
    (h : ∀ i, i < 104 → (i < 64 ∨ 72 ≤ i) → byteArrayRead a i = byteArrayRead b i) :
    (EpochPool.readBytes a).magic = (EpochPool.readBytes b).magic ∧
    (EpochPool.readBytes a).cfg = (EpochPool.readBytes b).cfg ∧
    (EpochPool.readBytes a).epoch = (EpochPool.readBytes b).epoch ∧
    (EpochPool.readBytes a).epochMintCap = (EpochPool.readBytes b).epochMintCap :=
  ⟨rdU32_eq_of_bytes (off := 0) fun i hi => by
      simpa only [Nat.zero_add] using h i (by omega) (Or.inl (by omega)),
    rdPk_eq_of_bytes (off := 8) fun i hi => h (8 + i) (by omega) (Or.inl (by omega)),
    rdU64_eq_of_bytes (off := 40) fun i hi => h (40 + i) (by omega) (Or.inl (by omega)),
    rdU64_eq_of_bytes (off := 48) fun i hi => h (48 + i) (by omega) (Or.inl (by omega))⟩

theorem mint_nonSupply_eq_of_bytes {a b : ByteArray}
    (h : ∀ i, i < 82 → (i < 36 ∨ 44 ≤ i) → byteArrayRead a i = byteArrayRead b i) :
    byteArrayRead a 45 = byteArrayRead b 45 ∧
    byteArrayReadU32 a 0 = byteArrayReadU32 b 0 ∧
    byteArrayReadPubkey a 4 = byteArrayReadPubkey b 4 := by
  refine ⟨h 45 (by omega) (by omega), ?_, ?_⟩
  · apply rdU32_eq_of_bytes
    intro i hi
    have h1 : 0 + i < 82 := by omega
    have h2 : 0 + i < 36 ∨ 44 ≤ 0 + i := by omega
    have h3 := h (0 + i) h1 h2
    simpa using h3
  · apply rdPk_eq_of_bytes
    intro i hi
    have h1 : 4 + i < 82 := by omega
    have h2 : 4 + i < 36 ∨ 44 ≤ 4 + i := by omega
    have h3 := h (4 + i) h1 h2
    simpa using h3

theorem readPk_slotData_eq {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {j : Nat} (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    {off : Nat} (hEnd : off + 32 ≤ (c.acctOrEmpty (metas[j]'hj).key).data.size) :
    readPubkey (serializeTx c metas sg ix pid)
        (AccountView.dataPtr (slotOf c metas sg j) + UInt64.ofNat off) =
      byteArrayReadPubkey (c.acctOrEmpty (metas[j]'hj).key).data off := by
  have hInfo := serializeTx_slot_info c metas sg ix pid hB hj hndj
  have hLo : ACC_MEM_LO.toNat ≤ (slotOf c metas sg j).toNat := hInfo.1
  have hHi : (slotOf c metas sg j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo.2.1
  have hPD := dataPtr_toNat_of_lt (a := slotOf c metas sg j) (by omega)
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hOfN : ∀ n : Nat, n < 2 ^ 64 → (UInt64.ofNat n).toNat = n := fun n hn =>
    (UInt64.toNat_ofNat' (n := n)).trans (Nat.mod_eq_of_lt hn)
  have hOffN := hOfN off (by omega)
  have hBase : (AccountView.dataPtr (slotOf c metas sg j) + UInt64.ofNat off).toNat =
      (slotOf c metas sg j).toNat + 88 + off := by rw [u64_add_toNat_noWrap (by omega), hPD, hOffN]
  have hW : ∀ w : Nat, w + 8 ≤ 32 →
      (serializeTx c metas sg ix pid).readU64
          (AccountView.dataPtr (slotOf c metas sg j) + UInt64.ofNat off + UInt64.ofNat w) =
        byteArrayReadU64 (c.acctOrEmpty (metas[j]'hj).key).data (off + w) := fun w hw => by
    have hWn := hOfN w (by omega)
    have hPW : (AccountView.dataPtr (slotOf c metas sg j) + UInt64.ofNat off + UInt64.ofNat w).toNat =
        (slotOf c metas sg j).toNat + 88 + off + w := by
      rw [u64_add_toNat_noWrap (by omega), hBase, hWn]
    have hB' : ∀ t, t < 8 →
        (serializeTx c metas sg ix pid).mem
            (AccountView.dataPtr (slotOf c metas sg j) + UInt64.ofNat off + UInt64.ofNat w + UInt64.ofNat t) =
          byteArrayRead (c.acctOrEmpty (metas[j]'hj).key).data (off + w + t) := fun t ht => by
      have hTn := hOfN t (by omega)
      have hOWTn := hOfN (off + (w + t)) (by omega)
      have hEq : AccountView.dataPtr (slotOf c metas sg j) + UInt64.ofNat off + UInt64.ofNat w + UInt64.ofNat t =
          AccountView.dataPtr (slotOf c metas sg j) + UInt64.ofNat (off + (w + t)) := UInt64.toNat_inj.mp (by
        rw [u64_add_toNat_noWrap (by omega), hPW, hTn, u64_add_toNat_noWrap (by omega), hPD, hOWTn]
        omega)
      rw [hEq, hInfo.2.2.2.2.2.2.2.2.2 (off + (w + t)) (by omega), Nat.add_assoc]
    unfold SvmState.readU64 SvmState.readU32 byteArrayReadU64 byteArrayReadU32
    have hNat : ∀ t, t < 8 →
        (serializeTx c metas sg ix pid).mem
            (AccountView.dataPtr (slotOf c metas sg j) + UInt64.ofNat off + UInt64.ofNat w + OfNat.ofNat t) =
          byteArrayRead (c.acctOrEmpty (metas[j]'hj).key).data (off + w + t) := hB'
    have h0 := hNat 0 (by decide)
    rw [show (OfNat.ofNat 0 : UInt64) = 0 from rfl, UInt64.add_zero, Nat.add_zero] at h0
    dsimp only
    rw [h0, hNat 1 (by decide), hNat 2 (by decide), hNat 3 (by decide), hNat 4 (by decide),
      UInt64.add_assoc _ 4 1, UInt64.add_assoc _ 4 2, UInt64.add_assoc _ 4 3,
      show (4 + 1 : UInt64) = 5 from rfl, show (4 + 2 : UInt64) = 6 from rfl, show (4 + 3 : UInt64) = 7 from rfl,
      hNat 5 (by decide), hNat 6 (by decide), hNat 7 (by decide)]
  unfold readPubkey byteArrayReadPubkey
  have hWN : ∀ w, w + 8 ≤ 32 → (serializeTx c metas sg ix pid).readU64
      (AccountView.dataPtr (slotOf c metas sg j) + UInt64.ofNat off + OfNat.ofNat w) =
      byteArrayReadU64 (c.acctOrEmpty (metas[j]'hj).key).data (off + w) := hW
  have h0 := hWN 0 (by decide)
  rw [show (OfNat.ofNat 0 : UInt64) = 0 from rfl, UInt64.add_zero, Nat.add_zero] at h0
  rw [h0, hWN 8 (by decide), hWN 16 (by decide), hWN 24 (by decide)]

theorem slot_size_post_of_hdr {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {sPost : SvmState} {j : Nat} (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    {sz : UInt64}
    (hSz : (c.acctOrEmpty (metas[j]'hj).key).data.size = sz.toNat)
    (hLenP : sPost.readU64 (slotOf c metas sg j + ABI.accDataLenOffset) = sz) :
    ((commitTx c metas sg sPost).acctOrEmpty (metas[j]'hj).key).data.size = sz.toNat := by
  rcases commitTx_accts_cases c metas sg sPost (metas[j]'hj).key with hEq | ⟨k, hk, hkj, -, hndk, hSlot⟩
  · simpa [Chain.acctOrEmpty, hEq] using hSz
  · have hkj' : k = j := txAccSpecs_nonDup_unique c metas sg hk hj hndk hndj hkj
    subst hkj'
    unfold Chain.acctOrEmpty
    rw [hSlot, readChainAcctFromSlot_size, hLenP]

theorem inc_safety_of_no_pool_change {cfg : IncCfg} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {sPost : SvmState}
    (hC : IncCfgLive cfg c) (hPS : IncPoolsSafe cfg c)
    (hCfg' : ((commitTx c metas sg sPost).acctOrEmpty cfg.cfgKey).owner =
        (c.acctOrEmpty cfg.cfgKey).owner ∧
      ((commitTx c metas sg sPost).acctOrEmpty cfg.cfgKey).data =
        (c.acctOrEmpty cfg.cfgKey).data)
    (hMint' : ((commitTx c metas sg sPost).acctOrEmpty cfg.mintKey).owner =
        (c.acctOrEmpty cfg.mintKey).owner ∧
      ((commitTx c metas sg sPost).acctOrEmpty cfg.mintKey).data =
        (c.acctOrEmpty cfg.mintKey).data)
    (hNoPool : ∀ k, IncPoolLive cfg k c ∨ IncPoolLive cfg k (commitTx c metas sg sPost) →
      ((commitTx c metas sg sPost).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      ((commitTx c metas sg sPost).acctOrEmpty k).data = (c.acctOrEmpty k).data) :
    let c' := commitTx c metas sg sPost
    IncCfgLive cfg c' ∧
    splMintSupply c' cfg.mintKey = splMintSupply c cfg.mintKey ∧
    IncPoolsSafe cfg c' ∧
    (∀ k, livePoolMinted cfg c' k = livePoolMinted cfg c k) ∧
    IncPoolFrozen cfg c c' := by
  refine ⟨incCfgLive_of_same_accts hC (commitTx_isSome_of_isSome _ _ _ _ _ hC.cfgExists) hCfg'.1 hCfg'.2
      (commitTx_isSome_of_isSome _ _ _ _ _ hC.mintExists) hMint'.1 hMint'.2,
    congrArg (byteArrayReadU64 · 36) hMint'.2, fun k hk => ?_, fun k => ?_, fun k hL => ?_⟩
  · have hEq := hNoPool k (Or.inr hk)
    have hL0 := incPoolLive_of_owner_data hk hEq.1.symm hEq.2.symm
    have hR : incPoolRecord (commitTx c metas sg sPost) k = incPoolRecord c k := by
      unfold incPoolRecord
      rw [hEq.2]
    rw [hR]
    exact hPS k hL0
  · by_cases hL : IncPoolLive cfg k c ∨ IncPoolLive cfg k (commitTx c metas sg sPost)
    · have hEq := hNoPool k hL
      simp only [livePoolMinted, incPoolRecord, hEq.1, hEq.2]
      rfl
    · simp only [livePoolMinted]
      rw [ite_eq_right (fun h => absurd (Or.inr ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩) hL),
        ite_eq_right (fun h => absurd (Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩) hL)]
  · have hEq := hNoPool k (Or.inl hL)
    exact incPoolFrozen_at_of_owner_data hL hEq.1 hEq.2

end Percolator.Verify.AbstractIncStepBase

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncStepBase."
