import Percolator.Verify.AbstractCoreCpiCommit
import Percolator.Verify.AbstractCoreCpiSlotMeta

/-! Callee input parsing, instruction readback and slot stride disjointness. -/

namespace Percolator.Verify.AbstractCoreCpiDischarge

open LeanSVM
open LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.WireAuto.CpiBufAuto Percolator.Core
open Percolator.Verify.AbstractInsWithdrawExists

theorem valid7_parse_and_unpack {cs : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) (hLen : specs.length = 7)
    (hNonDup : ∀ k : Fin 7, (specs[k.1]'(by omega)).isDup = false) :
    let c0 := accPtr ACC_MEM_LO specs 0
    let c1 := accPtr ACC_MEM_LO specs 1
    let c2 := accPtr ACC_MEM_LO specs 2
    let c3 := accPtr ACC_MEM_LO specs 3
    let c4 := accPtr ACC_MEM_LO specs 4
    let c5 := accPtr ACC_MEM_LO specs 5
    let c6 := accPtr ACC_MEM_LO specs 6
    let ix : LeanSVM.ByteSlice := ⟨afterAccsPtr ACC_MEM_LO specs + 8, ixLen⟩
    let pid : Ptr := afterAccsPtr ACC_MEM_LO specs + 8 + ixLen
    Input.parseIxOnly ACC_MEM_LO cs = .ok (7, c0, ix, pid) cs ∧
    VaultOps.VaultTransferAccs.unpack ACC_MEM_LO cs = .ok (c0, c1, c2, c3, c4, c5, c6, ix, pid) cs ∧
    parseStrict7Trail ACC_MEM_LO PErr.aliasedAccounts cs =
      .ok (c0, c1, c2, c3, c4, c5, c6, accPtr ACC_MEM_LO specs 7, 0, ix, pid) cs := by
  have hP7 := hv.parse7_valid (by omega)
  have hPix := hv.parseIxOnly_valid
  rw [hLen] at hPix
  have hNd : ∀ (k : Nat) (hk : k < 7),
      AccountView.requireNonDup (accPtr ACC_MEM_LO specs k) PErr.aliasedAccounts cs = .ok () cs := fun k hk => by
    have hsl := hv.slotsValid k (by omega)
    unfold ValidAccSlot at hsl
    rw [show (specs[k]'(by omega)).isDup = false from hNonDup ⟨k, hk⟩] at hsl
    exact (AccountView.requireNonDup_ok_iff ..).mpr ⟨hsl.1, rfl⟩
  have hNd7 : ∀ {β : Type} {f : SolanaM β} {r : β}, f cs = .ok r cs →
      (do
        AccountView.requireNonDup (accPtr ACC_MEM_LO specs 0) PErr.aliasedAccounts
        AccountView.requireNonDup (accPtr ACC_MEM_LO specs 1) PErr.aliasedAccounts
        AccountView.requireNonDup (accPtr ACC_MEM_LO specs 2) PErr.aliasedAccounts
        AccountView.requireNonDup (accPtr ACC_MEM_LO specs 3) PErr.aliasedAccounts
        AccountView.requireNonDup (accPtr ACC_MEM_LO specs 4) PErr.aliasedAccounts
        AccountView.requireNonDup (accPtr ACC_MEM_LO specs 5) PErr.aliasedAccounts
        AccountView.requireNonDup (accPtr ACC_MEM_LO specs 6) PErr.aliasedAccounts
        f) cs = .ok r cs := fun hf =>
    bind_step (hNd 0 (by decide)) (bind_step (hNd 1 (by decide)) (bind_step (hNd 2 (by decide))
      (bind_step (hNd 3 (by decide)) (bind_step (hNd 4 (by decide)) (bind_step (hNd 5 (by decide))
      (bind_step (hNd 6 (by decide)) hf))))))
  refine ⟨hPix, ?_, ?_⟩
  · unfold VaultOps.VaultTransferAccs.unpack unpack7 Input.parseStrict7
    exact bind_step (bind_step hP7 (hNd7 rfl)) rfl
  · unfold parseStrict7Trail Input.numAccounts
    have hGe : decide (UInt64.ofNat specs.length ≥ 7) = true := by simp [hLen]
    have h0 : Input.firstAccount ACC_MEM_LO = accPtr ACC_MEM_LO specs 0 := by
      have hZ0 : accOffsetNat specs 0 = 0 := by cases specs
                                                all_goals rfl
      unfold Input.firstAccount accPtr
      rw [hZ0]
      exact (u64_add_0 _).symm
    have hSkip := hv.skipAccounts_valid 7 (by omega)
    rw [hLen] at hSkip
    refine bind_step ((rawLoadU64_ok_iff ..).mpr ⟨hv.numAccsEq.symm, rfl⟩)
      (bind_step (AbstractInsWithdrawExists.guard hGe) ?_)
    rw [h0, hLen]
    exact bind_step (hv.nextCursor_at (by omega)) (bind_step (hv.nextCursor_at (by omega))
      (bind_step (hv.nextCursor_at (by omega)) (bind_step (hv.nextCursor_at (by omega))
      (bind_step (hv.nextCursor_at (by omega)) (bind_step (hv.nextCursor_at (by omega))
      (bind_step (hv.nextCursor_at (by omega)) (bind_step hSkip
      (bind_step ((rawLoadU64_ok_iff ..).mpr ⟨hv.ixLenEq.symm, rfl⟩) (hNd7 rfl)))))))))

theorem cpi7_ix_read {calleeId : Pubkey} {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {dex subj auth destTok mint vaultPda tokProg : AccountView}
    {cs : SvmState} {op : UInt8} {amount : UInt64}
    (_wire : CpiInvokeSpec s u call program ix
      [(dex, 1, 0), (subj, 1, 0), (auth, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vaultPda, 1, 0), (tokProg, 0, 0)]
      [dex, subj, auth, destTok, mint, vaultPda, tokProg])
    (hIx9 : (call.inv u).dataLen = 9)
    (hBytes : memReadBytes u.mem (call.inv u).dataPtr 9 = [op] ++ u64ToLeBytes amount)
    (hM : marshalCpiCalleeState calleeId u.mem (call.inv u) = some cs) :
    let cIxPtr := afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) + 8
    cs.readU8 cIxPtr = op ∧ cs.readU64 (cIxPtr + 1) = amount := by
  intro cIxPtr
  have h1 := memReadBytes_add u.mem (call.inv u).dataPtr 1 8
  rw [show (1 + 8 : Nat) = 9 from rfl, hBytes] at h1
  simp only [memReadBytes, List.singleton_append] at h1
  have hTail : memReadBytes u.mem ((call.inv u).dataPtr + 1) 8 = u64ToLeBytes amount := (List.cons.inj h1).2.symm
  rw [memReadBytes_8_eq_u64ToLeBytes] at hTail
  refine ⟨?_, ?_⟩
  · have h := marshalCpiCalleeState_ix_byte hM (off := 0) (hIx9.symm ▸ (by decide))
    exact (by simpa [u64_add_0] using h : cs.mem cIxPtr = u.mem (call.inv u).dataPtr).trans (List.cons.inj h1).1.symm
  · rw [← memReadU64_eq_readU64 cs, ← u64ToLeBytes_injective hTail]
    refine memReadU64_eq_of_8bytes_ptrs fun i hi => ?_
    have hB := marshalCpiCalleeState_ix_byte hM (off := 1 + i) (hIx9.symm ▸ by uomega)
    rwa [UInt64.ofNat_add, ← UInt64.add_assoc, ← UInt64.add_assoc] at hB

theorem cpi7_slot_str_disj {s u : SvmState} {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView} {cs : SvmState} {calleeId : Pubkey}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hWins : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], AccWindow a)
    (hNodup : ([dex, mkt, pool, destTok, mint, vault, tokProg].map (accKey s)).Nodup)
    (hM : marshalCpiCalleeState calleeId u.mem (call.inv u) = some cs)
    (wire : CpiInvokeSpec s u call percProg ix
      [(dex, 1, 0), (mkt, 1, 0), (pool, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vault, 1, 0), (tokProg, 0, 0)]
      [dex, mkt, pool, destTok, mint, vault, tokProg]) :
    let inv := call.inv u
    let specs := cpiCalleeAccSpecs u.mem inv
    ∃ (hSLen : specs.length = 7),
      (inv.infos[0]? = some (expectedCpiInfo s call.infosPtr dex) ∧
       inv.infos[1]? = some (expectedCpiInfo s (call.infosPtr + 56) mkt) ∧
       inv.infos[2]? = some (expectedCpiInfo s (call.infosPtr + 56 + 56) pool) ∧
       inv.infos[3]? = some (expectedCpiInfo s (call.infosPtr + 56 + 56 + 56) destTok) ∧
       inv.infos[4]? = some (expectedCpiInfo s (call.infosPtr + 56 + 56 + 56 + 56) mint) ∧
       inv.infos[5]? = some (expectedCpiInfo s (call.infosPtr + 56 + 56 + 56 + 56 + 56) vault) ∧
       inv.infos[6]? = some (expectedCpiInfo s (call.infosPtr + 56 + 56 + 56 + 56 + 56 + 56) tokProg)) ∧
      (∀ (k : Nat) (hk : k < 7) (len : UInt64),
        88 + len.toNat ≤ (specs[k]'(by
            rw [hSLen]
            exact hk)).stride.toNat →
        inAccMem (accPtr ACC_MEM_LO specs k) (88 + len.toNat)) ∧
      (∀ (k : Nat) (hk : k < 7) (v : AccountView) (len : UInt64),
        [dex, mkt, pool, destTok, mint, vault, tokProg][k]? = some v →
        s.readU64 (v + ABI.accDataLenOffset) = len →
        88 + len.toNat ≤ (specs[k]'(by
            rw [hSLen]
            exact hk)).stride.toNat) ∧
      (∀ {i j : Nat} (hi : i < 7) (hj : j < 7), i ≠ j → ∀ {lenI lenJ : UInt64},
        88 + lenI.toNat ≤ (specs[i]'(by
            rw [hSLen]
            exact hi)).stride.toNat →
        88 + lenJ.toNat ≤ (specs[j]'(by
            rw [hSLen]
            exact hj)).stride.toNat →
        spansDisjoint (accPtr ACC_MEM_LO specs i) (88 + lenI) (accPtr ACC_MEM_LO specs j) (88 + lenJ)) ∧
      (∀ k (hk : k < 7), 88 ≤ (specs[k]'(by
          rw [hSLen]
          exact hk)).stride.toNat) := by
  intro inv specs
  have hv := marshalCpiCalleeState_valid_input hM
  obtain ⟨hRes, hLenI, hSpecs, _, hInfos⟩ := cpi7_resolve_positional wire hHi hWins hNodup
  have hSLen : specs.length = 7 := (cpiCalleeAccSpecs_length hRes).trans hLenI
  have hNoW := hv.noWrap
  refine ⟨hSLen, hInfos ▸ expectedInfos_get, ?_, ?_, ?_, ?_⟩
  · intro k hk len hLe
    have hkS : k < specs.length := hSLen.symm ▸ hk
    have := hv.accPtr_toNat (Nat.le_of_lt hkS)
    have := accOffsetNat_add_stride_le_total hkS
    dsimp only [specs, inv] at hLe this ⊢
    exact ⟨by uomega, by uomega⟩
  · intro k hk v len hVk hLenV
    have hkS : k < specs.length := hSLen.symm ▸ hk
    have hkI : k < inv.infos.length := hLenI.symm ▸ hk
    have hGe := cpi7_stride_ge88 hM hRes hSpecs hkS
    have hDl := expectedCpiInfosList_getElem_dataLen s call.infosPtr
      (cpi7V dex mkt pool destTok mint vault tokProg) k (hInfos ▸ hkI)
    obtain ⟨_, hvEq⟩ := List.getElem_of_getElem? hVk
    have hInfEq : (inv.infos[k]'hkI).dataLen = len := by
      rw [congrArg CpiAccountInfo.dataLen (getElem_eq_of_eq hInfos hkI), hDl, hvEq, hLenV]
    rw [hInfEq] at hGe
    dsimp only [specs, inv] at hGe ⊢
    omega
  · intro i j hi hj hne lenI lenJ hLI hLJ
    have hiS : i < specs.length := hSLen.symm ▸ hi
    have hjS : j < specs.length := hSLen.symm ▸ hj
    have hDj := hv.slots_disjoint hiS hjS hne
    have := hv.accPtr_toNat (Nat.le_of_lt hiS)
    have := hv.accPtr_toNat (Nat.le_of_lt hjS)
    have := accOffsetNat_add_stride_le_total hiS
    have := accOffsetNat_add_stride_le_total hjS
    dsimp only [specs, inv] at *
    have hE1 : (88 + lenI).toNat = 88 + lenI.toNat := u64_add_toNat_noWrap (by uomega)
    have hE2 : (88 + lenJ).toNat = 88 + lenJ.toNat := u64_add_toNat_noWrap (by uomega)
    unfold spansDisjoint at hDj ⊢
    rw [hE1, hE2]
    exact hDj.imp (by omega) (by omega)
  · intro k hk
    have := cpi7_stride_ge88 hM hRes hSpecs (hSLen.symm ▸ hk)
    dsimp only [specs, inv] at this ⊢
    omega

end Percolator.Verify.AbstractCoreCpiDischarge

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreCpiDischarge."
