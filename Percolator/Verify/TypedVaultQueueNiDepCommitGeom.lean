import Percolator.Verify.TypedCoreCpiDischarge
import Percolator.Verify.TypedVaultDepositNavPost
import LeanSVM.Verify.Hygiene

/-! # Generic 7-Account Linked Core Deposit Portfolio Commit Geometry -/

namespace Percolator.Verify.TypedVaultQueueNiDepCommitGeom

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator PercolatorVault Percolator.Verify.TypedCoreCpiDischarge
open Percolator.Verify.TypedVaultDepositNoDilution Percolator.Verify.TypedVaultDepositNavPost

theorem get_memReadBytes (m : Ptr → UInt8) (p : Ptr) (n k : Nat) (hk : k < n) :
    (memReadBytes m p n)[k]? = some (m (p + UInt64.ofNat k)) := by
  induction n generalizing p k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero =>
      simp only [memReadBytes, List.getElem?_cons_zero]
      have h0 : UInt64.ofNat 0 = 0 := rfl
      rw [h0, u64_add_0]
    | succ k' =>
      simp only [memReadBytes, List.getElem?_cons_succ]
      rw [ih (p + 1) k' (by omega), u64_add_assoc, show (1 : UInt64) + UInt64.ofNat k' =
        UInt64.ofNat (k' + 1) from by
          change UInt64.ofNat 1 + UInt64.ofNat k' = UInt64.ofNat (k' + 1)
          rw [← UInt64.ofNat_add, Nat.add_comm]]

theorem u64ToLeBytes_get (v : UInt64) (k : Nat) (hk : k < 8) :
    (u64ToLeBytes v)[k]? = some (u64Byte v k) := by
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem byte_of_readU64_eq {m1 m2 : Ptr → UInt8} {p1 p2 : Ptr}
    (h : memReadU64 m1 p1 = memReadU64 m2 p2) (k : Nat) (hk : k < 8) :
    m1 (p1 + UInt64.ofNat k) = m2 (p2 + UInt64.ofNat k) := by
  have h1 : u64Byte (memReadU64 m1 p1) k = m1 (p1 + UInt64.ofNat k) := by
    have hb := congrArg (fun xs : List UInt8 => xs[k]?) (memReadBytes_8_eq_u64ToLeBytes m1 p1)
    rw [get_memReadBytes m1 p1 8 k hk, u64ToLeBytes_get _ k hk] at hb
    exact (Option.some.inj hb).symm
  have h2 : u64Byte (memReadU64 m2 p2) k = m2 (p2 + UInt64.ofNat k) := by
    have hb := congrArg (fun xs : List UInt8 => xs[k]?) (memReadBytes_8_eq_u64ToLeBytes m2 p2)
    rw [get_memReadBytes m2 p2 8 k hk, u64ToLeBytes_get _ k hk] at hb
    exact (Option.some.inj hb).symm
  exact h1.symm.trans ((congrArg (fun v => u64Byte v k) h).trans h2)

theorem byte_of_readPubkey_eq {m1 m2 : Ptr → UInt8} {p1 p2 : Ptr}
    (h : memReadPubkey m1 p1 = memReadPubkey m2 p2) (k : Nat) (hk : k < 32) :
    m1 (p1 + UInt64.ofNat k) = m2 (p2 + UInt64.ofNat k) := by
  have hPk (pk : Pubkey) : (pubkeyToBytes pk)[k]? = some (pubkeyByte pk k) := by
    have h8 : ∀ v : UInt64, (u64ToLeBytes v).length = 8 := fun _ => rfl
    simp only [pubkeyToBytes, pubkeyByte, List.getElem?_append, List.length_append, h8, Nat.reduceAdd]
    by_cases h0 : k < 8
    · simp only [h0, ↓reduceIte, show k < 16 from by omega, show k < 24 from by omega]
      exact u64ToLeBytes_get _ k h0
    · by_cases h1 : k < 16
      · simp only [h0, h1, ↓reduceIte, show k < 24 from by omega]
        exact u64ToLeBytes_get _ (k - 8) (by omega)
      · by_cases h2 : k < 24
        · simp only [h0, h1, h2, ↓reduceIte]
          exact u64ToLeBytes_get _ (k - 16) (by omega)
        · simp only [h0, h1, h2, ↓reduceIte]
          exact u64ToLeBytes_get _ (k - 24) (by omega)
  have h1 : pubkeyByte (memReadPubkey m1 p1) k = m1 (p1 + UInt64.ofNat k) := by
    have hb := congrArg (fun xs : List UInt8 => xs[k]?) (memReadBytes_32_eq_pubkeyToBytes_mem m1 p1)
    rw [get_memReadBytes m1 p1 32 k hk, hPk] at hb
    exact (Option.some.inj hb).symm
  have h2 : pubkeyByte (memReadPubkey m2 p2) k = m2 (p2 + UInt64.ofNat k) := by
    have hb := congrArg (fun xs : List UInt8 => xs[k]?) (memReadBytes_32_eq_pubkeyToBytes_mem m2 p2)
    rw [get_memReadBytes m2 p2 32 k hk, hPk] at hb
    exact (Option.some.inj hb).symm
  exact h1.symm.trans ((congrArg (fun v => pubkeyByte v k) h).trans h2)

theorem off_split (p : Ptr) (a n : Nat) (ha : a ≤ n) :
    p + UInt64.ofNat n = p + UInt64.ofNat a + UInt64.ofNat (n - a) := by
  rw [u64_add_assoc, ← UInt64.ofNat_add, show a + (n - a) = n from by omega]

theorem info_span_bounds {info : CpiAccountInfo} {a : AccountView} (sh : InfoSlotShape info a) :
    info.ownerPtr.toNat = a.toNat + 40 ∧
    info.lamportsPtr.toNat = a.toNat + 72 ∧
    (info.lamportsPtr + 8).toNat = a.toNat + 80 ∧
    info.dataPtr.toNat = a.toNat + 88 ∧
    (info.infoPtr + 16).toNat = info.infoPtr.toNat + 16 := by
  have aNW := sh.accNW
  have iHi := sh.infoHi
  have sLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hLam : info.lamportsPtr.toNat = a.toNat + 72 := by
    rw [sh.lamEq, u64_add_toNat_noWrap (by
      change a.toNat + 72 < 2 ^ 64
      omega)]
    rfl
  refine ⟨by
      rw [sh.ownEq, u64_add_toNat_noWrap (by
        change a.toNat + 40 < 2 ^ 64
        omega)]
      rfl,
    hLam,
    by
      rw [u64_add_toNat_noWrap (by
        rw [hLam]
        change _ + 8 < 2 ^ 64
        omega), hLam]
      rfl,
    by
      rw [sh.dataEq, AccountView.dataPtr, u64_add_toNat_noWrap (by
        change a.toNat + 88 < 2 ^ 64
        omega)]
      rfl,
    u64_add_toNat_noWrap (by
      change info.infoPtr.toNat + 16 < 2 ^ 64
      omega)⟩

theorem deposit_portfolio_commit_geom {s u : SvmState} {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    {perc dex pfl dep tok mint dv tp : AccountView}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hWins : ∀ a ∈ [dex, pfl, dep, tok, mint, dv, tp], AccWindow a)
    (hMems : ∀ a ∈ [dex, pfl, dep, tok, mint, dv, tp], inAccMem a 88)
    (hLens : ∀ a ∈ [dex, pfl, dep, tok, mint, dv, tp],
      a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
      s.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN)
    (hDisj : ([dex, pfl, dep, tok, mint, dv, tp]).Pairwise fun a b =>
      a.toNat + 88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat ≤ b.toNat ∨
      b.toNat + 88 + (s.readU64 (b + ABI.accDataLenOffset)).toNat ≤ a.toNat)
    (hNodup : ([dex, pfl, dep, tok, mint, dv, tp].map (accKey s)).Nodup)
    (hPercMem : inAccMem perc 88) (hPflLen : s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size)
    (hPflOwn : accOwner s pfl = accKey s perc)
    (wire : CpiInvokeSpec s u call perc ix
      [(dex, 1, 0), (pfl, 1, 0), (dep, 0, 1), (tok, 1, 0), (mint, 0, 0), (dv, 1, 0), (tp, 0, 0)]
      [dex, pfl, dep, tok, mint, dv, tp])
    (hIx9 : ix.len = 9) (hPriv : cpiPrivilegesValid u.mem (call.inv u) = true) :
    Nonempty (PortfolioCommitGeometry u.mem (call.inv u) pfl) := by
  obtain ⟨hRes, hLenI, _, _, hInfos⟩ := cpi7_resolve_positional wire hHi hWins hNodup
  obtain ⟨cs, hM⟩ := cpi7_marshal_some wire hHi hWins hNodup (fun a ha => (hLens a ha).2) hIx9 (accKey s perc)
  obtain ⟨hSh, hD, _⟩ := cpi7_views_geom hHi hMems hLens hDisj wire hLenI hInfos
  obtain ⟨_, hIAt, hSp, hStr, _, _⟩ := cpi7_slot_str_disj hHi hWins hNodup hM wire
  have hMeta := cpi7_valid_slot_meta wire hHi hWins hNodup hPriv hM
  have hWr1 : cpiMetaAllowsWrite u.mem (call.inv u) ((call.inv u).infos[1]'(by omega)) = true :=
    cpi7_slot_allows_write wire hHi hWins hNodup hPriv (k := 1) (by decide)
      (by rw [wire.metas]
          rfl) hIAt.2.1 (by omega)
  have hInfo1 : (call.inv u).infos[1]'(by omega) = expectedCpiInfo s (call.infosPtr + 56) pfl :=
    Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hIAt.2.1)
  have hPflMem := hMems pfl (by simp)
  have hDP1 : pfl.dataPtr.toNat = pfl.toNat + 88 :=
    u64_add_toNat_noWrap (by change pfl.toNat + 88 < 2 ^ 64
                             have := hPflMem.2
                             omega)
  have hDLPfl : ((call.inv u).infos[1]'(by omega)).dataLen = PflOff.size := by
    rw [hInfo1]
    exact hPflLen
  have hOwned : memEq32 u.mem ((call.inv u).infos[1]'(by omega)).ownerPtr (call.inv u).progKeyPtr = true := by
    rw [memEq32_iff_memReadPubkey, hInfo1, wire.programPtr]
    change memReadPubkey u.mem (pfl + ABI.accOwnerOffset) = memReadPubkey u.mem perc.keyPtr
    have h40 : (pfl + ABI.accOwnerOffset).toNat = pfl.toNat + 40 :=
      u64_add_toNat_noWrap (by have := hPflMem.2
                               change pfl.toNat + 40 < 2 ^ 64
                               omega)
    have h8 : perc.keyPtr.toNat = perc.toNat + 8 :=
      u64_add_toNat_noWrap (by have := hPercMem.2
                               change perc.toNat + 8 < 2 ^ 64
                               omega)
    have hEqO : memReadPubkey u.mem (pfl + ABI.accOwnerOffset) = accOwner s pfl :=
      readPubkey_eq_of_memEqRange (by have := hPflMem.2
                                      omega)
        (fun x hx => wire.above x (by unfold inSpan at hx
                                      have := hPflMem.1
                                      omega))
    have hEqK : memReadPubkey u.mem perc.keyPtr = accKey s perc :=
      readPubkey_eq_of_memEqRange (by have := hPercMem.2
                                      omega)
        (fun x hx => wire.above x (by unfold inSpan at hx
                                      have := hPercMem.1
                                      omega))
    exact hEqO.trans (hPflOwn.trans hEqK.symm)
  have hC1Mem := hSp 1 (by decide) PflOff.size (hStr 1 (by decide) pfl PflOff.size rfl hPflLen)
  have hC1DP : (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1)).toNat =
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1).toNat + 88 :=
    u64_add_toNat_noWrap (by have := hC1Mem.2
                             change _ + 88 < 2 ^ 64
                             omega)
  have hLater (j : Nat) (hj : j < (call.inv u).infos.length) (hGt : 1 < j) (off : Nat)
      (hOff : off < PflOff.size.toNat) :
      ¬ inSpanNat ((call.inv u).infos[j]'hj).ownerPtr 32
        (((call.inv u).infos[1]'(by omega)).dataPtr + UInt64.ofNat off) ∧
      ¬ inSpanNat (((call.inv u).infos[j]'hj).infoPtr + 16) 8
        (((call.inv u).infos[1]'(by omega)).dataPtr + UInt64.ofNat off) ∧
      ¬ inSpanNat (((call.inv u).infos[j]'hj).lamportsPtr + 8) 8
        (((call.inv u).infos[1]'(by omega)).dataPtr + UInt64.ofNat off) ∧
      ¬ inSpanNat ((call.inv u).infos[j]'hj).dataPtr ((call.inv u).infos[j]'hj).dataLen.toNat
        (((call.inv u).infos[1]'(by omega)).dataPtr + UInt64.ofNat off) ∧
      ¬ inSpan ((call.inv u).infos[j]'hj).lamportsPtr 8
        (((call.inv u).infos[1]'(by omega)).dataPtr + UInt64.ofNat off) := by
    have hShJ := hSh j hj
    obtain ⟨hOwnJ, hLamJ, hLenJ, hDatJ, hInfJ⟩ := info_span_bounds hShJ
    have hDj := (hD 1 j (by omega) hj (by omega)).1
    have hA : (((call.inv u).infos[1]'(by omega)).dataPtr + UInt64.ofNat off).toNat =
        pfl.toNat + 88 + off := by
      rw [hInfo1]
      change (pfl.dataPtr + UInt64.ofNat off).toNat = _
      rw [u64_add_ofNat_toNat_noWrap (by have := (hLens pfl (by simp)).1
                                         rw [hPflLen] at this
                                         omega), hDP1]
    have hInfoHi := hShJ.infoHi
    have hPflLo := hPflMem.1
    dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hDj
    rw [hDLPfl] at hDj
    refine ⟨fun h => by unfold inSpanNat at h
                        omega,
            fun h => by unfold inSpanNat at h
                        omega,
            fun h => by unfold inSpanNat at h
                        omega,
            fun h => by unfold inSpanNat at h
                        omega,
            fun h => by unfold inSpan at h
                        change _ ≤ _ ∧ _ < _ + 8 at h
                        omega⟩
  have hSelfLam (off : Nat) (hOff : off < PflOff.size.toNat) :
      ¬ inSpan ((call.inv u).infos[1]'(by omega)).lamportsPtr 8
        (((call.inv u).infos[1]'(by omega)).dataPtr + UInt64.ofNat off) := by
    intro h
    rw [hInfo1] at h
    unfold inSpan at h
    change (pfl + ABI.accLamportsOffset).toNat ≤ (pfl.dataPtr + UInt64.ofNat off).toNat ∧
      (pfl.dataPtr + UInt64.ofNat off).toNat < (pfl + ABI.accLamportsOffset).toNat + 8 at h
    have hLam1 : (pfl + ABI.accLamportsOffset).toNat = pfl.toNat + 72 :=
      u64_add_toNat_noWrap (by have := hPflMem.2
                               change pfl.toNat + 72 < 2 ^ 64
                               omega)
    have hOff1 : (pfl.dataPtr + UInt64.ofNat off).toNat = pfl.toNat + 88 + off := by
      rw [u64_add_ofNat_toNat_noWrap (by have := (hLens pfl (by simp)).1
                                         rw [hPflLen] at this
                                         omega), hDP1]
    omega
  exact ⟨{
    resolved := (call.inv u).infos
    resolve := hRes
    index := by omega
    dataPtr := by rw [hInfo1]
                  rfl
    nonDup := (hMeta.1 ⟨1, by decide⟩).2
    writable := hWr1
    owned := hOwned
    sourceBound := by
      have := (hLens pfl (by simp)).1
      rw [hDLPfl, hInfo1]
      change pfl.dataPtr.toNat + PflOff.size.toNat ≤ 2 ^ 64
      rw [hPflLen] at this
      omega
    slotBound := by
      rw [hC1DP]
      have := hC1Mem.2
      have hC : PflOff.capital.toNat = 88 := rfl
      have hS : PflOff.size.toNat = 976 := rfl
      omega
    fit := by rw [hDLPfl]
              decide
    selfLam := fun k hk => hSelfLam (PflOff.capital.toNat + k) (by change 88 + k < 976
                                                                   omega)
    later := fun j hj hGt _ _ k hk => hLater j hj hGt (PflOff.capital.toNat + k) (by change 88 + k < 976
                                                                                     omega)
    allFit := by rw [hDLPfl]
                 exact Nat.le_refl _
    selfLamAll := hSelfLam
    laterAll := fun j hj hGt _ _ off hOff => hLater j hj hGt off hOff
  }⟩

end Percolator.Verify.TypedVaultQueueNiDepCommitGeom

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueNiDepCommitGeom."
