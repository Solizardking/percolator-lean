import Percolator.Verify.AbstractVaultLpOracleAmmHandler
import LeanSVM.Verify.CpiInvokeAuto

/-!
Helper lemmas for Agave-marshaling `OracleAmmMatcher` CPI writeback: privilege/writeback
extraction, `ctxAcc`/`lpPfl` pubkey & span binding, and 32-byte response readback via
`commitCpiCalleeWritable_data_byte` (Issues #131, #150, Astra 6.3 P0 fix).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultLpOracleAmmMarshal

open LeanSVM LeanSVM.Verify
open Percolator.OracleAmmMatcher
open Percolator.Verify.AbstractVaultLpOracleAmmHandler

/-- Meta `0` naming the head caller info resolves to it and is write-allowed. -/
theorem cpiMeta0_resolved {mem : Ptr → UInt8} {inv : CpiInvocation}
    {info0 : CpiAccountInfo} {restI resolved : List CpiAccountInfo}
    {isSg0 : Bool} {restM : List CpiAccountMeta}
    (hPriv : cpiPrivilegesValid mem inv = true) (hInfos : inv.infos = info0 :: restI)
    (hMetas : decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat =
      { pubkeyPtr := info0.keyPtr, isWritable := true, isSigner := isSg0 } :: restM)
    (hRes : resolveCpiInfos mem inv = some resolved) (h0 : 0 < resolved.length) :
    cpiMetaAllowsWrite mem inv info0 = true ∧ resolved[0]'h0 = info0 := by
  have hm : 0 < (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).length := by
    rw [hMetas]
    exact Nat.succ_pos _
  obtain ⟨info, hInfo, hSpec⟩ := CpiInvokeAuto.resolveMeta hPriv (List.getElem?_eq_getElem hm)
  have h1 := resolveCpiInfos_getElem hRes hm h0
  rw [CpiInvokeAuto.cpiMetaInfo, List.getElem?_eq_getElem hm, Option.bind_some, h1] at hInfo
  cases hInfo
  simp only [hMetas, List.getElem_cons_zero, resolveCpiInfo_eq_find?, hInfos, List.find?,
    memEq32_self, Option.some.injEq] at h1
  exact ⟨h1 ▸ hSpec.writeAllowed (by simp only [hMetas, List.getElem_cons_zero]), h1.symm⟩

theorem cpiMeta_allowsWrite_eq_m0 {mem : Ptr → UInt8} {inv : CpiInvocation}
    {m0 m1 m2 : CpiAccountMeta} {info : CpiAccountInfo}
    (hMetas : decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat = [m0, m1, m2])
    (hW1 : m1.isWritable = false) (hW2 : m2.isWritable = false)
    (hW : cpiMetaAllowsWrite mem inv info = true) :
    memEq32 mem info.keyPtr m0.pubkeyPtr = true := by
  unfold cpiMetaAllowsWrite at hW
  split at hW
  · cases hW
  · simp only [hMetas, List.any_cons, List.any_nil, hW1, hW2, Bool.false_and, Bool.or_false,
      Bool.and_eq_true] at hW
    exact hW.2

theorem accPtr_zero_eq (specs : List SerializedAccSpec) :
    accPtr ACC_MEM_LO specs 0 = ACC_MEM_LO + 8 := by
  have h0 : accOffsetNat specs 0 = 0 := by
    cases specs
    all_goals rfl
  rw [accPtr, h0]
  rfl

/-- Derived `ctxAcc`/`lpPfl` pubkey & span binding directly from Agave-marshaled callee state. -/
theorem oracleAmm_ctxBind {sM cs : SvmState} {inv : CpiInvocation}
    {resolved : List CpiAccountInfo} {m1 : CpiAccountMeta} {p5 p3 : Ptr} {k5 k3 : Pubkey}
    {sg0 w2 sg2 : Bool}
    (hvCs : ValidSerializedInput cs ACC_MEM_LO (cpiCalleeAccSpecs sM.mem inv) inv.dataLen)
    (hRes : resolveCpiInfos sM.mem inv = some resolved)
    (hMetas3 : decodeCpiMetas sM.mem inv.metasPtr inv.metasLen.toNat =
      [{ pubkeyPtr := p5, isWritable := true, isSigner := sg0 }, m1,
       { pubkeyPtr := p3, isWritable := w2, isSigner := sg2 }])
    (hK5 : readPubkey sM p5 = k5) (hK3 : readPubkey sM p3 = k3)
    {ctxAcc feedAcc lpPfl : AccountView} {ix' : LeanSVM.ByteSlice} {progId : Ptr}
    (hP : Input.parseStrict3 ACC_MEM_LO PErr.aliasedAccounts cs =
      .ok (ctxAcc, feedAcc, lpPfl, ix', progId) cs) :
    ctxAcc.dataPtr = AccountView.dataPtr (ACC_MEM_LO + 8) ∧
    SpanValid ctxAcc.dataPtr AmmOff.size ∧
    readPubkey cs (AccountView.keyPtr ctxAcc) = k5 ∧
    readPubkey cs (AccountView.keyPtr lpPfl) = k3 := by
  obtain ⟨_, h3', rfl, _, rfl, _, _, hNd0', _, hNd2'⟩ := hvCs.parseStrict3_ok hP
  have hKeys := cpiCalleeAccSpecs_keys_eq hRes
  rw [hMetas3] at hKeys
  have hKey (i : Nat) (hi : i < (cpiCalleeAccSpecs sM.mem inv).length) :
      some ((cpiCalleeAccSpecs sM.mem inv)[i]).key = ([{ pubkeyPtr := p5, isWritable := true, isSigner := sg0 },
        m1, { pubkeyPtr := p3, isWritable := w2, isSigner := sg2 }].map (cpiMetaKey sM.mem))[i]? := by
    rw [← hKeys, List.getElem?_map, List.getElem?_eq_getElem hi]
    rfl
  have hA0 := accPtr_zero_eq (cpiCalleeAccSpecs sM.mem inv)
  have hS0 := hvCs.slotsValid 0 (by omega)
  have hS2 := hvCs.slotsValid 2 (by omega)
  unfold ValidAccSlot at hS0 hS2
  simp only [hNd0', hNd2', Bool.false_eq_true, ↓reduceIte] at hS0 hS2
  refine ⟨by rw [hA0], by rw [hA0]
                          decide, hS0.2.2.2.2.1.trans ((Option.some.inj (hKey 0 (by omega))).trans hK5),
    hS2.2.2.2.2.1.trans ((Option.some.inj (hKey 2 (by omega))).trans hK3)⟩

/-- Derived 32-byte response readback from `tQuote` into `settlePre` via Agave CPI writeback. -/
theorem oracleAmm_writeback_byte {sM sC settlePre tQuote : SvmState} {inv : CpiInvocation}
    {resolved : List CpiAccountInfo} {info0 : CpiAccountInfo}
    {m1 m2 : CpiAccountMeta} {sg0 : Bool} {slot5 : Ptr} {sz5 : Nat}
    {proposedMem : Ptr → UInt8}
    (hBackW : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → settlePre.mem x = sC.mem x)
    (hMemC : ∀ a : Ptr, sC.mem a =
      if cpiAddrWritable sM.mem proposedMem inv a (cpiModeOf sM inv) then proposedMem a else sM.mem a)
    (hPropEq : proposedMem = fun x =>
      if oracleAmmWriteAllowed sM.mem inv x then commitCpiCalleeWritable sM.mem inv tQuote x
      else sM.mem x)
    (hInfoMem : info0 ∈ inv.infos)
    (hInfoD : info0.dataPtr = AccountView.dataPtr slot5)
    (hInfoL : info0.lamportsPtr = slot5 + ABI.accLamportsOffset)
    (hInfoLen : info0.dataLen = UInt64.ofNat sz5)
    (hAllows : cpiMetaAllowsWrite sM.mem inv info0 = true)
    (hOwnInfo : memEq32 sM.mem info0.ownerPtr inv.progKeyPtr = true)
    (hRes : resolveCpiInfos sM.mem inv = some resolved)
    (hResLen : resolved.length = 3)
    (hRes0 : resolved[0]'(by omega) = info0)
    (hNd0 : ((cpiCalleeAccSpecs sM.mem inv)[0]'(by rw [cpiCalleeAccSpecs_length hRes]
                                                   omega)).isDup = false)
    (hMetas3 : decodeCpiMetas sM.mem inv.metasPtr inv.metasLen.toNat =
      [{ pubkeyPtr := info0.keyPtr, isWritable := true, isSigner := sg0 }, m1, m2])
    (hW1 : m1.isWritable = false) (hW2 : m2.isWritable = false)
    (hSz32 : 32 ≤ sz5) (hLen5Max : sz5 ≤ MAX_ACCOUNT_DATA_LEN.toNat)
    (h5NW : slot5.toNat + 88 + sz5 < 2 ^ 64) (h5Abv : STACK_MEM_HI.toNat ≤ slot5.toNat)
    {off : UInt64} (hOff : off.toNat < 32) :
    settlePre.readU8 (AccountView.dataPtr slot5 + off) =
      tQuote.readU8 (AccountView.dataPtr (ACC_MEM_LO + 8) + off) := by
  have hD5Nat : (AccountView.dataPtr slot5).toNat = slot5.toNat + 88 := by
    unfold AccountView.dataPtr
    rw [u64_add_toNat_noWrap (by simp only [ABI.accDataOffset, UInt64.reduceToNat]
                                 omega)]
    rfl
  have hAddNat : (AccountView.dataPtr slot5 + off).toNat = (AccountView.dataPtr slot5).toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  have hMLt := MAX_ACCOUNT_DATA_LEN.toNat_lt
  have hDL : info0.dataLen.toNat = sz5 := by
    rw [hInfoLen, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hLenMaxU : info0.dataLen ≤ MAX_ACCOUNT_DATA_LEN := UInt64.le_iff_toNat_le.mpr (by omega)
  have hNWLen : info0.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 := by
    have h2 : MAX_ACCOUNT_DATA_LEN.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 := by decide
    omega
  have hIn : (AccountView.dataPtr slot5 + off) - info0.dataPtr < info0.dataLen := by
    rw [hInfoD, UInt64.add_comm, UInt64.add_sub_cancel]
    exact UInt64.lt_iff_toNat_lt.mpr (by omega)
  have hDir := cpiAddrWritable_of_owned_data sM.mem proposedMem inv info0
    (AccountView.dataPtr slot5 + off) hInfoMem hAllows hOwnInfo hNWLen hLenMaxU hIn
  have hMod := cpiAddrWritable_mono_mode sM.mem proposedMem inv
    (AccountView.dataPtr slot5 + off) (cpiModeOf sM inv) hDir
  have hAllowOff : oracleAmmWriteAllowed sM.mem inv (AccountView.dataPtr slot5 + off) = true :=
    List.any_eq_true.mpr ⟨info0, hInfoMem, by
      simp only [hAllows, hOwnInfo, Bool.true_and, decide_eq_true_eq, inSpanNat, hInfoD, hAddNat]
      omega⟩
  have hLamNat : info0.lamportsPtr.toNat = slot5.toNat + 72 := by
    rw [hInfoL, u64_add_toNat_noWrap (by simp only [ABI.accLamportsOffset, UInt64.reduceToNat]
                                         omega)]
    rfl
  have hCom := commitCpiCalleeWritable_data_byte sM.mem inv tQuote hRes (i := 0) (by omega) off.toNat
    hNd0 (hRes0 ▸ hAllows) (hRes0 ▸ hOwnInfo)
    (by rw [hRes0, hInfoD]
        omega)
    (by rw [hRes0]
        omega)
    (by rw [hRes0, hInfoD, UInt64.ofNat_toNat]
        intro hin
        have h1 : _ < info0.lamportsPtr.toNat + 8 := hin.2
        omega)
    (by intro j hj hPos hNdJ hWJ
        exfalso
        have hEq0 := cpiMeta_allowsWrite_eq_m0 hMetas3 hW1 hW2 hWJ
        have hSame : cpiInfoKey sM.mem (resolved[0]'(by omega)) =
            cpiInfoKey sM.mem (resolved[j]'hj) := by
          rw [hRes0]
          exact ((memEq32_iff_memReadPubkey ..).mp hEq0).symm
        cases (cpiCalleeAccSpecs_dup_canonical hRes (by omega) hPos hj hSame
          (fun k hk => by omega)).2.2.1.symm.trans hNdJ)
  rw [hRes0, hInfoD, UInt64.ofNat_toNat, accPtr_zero_eq] at hCom
  change settlePre.mem _ = tQuote.mem _
  rw [hBackW (AccountView.dataPtr slot5 + off) (by omega), hMemC _, hMod, hPropEq]
  simp only [hAllowOff, ↓reduceIte]
  exact hCom

#print axioms cpiMeta0_resolved
#print axioms cpiMeta_allowsWrite_eq_m0
#print axioms oracleAmm_ctxBind
#print axioms oracleAmm_writeback_byte

end Percolator.Verify.AbstractVaultLpOracleAmmMarshal

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLpOracleAmmMarshal."
