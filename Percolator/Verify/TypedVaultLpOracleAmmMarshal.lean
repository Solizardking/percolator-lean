import Percolator.Verify.TypedVaultLpOracleAmmHandler

/-!
Helper lemmas for Agave-marshaling `OracleAmmMatcher` CPI writeback: privilege/writeback
extraction, `ctxAcc`/`lpPfl` pubkey & span binding, and 32-byte response readback via
`commitCpiCalleeWritable_data_byte` (Issues #131, #150, Astra 6.3 P0 fix).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpOracleAmmMarshal

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.TradeAndLiqOps Percolator.OracleAmmMatcher
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedOpenOwnerScopedNi
open Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedVaultLpOracleAmmWire Percolator.Verify.TypedVaultLpOracleAmmFront
open Percolator.Verify.TypedVaultLpOracleAmmHandler

theorem memEq32_refl_local (mem : Ptr → UInt8) (p : Ptr) : memEq32 mem p p = true := by
  unfold memEq32
  simp only [beq_self_eq_true, Bool.and_self]

theorem cpiMeta0_allowsWrite {mem : Ptr → UInt8} {inv : CpiInvocation}
    {info0 : CpiAccountInfo} {restI : List CpiAccountInfo}
    {isSg0 : Bool} {restM : List CpiAccountMeta}
    (hPriv : cpiPrivilegesValid mem inv = true) (hSeeds : inv.seedsLen = 0)
    (hML : inv.metasLen = 3) (hMP : inv.metasPtr ≠ 0) (hInfos : inv.infos = info0 :: restI)
    (hMetas : decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat =
      { pubkeyPtr := info0.keyPtr, isWritable := true, isSigner := isSg0 } :: restM) :
    cpiMetaAllowsWrite mem inv info0 = true := by
  have hS0 : (inv.seedsLen > MAX_CPI_SIGNERS || (inv.seedsLen != 0 && inv.seedsPtr == 0)) = false := by
    rw [hSeeds]
    have hGt : decide ((0 : UInt64) > MAX_CPI_SIGNERS) = false := by decide
    simp only [hGt, bne_self_eq_false, Bool.false_and, Bool.or_self]
  have hMNe0 : (inv.metasLen == 0) = false := by
    rw [hML]
    decide
  have hML255 : (inv.metasLen > 255 || (inv.metasLen != 0 && inv.metasPtr == 0)) = false := by
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq,
      hMP, not_false_eq_true, or_true, and_true]
    rw [hML]
    decide
  have hOrigW : (cpiCallerPrivileges inv.callerSlotPrivileges mem info0).2 = true := by
    unfold cpiPrivilegesValid at hPriv
    simp only [hS0, hML255, hMNe0, Bool.false_eq_true, ↓reduceIte, hMetas, List.all_cons,
      Bool.and_eq_true] at hPriv
    have hFind : inv.infos.find? (fun info => memEq32 mem info.keyPtr info0.keyPtr) = some info0 := by
      rw [hInfos]
      simp only [List.find?, memEq32_refl_local]
    have hHead := hPriv.1
    rw [hFind] at hHead
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hHead
    exact hHead.1
  unfold cpiMetaAllowsWrite
  simp only [hOrigW, Bool.not_true, hMNe0, beq_false_of_ne hMP, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, hMetas, List.any_cons, Bool.true_and,
    memEq32_refl_local, Bool.true_or]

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
  cases specs with
  | nil =>
    unfold accPtr accOffsetNat
    rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0]
  | cons _ _ =>
    unfold accPtr accOffsetNat
    rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0]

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
  have hK0 : ((cpiCalleeAccSpecs sM.mem inv)[0]'(by omega)).key = k5 := by
    have hG := congrArg (fun l => l[0]?) hKeys
    simp only [List.getElem?_map,
      List.getElem?_eq_getElem (by omega : 0 < (cpiCalleeAccSpecs sM.mem inv).length),
      Option.map_some, List.getElem?_cons_zero, Option.some.injEq] at hG
    exact hG.trans hK5
  have hK2 : ((cpiCalleeAccSpecs sM.mem inv)[2]'(by omega)).key = k3 := by
    have hG := congrArg (fun l => l[2]?) hKeys
    simp only [List.getElem?_map,
      List.getElem?_eq_getElem (by omega : 2 < (cpiCalleeAccSpecs sM.mem inv).length),
      Option.map_some, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hG
    exact hG.trans hK3
  have hA0 := accPtr_zero_eq (cpiCalleeAccSpecs sM.mem inv)
  have hS0 := hvCs.slotsValid 0 (by omega)
  have hS2 := hvCs.slotsValid 2 (by omega)
  unfold ValidAccSlot at hS0 hS2
  simp only [hNd0', hNd2', Bool.false_eq_true, ↓reduceIte] at hS0 hS2
  refine ⟨by rw [hA0], by rw [hA0]
                          decide, hS0.2.2.2.2.1.trans hK0, hS2.2.2.2.2.1.trans hK2⟩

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
  have hBackEq : settlePre.mem (AccountView.dataPtr slot5 + off) = sC.mem (AccountView.dataPtr slot5 + off) :=
    hBackW _ (by omega)
  have hMLt := MAX_ACCOUNT_DATA_LEN.toNat_lt
  have hDL : info0.dataLen.toNat = sz5 := by
    rw [hInfoLen, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hLenMaxU : info0.dataLen ≤ MAX_ACCOUNT_DATA_LEN := UInt64.le_iff_toNat_le.mpr (by omega)
  have hNWLen : info0.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 := by
    have h2 : MAX_ACCOUNT_DATA_LEN.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 := by decide
    omega
  have hIn : (AccountView.dataPtr slot5 + off) - info0.dataPtr < info0.dataLen := by
    rw [hInfoD]
    have hSub : (AccountView.dataPtr slot5 + off) - AccountView.dataPtr slot5 = off := by
      apply UInt64.toNat_inj.mp
      rw [u64_sub_toNat_noWrap (by rw [hAddNat]
                                   omega), hAddNat]
      omega
    rw [hSub]
    exact UInt64.lt_iff_toNat_lt.mpr (by omega)
  have hDir := cpiAddrWritable_of_owned_data sM.mem proposedMem inv info0
    (AccountView.dataPtr slot5 + off) hInfoMem hAllows hOwnInfo hNWLen hLenMaxU hIn
  have hMod := cpiAddrWritable_mono_mode sM.mem proposedMem inv
    (AccountView.dataPtr slot5 + off) (cpiModeOf sM inv) hDir
  have hInSp : inSpanNat info0.dataPtr (info0.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat)
      (AccountView.dataPtr slot5 + off) := by
    unfold inSpanNat
    rw [hInfoD, hAddNat]
    omega
  have hAllowOff : oracleAmmWriteAllowed sM.mem inv (AccountView.dataPtr slot5 + off) = true := by
    unfold oracleAmmWriteAllowed
    rw [List.any_eq_true]
    exact ⟨info0, hInfoMem, by simp only [hAllows, hOwnInfo, decide_eq_true hInSp, Bool.and_self]⟩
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
    (by rw [hRes0]
        intro hin
        have h1 := hin.2
        have h8 : (info0.dataPtr + UInt64.ofNat off.toNat).toNat =
            (AccountView.dataPtr slot5).toNat + off.toNat := by
          rw [hInfoD, UInt64.ofNat_toNat, hAddNat]
        change _ < info0.lamportsPtr.toNat + 8 at h1
        omega)
    (by intro j hj hPos hNdJ hWJ
        exfalso
        have hEq0 := cpiMeta_allowsWrite_eq_m0 hMetas3 hW1 hW2 hWJ
        have hSame : cpiInfoKey sM.mem (resolved[0]'(by omega)) =
            cpiInfoKey sM.mem (resolved[j]'hj) := by
          rw [hRes0]
          exact ((memEq32_iff_readPubkey { SvmState.empty with mem := sM.mem }
            (resolved[j]'hj).keyPtr info0.keyPtr).mp hEq0).symm
        have hDup := (cpiCalleeAccSpecs_dup_canonical hRes (by omega) hPos hj hSame
          (fun k hk => by omega)).2.2.1
        rw [hDup] at hNdJ
        cases hNdJ)
  rw [hRes0, hInfoD, UInt64.ofNat_toNat, accPtr_zero_eq] at hCom
  change settlePre.mem _ = tQuote.mem _
  rw [hBackEq, hMemC _, hMod, hPropEq]
  simp only [hAllowOff, ↓reduceIte]
  exact hCom

#print axioms cpiMeta0_allowsWrite
#print axioms cpiMeta_allowsWrite_eq_m0
#print axioms oracleAmm_ctxBind
#print axioms oracleAmm_writeback_byte

end Percolator.Verify.TypedVaultLpOracleAmmMarshal

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpOracleAmmMarshal."
