import Percolator.Verify.AbstractCoreCpiCollateral
import Percolator.Verify.AbstractVaultCpiPremises

/-! Compiled `Core.dispatch` runs `WithdrawCollateral` on the marshalled vault CPI input. -/

namespace Percolator.Verify.AbstractVaultCpiDischarge

open LeanSVM
open LeanSVM.Verify LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator.Verify.AbstractVaultWithdrawCpi
open Percolator.Verify.AbstractCoreCpiDischarge

theorem cpi7_vault_dispatch {s u : SvmState}
    {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView} {amount : UInt64} {cs : SvmState}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (P : CoreVaultCpiPremises s percProg dex mkt pool destTok mint vault tokProg amount)
    (hIxLen : ix.len = 9)
    (wire : CpiInvokeSpec s u call percProg ix
      [(dex, 1, 0), (mkt, 1, 0), (pool, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vault, 1, 0), (tokProg, 0, 0)]
      [dex, mkt, pool, destTok, mint, vault, tokProg])
    (hBytes : memReadBytes u.mem (call.inv u).dataPtr 9 = [IxOp.withdrawCollateral] ++ u64ToLeBytes amount)
    (hPriv : cpiPrivilegesValid u.mem (call.inv u) = true)
    (hM : marshalCpiCalleeState (accKey s percProg) u.mem (call.inv u) = some cs)
    (hSpl : CoreSplFacts cs
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 0)
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 6)
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 5)
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 4)
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 3) amount) :
    ∃ cs', Core.dispatch ACC_MEM_LO cs = .ok () cs' ∧
      cs'.readU64 (AccountView.dataPtr
        (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1) + PflOff.capital) =
        cs.readU64 (AccountView.dataPtr
          (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1) + PflOff.capital) - amount ∧
      splBalance cs' (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 5) =
        splBalance cs (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 5) - amount ∧
      splBalance cs' (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 3) =
        splBalance cs (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 3) + amount ∧
      GateWords cs'.readU64 (AccountView.dataPtr
        (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1)) ∧
      (cs.cpiBaselineMem.isSome = true → cs'.cpiBaselineMem = some cs'.mem) ∧
      (∀ k, k < 7 →
        let slot := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k
        cs'.readU64 (slot + ABI.accLamportsOffset) = cs.readU64 (slot + ABI.accLamportsOffset) ∧
        cs'.readU64 (slot + ABI.accDataLenOffset) = cs.readU64 (slot + ABI.accDataLenOffset) ∧
        (∀ m : Nat, m < 32 → cs'.mem (slot + ABI.accOwnerOffset + UInt64.ofNat m) =
          cs.mem (slot + ABI.accOwnerOffset + UInt64.ofNat m))) := by
  let inv := call.inv u
  let specs := cpiCalleeAccSpecs u.mem inv
  let c0 := accPtr ACC_MEM_LO specs 0
  let c1 := accPtr ACC_MEM_LO specs 1
  let c3 := accPtr ACC_MEM_LO specs 3
  let c5 := accPtr ACC_MEM_LO specs 5
  have hWins : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], AccWindow a := fun a ha =>
    AccWindow.of_inAccMem88 (P.mems a ha)
  have hv := marshalCpiCalleeState_valid_input hM
  obtain ⟨hSLen, hIAll, hSlotSpan, hSlotStr, hDisjSlot, hStr88⟩ :=
    cpi7_slot_str_disj hHi hWins P.nodup hM wire
  obtain ⟨hND, hKeys, hOwns, hLens, hW0, hW1, _, _, hSg2, _, _, _⟩ :=
    cpi7_valid_slot_meta wire hHi hWins P.nodup hPriv hM
  obtain ⟨hPix, _, hUnp⟩ := valid7_parse_and_unpack hv hSLen (fun k => (hND k).2)
  have hInvLen : (call.inv u).dataLen = 9 := wire.dataLen.trans hIxLen
  rw [hInvLen] at hPix hUnp
  obtain ⟨hOp, hAmt⟩ := cpi7_ix_read wire hInvLen hBytes hM
  have hFields := marshalCpiCalleeState_fields hM
  obtain ⟨_, dx32, dx64, _⟩ := cpi7_slot_reads hHi P.mems P.nodup P.lens wire hM 0 (by decide) rfl hIAll.1 P.dexLen
  obtain ⟨pf8, pf32, pf64, pfPk⟩ :=
    cpi7_slot_reads hHi P.mems P.nodup P.lens wire hM 1 (by decide) rfl hIAll.2.1 P.mktLen
  have hPidEq : readPubkey cs (afterAccsPtr ACC_MEM_LO specs + 8 + 9) = accKey s percProg := by
    have h := marshalCpiCalleeState_progId hM
    rwa [wire.dataLen, hIxLen] at h
  have hS0 := hSlotStr 0 (by decide) dex DexOff.size rfl P.dexLen
  have hS1 := hSlotStr 1 (by decide) mkt PflOff.size rfl P.mktLen
  have hS3 := hSlotStr 3 (by decide) destTok 165 rfl P.destSz
  have hS4 := hSlotStr 4 (by decide) mint 82 rfl P.mintSz
  have hS5 := hSlotStr 5 (by decide) vault 165 rfl P.vaultSz
  have hSp1 : inAccMem c1 (88 + PflOff.size.toNat) := hSlotSpan 1 (by decide) PflOff.size hS1
  have hH : CoreCollateralHyps cs ACC_MEM_LO c0 c1 (accPtr ACC_MEM_LO specs 2) c3 (accPtr ACC_MEM_LO specs 4)
      c5 (accPtr ACC_MEM_LO specs 6) (accPtr ACC_MEM_LO specs 7) 0
      ⟨afterAccsPtr ACC_MEM_LO specs + 8, 9⟩ (afterAccsPtr ACC_MEM_LO specs + 8 + 9) amount :=
    { spl := hSpl, parse := hUnp, pflSpan := hSp1
      disjDP := hDisjSlot (by decide) (by decide) (by decide) hS0 hS1
      disjPV := hDisjSlot (by decide) (by decide) (by decide) hS1 hS5
      disjPM := hDisjSlot (by decide) (by decide) (by decide) hS1 hS4
      disjPD := hDisjSlot (by decide) (by decide) (by decide) hS1 hS3
      disjPT := hDisjSlot (by decide) (by decide) (by decide) hS1
        (show 88 + (0 : UInt64).toNat ≤ _ from hStr88 6 (by decide))
      ixLen := UInt64.le_refl 9, amtLoad := hAmt, amtPos := P.amtPos
      ownerSig := hSg2, dexWr := hW0, pflWr := hW1
      dexOwn := (hOwns.1.trans P.dexOwn).trans hPidEq.symm, dexLen := hLens.1.trans P.dexLen
      dexMagic := (dx32 DexOff.magic (by decide)).trans P.dexMagic
      pflOwn := (hOwns.2.1.trans P.mktOwn).trans hPidEq.symm, pflLen := hLens.2.1.trans P.mktLen
      pflMagic := (pf32 PflOff.magic (by decide)).trans P.mktMagic
      pflDex := (hKeys.1.trans P.mktDex).trans (pfPk PflOff.dex (by decide)).symm
      pflOwner := (hKeys.2.2.1.trans P.authEq).trans (pfPk PflOff.owner (by decide)).symm
      tokND := hSpl.tokNonDup, mintND := hSpl.mintNonDup, vaultND := hSpl.vaultNonDup
      tokId := hSpl.tokKey
      dexMint := hSpl.dexMint
      dexVault := hSpl.dexVault
      destNeVault := hSpl.destNeVault
      capGe := (pf64 PflOff.capital (by decide)).symm ▸ P.capGe
      noOvTot := by
        rw [pf64 PflOff.totalLockedMm (by decide), P.lockedZero]
        exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (UInt64.toNat_lt _)
      imOk := (pf64 PflOff.totalIm (by decide)).trans P.imZero ▸ Nat.zero_le _
      totCapGe := (dx64 DexOff.totalCapital (by decide)).symm ▸ P.totGe
      vBalGe := (dx64 DexOff.vaultBalance (by decide)).symm ▸ P.vBalGe
      room := ⟨hFields.2.2.1.symm ▸ (by decide : 529 ≤ STACK_MEM_HI.toNat), hFields.2.2.1.symm ▸ Nat.le_refl _⟩
      align := hFields.2.2.1.symm ▸ (by decide : STACK_MEM_HI.toNat % 8 = 0)
      baseOk := cpi7_baseline_ok wire hHi hWins P.nodup hPriv hM P.dexOwn P.mktOwn P.dexLen P.mktLen (by decide) }
  have hFlat : ∀ j : UInt64, j.toNat < 8 →
      cs.mem (Core.Kernels.legPtrAt (AccountView.dataPtr c1) j + LegOff.active) = 0 ∨
      cs.mem (Core.Kernels.legPtrAt (AccountView.dataPtr c1) j + LegOff.side) = SIDE_FLAT := fun j hj => by
    left
    have offFit : (144 + j * 104 : UInt64).toNat + 1 ≤ PflOff.size.toNat := by
      have : PflOff.size.toNat = 976 := rfl
      simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat]
      rw [Nat.mod_eq_of_lt (by omega : j.toNat * 104 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
      omega
    have eq1 : Core.Kernels.legPtrAt (AccountView.dataPtr c1) j + LegOff.active =
        AccountView.dataPtr c1 + (144 + j * 104) := by
      simp [Core.Kernels.legPtrAt, slotAddr, PortfolioHeader.size, Leg.size, LegOff.active, u64_add_assoc]
    rw [eq1, pf8 _ offFit]
    simpa only [UInt64.ofNat_toNat, u64_add_assoc] using P.flat ⟨j.toNat, hj⟩
  obtain ⟨cs', run, cap, _, _, vb, db, fr, bs⟩ := core_dispatch_withdrawCollateral_flat hPix hOp hH hFlat
  have mkL := cpi7_spec_len_le hv hSLen fun k => (hND k).2
  have hdr := cpi7_pool_hdr_keep hM hSLen (fun k => (hND k).2) hStr88
    (mkL 0 (by decide) DexOff.size (hLens.1.trans P.dexLen))
    (Nat.le_trans (by decide) (mkL 1 (by decide) PflOff.size (hLens.2.1.trans P.mktLen)))
    (mkL 3 (by decide) 165 (hLens.2.2.1.trans P.destSz))
    (mkL 5 (by decide) 165 (hLens.2.2.2.2.trans P.vaultSz))
    (mCashOff := PflOff.capital) (dTotOff := DexOff.totalCapital) (by decide) (by decide) fr
  have gate : GateWords cs'.readU64 (AccountView.dataPtr c1) := by
    change inAccMem c1 1064 at hSp1
    obtain ⟨dLo, dHi⟩ : inAccMem c0 224 := hSpl.dexSpan
    obtain ⟨vLo, vHi⟩ : inAccMem c5 253 := hSpl.vaultSpan
    obtain ⟨tLo, tHi⟩ : inAccMem c3 253 := hSpl.destSpan
    have ⟨pLo, pHi⟩ := hSp1
    have pDat := dataPtr_toNat_of_lt (a := c1) (by omega)
    have dDat := dataPtr_toNat_of_lt (a := c0) (by omega)
    have vDat := dataPtr_toNat_of_lt (a := c5) (by omega)
    have tDat := dataPtr_toNat_of_lt (a := c3) (by omega)
    have dp : spansDisjoint c0 224 c1 1064 := hH.disjDP
    have pv : spansDisjoint c1 1064 c5 253 := hH.disjPV
    have pd : spansDisjoint c1 1064 c3 253 := hH.disjPD
    have kept (off : UInt64) (h2 : off.toNat + 8 ≤ 976)
        (h1 : off.toNat + 8 ≤ PflOff.capital.toNat ∨ PflOff.capital.toNat + 8 ≤ off.toNat) :
        cs'.readU64 (AccountView.dataPtr c1 + off) = cs.readU64 (AccountView.dataPtr c1 + off) := by
      refine readU64_outside_writes fr
        (inAccMem_sub (show inAccMem (AccountView.dataPtr c1) 976 from ⟨by omega, by omega⟩) h2) fun x hx hw => ?_
      simp only [transferBalanceWrites, inSpan, PflOff.capital, DexOff.totalCapital, DexOff.vaultBalance,
        PortfolioHeader.capitalOff, Dex.totalCapitalOff, Dex.vaultBalanceOff,
        UInt64.toNat_add, UInt64.reduceToNat, pDat, dDat, vDat, tDat, spansDisjoint] at hx hw dp pv pd h1
      omega
    have lm := (kept PflOff.totalLockedMm (by decide) (by decide)).trans ((pf64 _ (by decide)).trans P.lockedZero)
    exact ⟨Or.inl ((kept _ (by decide) (by decide)).trans ((pf64 _ (by decide)).trans P.imZero)),
      by simpa only [lm, UInt64.toNat_zero, Nat.add_zero] using UInt64.toNat_lt _⟩
  exact ⟨cs', run, cap, vb, db, gate, bs, hdr⟩

end Percolator.Verify.AbstractVaultCpiDischarge

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultCpiDischarge."
