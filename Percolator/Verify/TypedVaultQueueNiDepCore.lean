import Percolator.Verify.TypedVaultQueueNiDepHdrGeom
import LeanSVM.Verify.Hygiene

/-! # Generic `CoreDepositInputs` Construction for Marshaled 7-Account CPI -/

namespace Percolator.Verify.TypedVaultQueueNiDepCore

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator PercolatorVault Percolator.Verify.TypedCoreCpiDischarge
open Percolator.Verify.TypedVaultDepositNoDilution
open Percolator.Verify.TypedVaultQueueNiDepHdrGeom

theorem deposit_core_inputs {s u cs : SvmState} {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    {perc dex pfl dep tok mint dv tp : AccountView} {amount : UInt64}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hWins : ∀ a ∈ [dex, pfl, dep, tok, mint, dv, tp], AccWindow a)
    (hNodup : ([dex, pfl, dep, tok, mint, dv, tp].map (accKey s)).Nodup)
    (hDexLen : s.readU64 (dex + ABI.accDataLenOffset) = Dex.size)
    (hPflLen : s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size)
    (hTokLen : s.readU64 (tok + ABI.accDataLenOffset) = 165)
    (hMintLen : s.readU64 (mint + ABI.accDataLenOffset) = 82)
    (hDvLen : s.readU64 (dv + ABI.accDataLenOffset) = 165)
    (hTpId : accKey s tp = splTokenProgId)
    (wire : CpiInvokeSpec s u call perc ix
      [(dex, 1, 0), (pfl, 1, 0), (dep, 0, 1), (tok, 1, 0), (mint, 0, 0), (dv, 1, 0), (tp, 0, 0)]
      [dex, pfl, dep, tok, mint, dv, tp])
    (hIx9 : ix.len = 9) (hPriv : cpiPrivilegesValid u.mem (call.inv u) = true)
    (hBytes : memReadBytes u.mem (call.inv u).dataPtr 9 =
      [IxOp.depositCollateral] ++ u64ToLeBytes amount)
    (hM : marshalCpiCalleeState (accKey s perc) u.mem (call.inv u) = some cs) :
    ∃ I : CoreDepositInputs cs,
      I.pfl = accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1 ∧
      cs.readU64 (I.ix.ptr + 1) = amount := by
  have hv := marshalCpiCalleeState_valid_input hM
  have hFields := marshalCpiCalleeState_fields hM
  have hMeta := cpi7_valid_slot_meta wire hHi hWins hNodup hPriv hM
  obtain ⟨hSLen, _, hSp, hStr, hSD, hStr88⟩ := cpi7_slot_str_disj hHi hWins hNodup hM wire
  have hIxLen : (call.inv u).dataLen = 9 := wire.dataLen.trans hIx9
  obtain ⟨hPix, hUnp, _⟩ := valid7_parse_and_unpack hv hSLen (fun k => (hMeta.1 k).2)
  obtain ⟨hOp, hAmt⟩ := cpi7_ix_read wire hIxLen hBytes hM
  have hStr0 := hStr 0 (by decide) dex Dex.size rfl hDexLen
  have hStr1 := hStr 1 (by decide) pfl PflOff.size rfl hPflLen
  have hStr3 := hStr 3 (by decide) tok 165 rfl hTokLen
  have hStr4 := hStr 4 (by decide) mint 82 rfl hMintLen
  have hStr5 := hStr 5 (by decide) dv 165 rfl hDvLen
  have hM0 := hSp 0 (by decide) Dex.size hStr0
  have hM1 := hSp 1 (by decide) PflOff.size hStr1
  have hM2 := hSp 2 (by decide) 0 (by simpa using hStr88 2 (by decide))
  have hM3 := hSp 3 (by decide) 165 hStr3
  have hM4 := hSp 4 (by decide) 82 hStr4
  have hM5 := hSp 5 (by decide) 165 hStr5
  have hM6 := hSp 6 (by decide) 0 (by simpa using hStr88 6 (by decide))
  have hLo (k : Nat) (hk : k < 7) :
      ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k).toNat := by
    have h1 := hv.accPtr_toNat (k := k) (by omega)
    omega
  have hPadEnd (k : Nat) (hk : k < 7)
      (hL : cs.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k +
        ABI.accDataLenOffset) = 165) :
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k).toNat + 88 +
        (cs.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k +
          ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64 := by
    have hSl := hv.slotsValid k (by omega)
    rw [ValidAccSlot, (hMeta.1 ⟨k, hk⟩).2] at hSl
    have hSL : ((cpiCalleeAccSpecs u.mem (call.inv u))[k]'(by omega)).dataLen = 165 :=
      hSl.2.2.2.2.2.2.2.1.symm.trans hL
    have hP := hv.accPtr_toNat (k := k) (by omega)
    have hLe := hv.noWrap
    have hOff : accOffsetNat (cpiCalleeAccSpecs u.mem (call.inv u)) k +
        ((cpiCalleeAccSpecs u.mem (call.inv u))[k]'(by omega)).stride.toNat ≤
        totalAccsBytes (cpiCalleeAccSpecs u.mem (call.inv u)) :=
      accOffsetNat_add_stride_le_total (by omega)
    have hSt : ((cpiCalleeAccSpecs u.mem (call.inv u))[k]'(by omega)).stride.toNat = 10504 := by
      unfold SerializedAccSpec.stride
      rw [(hMeta.1 ⟨k, hk⟩).2, hSL]
      decide
    rw [hL]
    have h165 : (165 : UInt64).toNat = 165 := rfl
    omega
  have hD01 := hSD (by decide : 0 < 7) (by decide : 1 < 7) (by decide) hStr0 hStr1
  have hD13 := hSD (by decide : 1 < 7) (by decide : 3 < 7) (by decide) hStr1 hStr3
  have hD15 := hSD (by decide : 1 < 7) (by decide : 5 < 7) (by decide) hStr1 hStr5
  have hD35 := hSD (by decide : 3 < 7) (by decide : 5 < 7) (by decide) hStr3 hStr5
  have h224 : (88 + Dex.size).toNat = 224 := rfl
  have h1064 : (88 + PflOff.size).toNat = 1064 := rfl
  have h253 : (88 + (165 : UInt64)).toNat = 253 := rfl
  have h165 : (165 : UInt64).toNat = 165 := rfl
  have h82 : (82 : UInt64).toNat = 82 := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hDexS : Dex.size.toNat = 136 := rfl
  have hPflS : PflOff.size.toNat = 976 := rfl
  have hDP0 : (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 0)).toNat =
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 0).toNat + 88 :=
    u64_add_toNat_noWrap (by have := hM0.2
                             omega)
  have hDP1 : (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1)).toNat =
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1).toNat + 88 :=
    u64_add_toNat_noWrap (by have := hM1.2
                             omega)
  refine ⟨{
    dex := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 0
    pfl := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1
    owner := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 2
    token := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 3
    mint := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 4
    vault := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 5
    tokProg := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 6
    ix := ⟨afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) + 8, (call.inv u).dataLen⟩
    pid := afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) + 8 + (call.inv u).dataLen
    n := 7
    first := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 0
    parseIx := hPix
    opcode := by simpa only [u64_add_0] using hOp
    unpack := hUnp
    room := by unfold MathSpecs.StackRoom
               rw [hFields.2.2.1]
               decide
    transfer := {
      tokenLo := hLo 6 (by decide)
      tokenEnd := by have := hM6.2
                     omega
      tokenId := hMeta.2.1.2.2.2.2.2.2.trans hTpId
      srcLo := hLo 3 (by decide)
      srcEnd := hPadEnd 3 (by decide) (hMeta.2.2.2.1.2.2.1.trans hTokLen)
      dstLo := hLo 5 (by decide)
      dstEnd := hPadEnd 5 (by decide) (hMeta.2.2.2.1.2.2.2.2.trans hDvLen)
      mintLo := hLo 4 (by decide)
      mintEnd := by have := hM4.2
                    omega
      authorityLo := hLo 2 (by decide)
      authorityEnd := by have := hM2.2
                         omega
      samePtr := fun hEq => by
        have hnd := hNodup
        simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
        exact absurd (hMeta.2.1.2.2.2.1.symm.trans (hEq.trans hMeta.2.1.2.2.2.2.2.1))
          hnd.2.2.2.1.2.1
    }
    tokenDisj := fun _ => hD35
    valid := ⟨by have := hM1.1
                 omega, by have := hM1.2
                           omega⟩
    dexValid := ⟨by have := hM0.1
                    omega, by have := hM0.2
                              omega⟩
    disj := by
      unfold spansDisjoint at hD01 ⊢
      rw [h224, h1064] at hD01
      omega
    above := by rw [hFields.2.2.1]
                have := hM1.1
                omega
    avoid := fun x hx hTw => by
      unfold inSpan at hx
      have h1Lo := hLo 1 (by decide)
      unfold spansDisjoint at hD13 hD15
      rw [h1064, h253] at hD13 hD15
      rcases transferWrites_subset (by have := hM3.2
                                       omega) (by have := hM5.2
                                                  omega) hTw with hLow | h3 | h5
      · omega
      · omega
      · omega
  }, rfl, hAmt⟩

end Percolator.Verify.TypedVaultQueueNiDepCore

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueNiDepCore."
