import Percolator.Verify.AbstractAuthenticCorePoolFrame
import LeanSVM.Verify.PeelFrameAuto
import LeanSVM.Verify.TypedStruct

/-!
Helper lemmas for compiled Core pool handlers on any `ValidSerializedInput cs ACC_MEM_LO specs 9`:
`Core.dispatch` routing, `VaultTransferAccs.unpack` elimination, slot-0/slot-1 geometry,
three-write readback preservation, and common header peeling.
-/
namespace Percolator.Verify.AbstractAuthenticCorePoolHelpers

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep LeanSVM.Verify.SymExec
open LeanSVM.Verify.PeelFrameAuto Percolator Percolator.Core Percolator.Core.VaultOps
open Percolator.Verify.AbstractAuthenticCorePoolFrame

/-- Route `Core.dispatch` on a 9-byte `ValidSerializedInput` to the matching pool handler. -/
theorem dispatch_pool_op {cs cs' : SvmState} {specs : List SerializedAccSpec}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs 9) (hRun : Core.dispatch ACC_MEM_LO cs = .ok () cs') :
    (cs.mem (afterAccsPtr ACC_MEM_LO specs + 8) = IxOp.depositInsurance →
      handleDepositInsurance ACC_MEM_LO cs = .ok () cs') ∧
    (cs.mem (afterAccsPtr ACC_MEM_LO specs + 8) = IxOp.depositBuffer →
      handleDepositBuffer ACC_MEM_LO cs = .ok () cs') ∧
    (cs.mem (afterAccsPtr ACC_MEM_LO specs + 8) = IxOp.withdrawInsurance →
      handleWithdrawInsurance ACC_MEM_LO cs = .ok () cs') ∧
    (cs.mem (afterAccsPtr ACC_MEM_LO specs + 8) = IxOp.withdrawBuffer →
      handleWithdrawBuffer ACC_MEM_LO cs = .ok () cs') := by
  unfold Core.dispatch at hRun
  svm_symexec hRun
  cases hv.parseIxOnly_valid.symm.trans hparse
  simp only [u64_add_0] at hRun
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  all_goals
    rw [show cs.readU8 (afterAccsPtr ACC_MEM_LO specs + 8) = _ from h] at hRun
    simpa +decide using hRun

/-- Eliminate `VaultTransferAccs.unpack` on any `ValidSerializedInput`. -/
theorem unpack7_valid {cs s' : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) {r}
    (h : VaultTransferAccs.unpack ACC_MEM_LO cs = .ok r s') :
    s' = cs ∧ ∃ _ : 7 ≤ specs.length,
      r = (accPtr ACC_MEM_LO specs 0, accPtr ACC_MEM_LO specs 1, accPtr ACC_MEM_LO specs 2,
        accPtr ACC_MEM_LO specs 3, accPtr ACC_MEM_LO specs 4, accPtr ACC_MEM_LO specs 5,
        accPtr ACC_MEM_LO specs 6, ⟨afterAccsPtr ACC_MEM_LO specs + 8, ixLen⟩,
        afterAccsPtr ACC_MEM_LO specs + 8 + ixLen) ∧
      ∀ k : Fin 7, (specs[k.val]'(by omega)).isDup = false := by
  obtain ⟨⟨a0, a1, a2, a3, a4, a5, a6, ix, pid⟩, s1, hp, hrest⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, hLen, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hNd⟩ := hv.parseStrict7_ok hp
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hrest
  exact ⟨rfl, hLen, rfl, by simpa [Fin.forall_fin_succ] using hNd⟩

theorem w64_ne {s : SvmState} {p v x : UInt64} (hNW : p.toNat + 8 ≤ 2 ^ 64)
    (hOut : x.toNat < p.toNat ∨ p.toNat + 8 ≤ x.toNat) : (s.writeU64 p v).mem x = s.mem x :=
  mem_writeU64_outside_span s p x v hNW fun ⟨h1, h2⟩ => hOut.elim (Nat.not_le_of_lt · h1) (Nat.not_lt_of_le · h2)

private theorem w64_disj {s : SvmState} {p v q : UInt64} (hp : p.toNat + 8 ≤ 2 ^ 64)
    (hq : q.toNat + 8 ≤ 2 ^ 64) (hD : p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) :
    (s.writeU64 p v).readU64 q = s.readU64 q :=
  readU64_writeU64_disjoint_span s p q v hp hq hD

private theorem data_off {cs : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) {k : Nat} (hk : k < specs.length)
    (hnd : (specs[k]'hk).isDup = false) {o : UInt64} (ho : o.toNat ≤ (specs[k]'hk).dataLen.toNat) :
    (AccountView.dataPtr (accPtr ACC_MEM_LO specs k) + o).toNat = (accPtr ACC_MEM_LO specs k).toNat + 88 + o.toNat ∧
    88 + (specs[k]'hk).dataLen.toNat ≤ (specs[k]'hk).stride.toNat ∧
    (accPtr ACC_MEM_LO specs k).toNat + (specs[k]'hk).stride.toNat < 2 ^ 64 := by
  have hb := nonDup_slot_bounds hv hk hnd
  dsimp only at hb
  rw [hb.2.2.1] at hb
  have hD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs k) (by omega)
  exact ⟨by rw [u64_add_toNat_noWrap (by omega), hD], by omega, hb.2.2.2.2.2⟩

private theorem slot01_geom {cs : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) (hLen : 7 ≤ specs.length) :
    (accPtr ACC_MEM_LO specs 0).toNat + (specs[0]'(by omega)).stride.toNat ≤ (accPtr ACC_MEM_LO specs 1).toNat ∨
    (accPtr ACC_MEM_LO specs 1).toNat + (specs[1]'(by omega)).stride.toNat ≤ (accPtr ACC_MEM_LO specs 0).toNat :=
  slot_disj_other hv (by omega) (by omega) (by decide)

/-- Lift byte equality across slot 1 to `readU64` at `off` and `status` byte readback. -/
theorem slot1_read_eq {cs s1 s2 : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) (hLen : 7 ≤ specs.length)
    (hNd1 : (specs[1]'(by omega)).isDup = false)
    (hEq : ∀ x : Ptr, inSpanNat (accPtr ACC_MEM_LO specs 1) (specs[1]'(by omega)).stride.toNat x → s2.mem x = s1.mem x)
    {off : UInt64} (hOff : off.toNat + 8 ≤ (specs[1]'(by omega)).dataLen.toNat) :
    let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
    s2.readU64 (mData + off) = s1.readU64 (mData + off) ∧
    s2.mem (mData + MktOff.status) = s1.mem (mData + MktOff.status) := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h4 : MktOff.status.toNat = 4 := rfl
  have hMO := data_off hv (k := 1) (by omega) hNd1 (o := off) (by omega)
  have hMS := data_off hv (k := 1) (by omega) hNd1 (o := MktOff.status) (by omega)
  exact ⟨readU64_eq_of_memEqRange (by omega) fun x ⟨hx1, hx2⟩ => hEq x ⟨by omega, by omega⟩,
    hEq _ ⟨by omega, by omega⟩⟩

/-- Three sequential `writeU64`s (market field, dex pool total, dex vaultBalance) preserve
    `insFronted`, `status`, and all non-market `dataLen` words. -/
theorem trio_write_reads {cs t : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) (hLen : 7 ≤ specs.length)
    (hNd0 : (specs[0]'(by omega)).isDup = false) (hNd1 : (specs[1]'(by omega)).isDup = false)
    (hSz0 : DexOff.size.toNat ≤ (specs[0]'(by omega)).dataLen.toNat)
    (hSz1 : MktOff.size.toNat ≤ (specs[1]'(by omega)).dataLen.toNat)
    {mOff dOff vM vD vV : UInt64} (hmB : mOff.toNat + 8 ≤ MktOff.size.toNat)
    (hmF : mOff.toNat + 8 ≤ MktOff.insFronted.toNat ∨ MktOff.insFronted.toNat + 8 ≤ mOff.toNat)
    (hmS : 5 ≤ mOff.toNat) (hdB : dOff.toNat + 8 ≤ DexOff.size.toNat) :
    let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
    let dData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)
    let s3 := ((t.writeU64 (mData + mOff) vM).writeU64 (dData + dOff) vD).writeU64 (dData + DexOff.vaultBalance) vV
    s3.readU64 (mData + mOff) = vM ∧
    s3.readU64 (mData + MktOff.insFronted) = t.readU64 (mData + MktOff.insFronted) ∧
    s3.mem (mData + MktOff.status) = t.mem (mData + MktOff.status) ∧
    ∀ k : Fin 7, k.val ≠ 1 → (specs[k.val]'(by omega)).isDup = false →
      s3.readU64 (accPtr ACC_MEM_LO specs k.val + ABI.accDataLenOffset) =
        t.readU64 (accPtr ACC_MEM_LO specs k.val + ABI.accDataLenOffset) := by
  have hD := slot01_geom hv hLen
  have h4 : MktOff.status.toNat = 4 := rfl
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have hVbB : DexOff.vaultBalance.toNat + 8 ≤ DexOff.size.toNat := by decide
  have hIFB : MktOff.insFronted.toNat + 8 ≤ MktOff.size.toNat := by decide
  have hMO := data_off hv (k := 1) (by omega) hNd1 (o := mOff) (by omega)
  have hMF := data_off hv (k := 1) (by omega) hNd1 (o := MktOff.insFronted) (by omega)
  have hMS := data_off hv (k := 1) (by omega) hNd1 (o := MktOff.status) (by omega)
  have hDO := data_off hv (k := 0) (by omega) hNd0 (o := dOff) (by omega)
  have hDV := data_off hv (k := 0) (by omega) hNd0 (o := DexOff.vaultBalance) (by omega)
  refine ⟨?_, ?_, ?_, fun k hk hNdk => ?_⟩
  · iterate 2 rw [w64_disj (by omega) (by omega) (by omega)]
    exact readU64_writeU64_same' ..
  · iterate 3 rw [w64_disj (by omega) (by omega) (by omega)]
  · rw [w64_ne (by omega) (by omega), w64_ne (by omega) (by omega), w64_ne (by omega) (by omega)]
  · have hbk := nonDup_slot_bounds hv (k := k.val) (by omega) hNdk
    have hK80 : (accPtr ACC_MEM_LO specs k.val + ABI.accDataLenOffset).toNat =
        (accPtr ACC_MEM_LO specs k.val).toNat + 80 := u64_add_toNat_noWrap (by omega)
    have hD1 := slot_disj_other hv (i := 1) (j := k.val) (by omega) (by omega) hk.symm
    have hE0 : k.val = 0 → (accPtr ACC_MEM_LO specs k.val).toNat = (accPtr ACC_MEM_LO specs 0).toNat := (· ▸ rfl)
    have hD0 := fun h : 0 ≠ k.val => slot_disj_other hv (i := 0) (j := k.val) (by omega) (by omega) h
    iterate 3 rw [w64_disj (by omega) (by omega) (by omega)]

/-- Peel the common prefix of all four Core pool handlers. -/
theorem peel_common_header {cs cs' : SvmState} {specs : List SerializedAccSpec} {f : Unit → SolanaM Unit}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs 9) (hLen : 7 ≤ specs.length)
    (hNd0 : (specs[0]'(by omega)).isDup = false) (hNd1 : (specs[1]'(by omega)).isDup = false)
    (hRun : (SolanaM.require ((9 : UInt64) >= 9) Err.invalidInstructionData >>= fun _ =>
      AccountView.requireSigner (accPtr ACC_MEM_LO specs 2) >>= fun _ =>
      AccountView.requireWritable (accPtr ACC_MEM_LO specs 0) >>= fun _ =>
      AccountView.requireWritable (accPtr ACC_MEM_LO specs 1) >>= fun _ =>
      AccountView.requireWritable (accPtr ACC_MEM_LO specs 3) >>= fun _ =>
      AccountView.requireWritable (accPtr ACC_MEM_LO specs 5) >>= fun _ =>
      checkOwnedMagic (accPtr ACC_MEM_LO specs 0) (afterAccsPtr ACC_MEM_LO specs + 8 + 9)
        Dex.size MAGIC_DEX PErr.invalidMagic >>= fun _ =>
      checkOwnedMagic (accPtr ACC_MEM_LO specs 1) (afterAccsPtr ACC_MEM_LO specs + 8 + 9)
        Market.size MAGIC_MARKET PErr.invalidMagic >>= fun _ =>
      requireKeyEq (AccountView.keyPtr (accPtr ACC_MEM_LO specs 0))
        (Market.ptr_dex (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))) PErr.dexMismatch >>= f) cs = .ok () cs') :
    (specs[1]'(by omega)).isWritable ≠ 0 ∧
    (specs[1]'(by omega)).owner = readPubkey cs (afterAccsPtr ACC_MEM_LO specs + 8 + 9) ∧
    DexOff.size.toNat ≤ (specs[0]'(by omega)).dataLen.toNat ∧
    MktOff.size.toNat ≤ (specs[1]'(by omega)).dataLen.toNat ∧
    f () cs = .ok () cs' := by
  svm_peel_ext_all hRun
  rename_i hW _ _ hM0 hM1
  have hS0 := hv.slotsValid 0 (by omega)
  have hS1 := hv.slotsValid 1 (by omega)
  simp only [ValidAccSlot, hNd0, hNd1, Bool.false_eq_true, ↓reduceIte] at hS0 hS1
  exact ⟨fun hz => hW (hS1.2.2.1.trans hz), hS1.2.2.2.2.2.1.symm.trans hM1.1,
    Nat.le_of_eq (congrArg UInt64.toNat (hM0.2.1.symm.trans hS0.2.2.2.2.2.2.2.1)),
    Nat.le_of_eq (congrArg UInt64.toNat (hM1.2.1.symm.trans hS1.2.2.2.2.2.2.2.1)), hRun⟩


end Percolator.Verify.AbstractAuthenticCorePoolHelpers

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractAuthenticCorePoolHelpers."
