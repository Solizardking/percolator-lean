import Percolator.Verify.TypedAuthenticPoolWitnessPre

/-!
Executes `depWrites witAccs 100 600` generically over an arbitrary `SvmState` satisfying the
pre-write stack, slot, and receipt field hypotheses, preserving `MemStackOr _ _ witPreWrite`
and all CPI configuration fields.
-/
namespace Percolator.Verify.TypedAuthenticPoolWitnessDepW

open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Input
open Percolator Percolator.InsuranceModule AccountView
open Percolator.Verify.TypedInsuranceSpecs Percolator.Verify.AbstractAuthenticModuleDepositStage
open Percolator.Verify.TypedAuthenticCorePoolFrame
open Percolator.Verify.TypedAuthenticPoolWitnessSetup
open Percolator.Verify.TypedAuthenticPoolWitnessMod
open Percolator.Verify.TypedAuthenticPoolWitnessPre
open SymExec FrameAuto

def SameCfg (s1 s2 : SvmState) : Prop :=
  s2.cpiBaselineMem = s1.cpiBaselineMem ∧ s2.txDataAllocated = s1.txDataAllocated ∧
  s2.cpiHandler = s1.cpiHandler ∧ s2.linkedCalleeProgs = s1.linkedCalleeProgs ∧
  s2.callerProgramId = s1.callerProgramId ∧ s2.callerSlotPrivileges = s1.callerSlotPrivileges

theorem sameCfg_trans {a b c : SvmState} (h1 : SameCfg a b) (h2 : SameCfg b c) : SameCfg a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
   h2.2.2.2.2.1.trans h1.2.2.2.2.1, h2.2.2.2.2.2.trans h1.2.2.2.2.2⟩

private theorem sameCfg_setSp (u : SvmState) (p : Ptr) : SameCfg u { u with stackSp := p } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem sameCfg_wr64 (u : SvmState) (a v : UInt64) : SameCfg u (u.writeU64 a v) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem mso_setSp (u : SvmState) (p : Ptr) : MemStackOr u { u with stackSp := p } witPreWrite :=
  fun _ _ => rfl

private theorem wr64_sp (u : SvmState) (a v : UInt64) : (u.writeU64 a v).stackSp = u.stackSp := rfl

theorem mso_trans {a b c : SvmState}
    (h1 : MemStackOr a b witPreWrite) (h2 : MemStackOr b c witPreWrite) :
    MemStackOr a c witPreWrite := fun x hx => (h2 x hx).trans (h1 x hx)

private theorem mso_stack (u : SvmState) (p v : UInt64) (h : p.toNat + 8 ≤ STACK_MEM_HI.toNat) :
    MemStackOr u (u.writeU64 p v) witPreWrite := fun x hx =>
  mem_writeU64_outside_span u p x v (by
    have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    omega) fun hin => hx (Or.inl (by
      unfold inSpan at hin
      have : (8 : UInt64).toNat = 8 := rfl
      omega))

private theorem mso_pool (u : SvmState) (v : UInt64) :
    MemStackOr u (u.writeU64 (dataPtr (witA 0) + InsPoolOff.totalShares) v) witPreWrite :=
  (WireAuto.CpiBufAuto.memStackOr_writeU64 (s := u) v (by decide)).weaken fun _ hx => Or.inl hx

private theorem mso_rec64 (u : SvmState) (off v : UInt64) (h : off.toNat + 8 ≤ 136) :
    MemStackOr u (u.writeU64 (dataPtr (witA 1) + off) v) witPreWrite :=
  (WireAuto.CpiBufAuto.memStackOr_writeU64 (s := u) v (by
    have : (dataPtr (witA 1)).toNat + 136 < 2 ^ 64 := by decide
    have : (dataPtr (witA 1) + off).toNat = (dataPtr (witA 1)).toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    omega)).weaken fun _ hx => Or.inr (by
      unfold inSpan at hx ⊢
      have : (dataPtr (witA 1)).toNat + 136 < 2 ^ 64 := by decide
      have : (dataPtr (witA 1) + off).toNat = (dataPtr (witA 1)).toNat + off.toNat :=
        u64_add_toNat_noWrap (by omega)
      have : (8 : UInt64).toNat = 8 := rfl
      have : (136 : UInt64).toNat = 136 := rfl
      omega)

private theorem mso_rec32 (u : SvmState) (off : UInt64) (v : UInt32) (h : off.toNat + 4 ≤ 136) :
    MemStackOr u (u.writeU32 (dataPtr (witA 1) + off) v) witPreWrite :=
  (WireAuto.CpiBufAuto.memStackOr_writeU32 (s := u) v (by
    have : (dataPtr (witA 1)).toNat + 136 < 2 ^ 64 := by decide
    have : (dataPtr (witA 1) + off).toNat = (dataPtr (witA 1)).toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    omega)).weaken fun _ hx => Or.inr (by
      unfold inSpan at hx ⊢
      have : (dataPtr (witA 1)).toNat + 136 < 2 ^ 64 := by decide
      have : (dataPtr (witA 1) + off).toNat = (dataPtr (witA 1)).toNat + off.toNat :=
        u64_add_toNat_noWrap (by omega)
      have : (4 : UInt64).toNat = 4 := rfl
      have : (136 : UInt64).toNat = 136 := rfl
      omega)

private theorem rd64_wr32_disj (u : SvmState) (a b : Ptr) (v : UInt32)
    (h : a.toNat + 4 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat)
    (ha : a.toNat + 4 ≤ 2 ^ 64) (hb : STACK_MEM_HI.toNat ≤ b.toNat ∧ b.toNat + 8 < 2 ^ 64) :
    (u.writeU32 a v).readU64 b = u.readU64 b :=
  (WireAuto.CpiBufAuto.memStackOr_writeU32 (s := u) v ha).readU64_disjoint hb fun _ hx hin => by
    unfold inSpan at hx hin
    have : (4 : UInt64).toNat = 4 := rfl
    have : (8 : UInt64).toNat = 8 := rfl
    omega

private theorem getClockSlot_abs {s : SvmState} (hSp : s.stackSp = STACK_MEM_HI) :
    ∃ s1, InsuranceModule.getClockSlot s = .ok s.slot s1 ∧
      MemStackOr s s1 witPreWrite ∧ s1.stackSp = STACK_MEM_HI - 40 ∧ SameCfg s s1 := by
  let s0 : SvmState := { s with stackSp := STACK_MEM_HI - 40 }
  let s1 := ((((s0.writeU64 (STACK_MEM_HI - 40) s.slot).writeU64
    (STACK_MEM_HI - 40 + 8) s.epochStartTimestamp).writeU64
    (STACK_MEM_HI - 40 + 16) s.epoch).writeU64
    (STACK_MEM_HI - 40 + 24) s.leaderScheduleEpoch).writeU64
    (STACK_MEM_HI - 40 + 32) s.unixTimestamp
  have hM : MemStackOr s s1 witPreWrite :=
    mso_trans (mso_setSp s _) (mso_trans (mso_stack _ _ _ (by decide))
      (mso_trans (mso_stack _ _ _ (by decide)) (mso_trans (mso_stack _ _ _ (by decide))
      (mso_trans (mso_stack _ _ _ (by decide)) (mso_stack _ _ _ (by decide))))))
  have hCfg : SameCfg s s1 :=
    sameCfg_trans (sameCfg_setSp s _) (sameCfg_trans (sameCfg_wr64 _ _ _)
      (sameCfg_trans (sameCfg_wr64 _ _ _) (sameCfg_trans (sameCfg_wr64 _ _ _)
      (sameCfg_trans (sameCfg_wr64 _ _ _) (sameCfg_wr64 _ _ _)))))
  refine ⟨s1, getClockSlot_gen hSp, hM, ?_, hCfg⟩
  dsimp only [s1]
  rw [wr64_sp, wr64_sp, wr64_sp, wr64_sp, wr64_sp]

private theorem depWrites_rec_abs {s1 : SvmState} (hSp : s1.stackSp = STACK_MEM_HI - 40) :
    ∃ s2, (do
        storeU64 (dataPtr (witA 0)) InsPoolOff.totalShares 600
        storeU64 (dataPtr (witA 1)) InsRecOff.shares 100
        storeU32 (dataPtr (witA 1)) InsRecOff.lastDepositBucket
          (((10 : UInt64) >>> 4) &&& 0xFFFFFFFF).toUInt32
        storeU64 (dataPtr (witA 1)) InsRecOff.lastDepositSlot 10
        storeU64 (dataPtr (witA 1)) InsRecOff.startSlot 10
        storeU64 (dataPtr (witA 1)) InsRecOff.minShares 100) s1 = .ok () s2 ∧
      MemStackOr s1 s2 witPreWrite ∧ s2.stackSp = STACK_MEM_HI - 40 ∧
      s2.readU64 (dataPtr (witA 0) + 16) = 600 ∧ SameCfg s1 s2 := by
  simp only [Bind.bind, SolanaM.bind, storeU64, storeU32, rawStoreU64, rawStoreU32]
  refine ⟨_, rfl, ?_, hSp, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact mso_trans (mso_pool _ _) (mso_trans (mso_rec64 _ _ _ (by decide))
      (mso_trans (mso_rec32 _ _ _ (by decide)) (mso_trans (mso_rec64 _ _ _ (by decide))
        (mso_trans (mso_rec64 _ _ _ (by decide)) (mso_rec64 _ _ _ (by decide))))))
  · rw [SvmState.readU64_writeU64_disjoint _ _ _ _ (by decide) (by decide) (by decide),
      SvmState.readU64_writeU64_disjoint _ _ _ _ (by decide) (by decide) (by decide),
      SvmState.readU64_writeU64_disjoint _ _ _ _ (by decide) (by decide) (by decide),
      rd64_wr32_disj _ _ _ _ (by decide) (by decide) ⟨by decide, by decide⟩,
      SvmState.readU64_writeU64_disjoint _ _ _ _ (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ _ _

private theorem tbl_writes_abs {s0 : SvmState} {p0 v0 v1 v2 v3 v4 v5 v6 : Ptr}
    (hSp : s0.stackSp = STACK_MEM_HI - 96) (hTot : s0.readU64 p0 = 600)
    (hP0 : STACK_MEM_HI ≤ p0 ∧ p0 ≤ 0xFFFFFFFFFFFFFFF7) :
    ∃ sW, (do
        storeU64 (STACK_MEM_HI - 96) 0 v0
        storeU64 (STACK_MEM_HI - 96) 8 v1
        storeU64 (STACK_MEM_HI - 96) 16 v2
        storeU64 (STACK_MEM_HI - 96) 24 v3
        storeU64 (STACK_MEM_HI - 96) 32 v4
        storeU64 (STACK_MEM_HI - 96) 40 v5
        storeU64 (STACK_MEM_HI - 96) 48 v6
        pure (STACK_MEM_HI - 96)) s0 = .ok (STACK_MEM_HI - 96) sW ∧
      MemStackOr s0 sW witPreWrite ∧ sW.stackSp = STACK_MEM_HI - 96 ∧ sW.readU64 p0 = 600 ∧
      sW.readU64 (STACK_MEM_HI - 96 + 0) = v0 ∧ sW.readU64 (STACK_MEM_HI - 96 + 8) = v1 ∧
      sW.readU64 (STACK_MEM_HI - 96 + 16) = v2 ∧ sW.readU64 (STACK_MEM_HI - 96 + 24) = v3 ∧
      sW.readU64 (STACK_MEM_HI - 96 + 32) = v4 ∧ sW.readU64 (STACK_MEM_HI - 96 + 40) = v5 ∧
      sW.readU64 (STACK_MEM_HI - 96 + 48) = v6 ∧ SameCfg s0 sW := by
  simp only [Bind.bind, SolanaM.bind, storeU64, rawStoreU64, Pure.pure, SolanaM.pure]
  have hSk (u : SvmState) (a b v : Ptr) (h : a + 8 ≤ b ∨ b + 8 ≤ a)
      (ha : a ≤ 0xFFFFFFFFFFFFFFF7) (hb : b ≤ 0xFFFFFFFFFFFFFFF7) :
      (u.writeU64 a v).readU64 b = u.readU64 b := SvmState.readU64_writeU64_disjoint u a b v h ha hb
  have hStkP (a : Ptr) (h : a + 8 ≤ STACK_MEM_HI) : a + 8 ≤ p0 ∨ p0 + 8 ≤ a :=
    Or.inl (UInt64.le_trans h hP0.1)
  refine ⟨_, rfl, ?_, hSp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact mso_trans (mso_stack _ _ _ (by decide)) (mso_trans (mso_stack _ _ _ (by decide))
      (mso_trans (mso_stack _ _ _ (by decide)) (mso_trans (mso_stack _ _ _ (by decide))
      (mso_trans (mso_stack _ _ _ (by decide)) (mso_trans (mso_stack _ _ _ (by decide))
      (mso_stack _ _ _ (by decide)))))))
  · iterate 7 rw [hSk _ _ _ _ (hStkP _ (by decide)) (by decide) hP0.2]
    exact hTot
  · iterate 6 rw [hSk _ _ _ _ (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ _ _
  · iterate 5 rw [hSk _ _ _ _ (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ _ _
  · iterate 4 rw [hSk _ _ _ _ (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ _ _
  · iterate 3 rw [hSk _ _ _ _ (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ _ _
  · iterate 2 rw [hSk _ _ _ _ (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ _ _
  · rw [hSk _ _ _ _ (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ _ _
  · exact SvmState.readU64_writeU64_same _ _ _

private theorem rd64_setSp (u : SvmState) (stSp p : Ptr) :
    ({ u with stackSp := stSp }).readU64 p = u.readU64 p := by
  unfold SvmState.readU64
  rfl

private theorem depWrites_tbl_abs {s2 : SvmState} {p0 : Ptr}
    (hSp : s2.stackSp = STACK_MEM_HI - 40) (hTot : s2.readU64 p0 = 600)
    (hP0 : STACK_MEM_HI ≤ p0 ∧ p0 ≤ 0xFFFFFFFFFFFFFFF7) :
    ∃ sW, (do
        let tbl ← stackAlloc 56
        storeU64 tbl 0 (witA 3)
        storeU64 tbl 8 (witA 4)
        storeU64 tbl 16 (witA 2)
        storeU64 tbl 24 (witA 5)
        storeU64 tbl 32 (witA 6)
        storeU64 tbl 40 (witA 7)
        storeU64 tbl 48 (witA 8)
        pure tbl) s2 = .ok (STACK_MEM_HI - 96) sW ∧
      MemStackOr s2 sW witPreWrite ∧ sW.stackSp = STACK_MEM_HI - 96 ∧
      sW.readU64 p0 = 600 ∧
      sW.readU64 (STACK_MEM_HI - 96 + 0) = witA 3 ∧ sW.readU64 (STACK_MEM_HI - 96 + 8) = witA 4 ∧
      sW.readU64 (STACK_MEM_HI - 96 + 16) = witA 2 ∧ sW.readU64 (STACK_MEM_HI - 96 + 24) = witA 5 ∧
      sW.readU64 (STACK_MEM_HI - 96 + 32) = witA 6 ∧ sW.readU64 (STACK_MEM_HI - 96 + 40) = witA 7 ∧
      sW.readU64 (STACK_MEM_HI - 96 + 48) = witA 8 ∧ SameCfg s2 sW := by
  have hAl : stackAlloc 56 s2 = .ok (STACK_MEM_HI - 96) { s2 with stackSp := STACK_MEM_HI - 96 } := by
    have hAl56 : (((56 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8) = 56 := rfl
    have hSub96 : (STACK_MEM_HI - 40 - 56 : Ptr) = STACK_MEM_HI - 96 := by decide
    unfold stackAlloc rawStackAlloc
    dsimp only
    rw [hSp, hAl56, hSub96]
  obtain ⟨sW, hW, hM, hSpW, hTotW, h0, h1, h2, h3, h4, h5, h6, hC⟩ :=
    tbl_writes_abs (s0 := { s2 with stackSp := STACK_MEM_HI - 96 }) (v0 := witA 3) (v1 := witA 4)
      (v2 := witA 2) (v3 := witA 5) (v4 := witA 6) (v5 := witA 7) (v6 := witA 8) rfl
      ((rd64_setSp s2 _ p0).trans hTot) hP0
  refine ⟨sW, ?_, mso_trans (mso_setSp s2 _) hM, hSpW, hTotW, h0, h1, h2, h3, h4, h5, h6,
    sameCfg_trans (sameCfg_setSp s2 _) hC⟩
  have hB1 : ∀ {α β : Type} (m : SolanaM α) (f : α → SolanaM β) (st st' : SvmState) (a : α),
      m st = .ok a st' → (m >>= f) st = f a st' := fun _ _ _ _ _ h => by
    simp only [Bind.bind, SolanaM.bind, h]
  rw [hB1 _ _ _ _ _ hAl]
  exact hW

theorem depWrites_ok_gen {s : SvmState}
    (hSp : s.stackSp = STACK_MEM_HI) (hSlot : s.slot = 10)
    (hOldSh : s.readU64 (dataPtr (witA 1) + InsRecOff.shares) = 0)
    (hOldMn : s.readU64 (dataPtr (witA 1) + InsRecOff.minShares) = 0) :
    ∃ sW, depWrites witAccs 100 600 s = .ok (STACK_MEM_HI - 96) sW ∧
      MemStackOr s sW witPreWrite ∧ sW.readU64 (dataPtr (witA 0) + 16) = 600 ∧
      sW.stackSp = STACK_MEM_HI - 96 ∧
      sW.readU64 (STACK_MEM_HI - 96 + 0) = witA 3 ∧ sW.readU64 (STACK_MEM_HI - 96 + 8) = witA 4 ∧
      sW.readU64 (STACK_MEM_HI - 96 + 16) = witA 2 ∧ sW.readU64 (STACK_MEM_HI - 96 + 24) = witA 5 ∧
      sW.readU64 (STACK_MEM_HI - 96 + 32) = witA 6 ∧ sW.readU64 (STACK_MEM_HI - 96 + 40) = witA 7 ∧
      sW.readU64 (STACK_MEM_HI - 96 + 48) = witA 8 ∧ SameCfg s sW := by
  obtain ⟨s1, hClk, hM1, hSp1, hC1⟩ := getClockSlot_abs hSp
  obtain ⟨s2, hRec, hM2, hSp2, hTot2, hC2⟩ := depWrites_rec_abs hSp1
  obtain ⟨sW, hTbl, hM3, hSpW, hTotW, h0, h1, h2, h3, h4, h5, h6, hC3⟩ :=
    depWrites_tbl_abs hSp2 hTot2 ⟨by decide, by decide⟩
  have hAdd0 : checkedAdd64 0 100 s = .ok 100 s := wit_checkedAdd 0 100 rfl
  have hLd {β : Type} (p off : Ptr) (f : UInt64 → SolanaM β) (st : SvmState) :
      (loadU64 p off >>= f) st = f (st.readU64 (p + off)) st := rfl
  have hB1 : ∀ {α β : Type} (m : SolanaM α) (f : α → SolanaM β) (st st' : SvmState) (a : α),
      m st = .ok a st' → (m >>= f) st = f a st' := fun _ _ _ _ _ h => by
    simp only [Bind.bind, SolanaM.bind, h]
  have hRun : depWrites witAccs 100 600 s = .ok (STACK_MEM_HI - 96) sW := by
    unfold depWrites
    dsimp only [witAccs]
    rw [hLd, hOldSh, hLd, hOldMn, hB1 _ _ _ _ _ hAdd0, hB1 _ _ _ _ _ hClk, hSlot]
    have hMin : (if ((0 : UInt64) == 0) = true then (100 : UInt64)
        else if (0 : UInt64) ≤ 100 then 0 else 100) = 100 := rfl
    rw [hMin]
    have hAssoc : ((do
        storeU64 (dataPtr (witA 0)) InsPoolOff.totalShares 600
        storeU64 (dataPtr (witA 1)) InsRecOff.shares 100
        storeU32 (dataPtr (witA 1)) InsRecOff.lastDepositBucket
          (((10 : UInt64) >>> 4) &&& 0xFFFFFFFF).toUInt32
        storeU64 (dataPtr (witA 1)) InsRecOff.lastDepositSlot 10
        storeU64 (dataPtr (witA 1)) InsRecOff.startSlot 10
        storeU64 (dataPtr (witA 1)) InsRecOff.minShares 100) >>= fun _ => do
        let tbl ← stackAlloc 56
        storeU64 tbl 0 (witA 3)
        storeU64 tbl 8 (witA 4)
        storeU64 tbl 16 (witA 2)
        storeU64 tbl 24 (witA 5)
        storeU64 tbl 32 (witA 6)
        storeU64 tbl 40 (witA 7)
        storeU64 tbl 48 (witA 8)
        pure tbl) s1 = .ok (STACK_MEM_HI - 96) sW := by
      rw [hB1 _ _ _ _ _ hRec]
      exact hTbl
    simpa only [bind_assoc] using hAssoc
  exact ⟨sW, hRun, mso_trans hM1 (mso_trans hM2 hM3), hTotW, hSpW, h0, h1, h2, h3, h4, h5, h6,
    sameCfg_trans hC1 (sameCfg_trans hC2 hC3)⟩

end Percolator.Verify.TypedAuthenticPoolWitnessDepW
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticPoolWitnessDepW."
