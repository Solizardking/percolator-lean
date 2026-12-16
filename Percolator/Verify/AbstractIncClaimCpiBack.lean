import Percolator.Verify.AbstractIncClaimFrame
import Percolator.Verify.AbstractIncStepOp3Pre

/-!
# Backward CPI Frame for `CPI.tokenMintToSigned`

Derives from `AbstractIncMintCpiB.mirrorExecMintTo_ok` (exact `SplMintToFootprint` frame) that
`CPI.tokenMintToSigned` (Op 3 `ClaimEpoch`) preserves `owner`/`dataLen` of every non-duplicate
slot and preserves `SlotBody` of every non-duplicate slot owned by `prog ≠ splTokenProgId`.
-/

namespace Percolator.Verify.AbstractIncClaimCpiBack

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.SplTokenSpecs
open Percolator Percolator.IncentivesModule
open Percolator.Verify.AbstractIncentivesSpecs
open Percolator.Verify.AbstractIncClaimLayout
open Percolator.Verify.AbstractIncClaimFrame
open Percolator.Verify.AbstractIncMintCpiA Percolator.Verify.AbstractIncMintCpiB
open Percolator.Verify.AbstractIncStepOp3Pre (slot45_disj_170_253)

theorem cfgFrozen_of_frozen {cfg : IncPoolCfg} {c c' : Chain}
    (hCfg : IncCfgLive cfg c)
    (hEx : (c'.accts cfg.cfgKey).isSome = true)
    (hOwn : (c'.acctOrEmpty cfg.cfgKey).owner = cfg.incProg)
    (hSz : (c'.acctOrEmpty cfg.cfgKey).data.size = IncentiveConfig.size.toNat)
    (hMag : (cfgRecord c' cfg.cfgKey).magic = INC_CFG_MAGIC)
    (hF : Frozen (cfgRecord c cfg.cfgKey) (cfgRecord c' cfg.cfgKey)) :
    IncCfgLive cfg c' ∧
    cfgClaimOpenSlot cfg c' = cfgClaimOpenSlot cfg c ∧
    (cfgRecord c' cfg.cfgKey).terminalEpochMint = (cfgRecord c cfg.cfgKey).terminalEpochMint := by
  obtain ⟨hB, hM, -, -, -, -, hT, hL, hG, -, -⟩ := hF
  refine ⟨{
    exists_ := hEx
    ownerProg := hOwn
    size := hSz
    magic := hMag
    bump := hB.trans hCfg.bump
    mint := hM.trans hCfg.mint
    epochLenGe2 := hL ▸ hCfg.epochLenGe2
    claimOpenFit := by
      unfold cfgClaimOpenSlot
      rw [hG, hL]
      exact hCfg.claimOpenFit
  }, ?_, hT⟩
  unfold cfgClaimOpenSlot
  rw [hG, hL]

theorem slot_dataSub_misses_body_or_hdr {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {k : Nat} (hk : k < metas.length)
    (hndk : ((txAccSpecs c metas sg)[k]'((txAccSpecs_length c metas sg).symm ▸ hk)).isDup = false)
    {off w : UInt64} (hOff : off.toNat + w.toNat ≤ 165)
    {j : Nat} (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    {x : Ptr}
    (hCase : (k ≠ j ∧ SlotBody (incSlotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x) ∨
      (((incSlotOf c metas sg j).toNat + 40 ≤ x.toNat ∧ x.toNat < (incSlotOf c metas sg j).toNat + 72) ∨
       ((incSlotOf c metas sg j).toNat + 80 ≤ x.toNat ∧ x.toNat < (incSlotOf c metas sg j).toNat + 88))) :
    ¬ inSpan (AccountView.dataPtr (incSlotOf c metas sg k) + off) w x := by
  intro hIn
  have hInfoK := serializeTx_slot_info c metas sg ix pid hB hk hndk
  have hHiK : (incSlotOf c metas sg k).toNat + 88 +
      (c.acctOrEmpty (metas[k]'hk).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoK.2.1
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hPDK := dataPtr_toNat_of_lt (a := incSlotOf c metas sg k) (by omega)
  have hAdd : (AccountView.dataPtr (incSlotOf c metas sg k) + off).toNat =
      (incSlotOf c metas sg k).toNat + 88 + off.toNat := by
    rw [u64_add_toNat_noWrap (by omega), hPDK]
  unfold inSpan at hIn
  rw [hAdd] at hIn
  have hFullK : inSlotFull (incSlotOf c metas sg k)
      (c.acctOrEmpty (metas[k]'hk).key).data.size x := by
    unfold inSlotFull inSpanNat
    omega
  rcases hCase with ⟨hne, hBody⟩ | hHdr
  · have hFullJ : inSlotFull (incSlotOf c metas sg j)
        (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
      unfold inSlotFull inSpanNat
      rcases hBody with ⟨h1, h2⟩ | ⟨h1, h2⟩
      all_goals omega
    exact inSlotFull_disjoint_of_ne c metas sg ix pid hB hk hj hne hndk hndj hFullJ hFullK
  · by_cases hEq : k = j
    · subst hEq
      rcases hHdr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      all_goals omega
    · have hFullJ : inSlotFull (incSlotOf c metas sg j)
          (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
        unfold inSlotFull inSpanNat
        rcases hHdr with ⟨h1, h2⟩ | ⟨h1, h2⟩
        all_goals omega
      exact inSlotFull_disjoint_of_ne c metas sg ix pid hB hk hj hEq hndk hndj hFullJ hFullK

/-- Seed-free backward frame of `CPI.tokenMintToSigned` over `defaultCpiHandler`: the 96-byte signer
    frame of `AbstractIncMintCpi.tokenMintToSigned_ok` composed with `mirrorExecMintTo_ok`, keeping only the
    SPL ownership of `mint`/`dest` and the `SplMintToFootprint` memory frame (no bound on `keySeedPtr`). -/
private theorem tokenMintToSigned_frame {tokProg mint dest pdaAuth : AccountView}
    {amount : UInt64} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8}
    {s0 sPost : SvmState}
    (hHand : s0.cpiHandler = defaultCpiHandler)
    (hSpLo : 368 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hTokId : accKey s0 tokProg = splTokenProgId)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 170 < 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dest.toNat) (hDstNW : dest.toNat + 253 < 2 ^ 64)
    (hAuthLo : ACC_MEM_LO.toNat ≤ pdaAuth.toNat) (hAuthNW : pdaAuth.toNat + 88 < 2 ^ 64)
    (hDisjMD : spansDisjoint mint 170 dest 253)
    (hOk : CPI.tokenMintToSigned tokProg mint dest pdaAuth amount tagU32 keySeedPtr bump s0 = .ok () sPost) :
    accOwner s0 mint = splTokenProgId ∧ accOwner s0 dest = splTokenProgId ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ SplMintToFootprint mint dest x → sPost.mem x = s0.mem x) := by
  have hDef : CPI.tokenMintToSigned tokProg mint dest pdaAuth amount tagU32 keySeedPtr bump =
      (do
        let sbuf ← stackAlloc 96
        storeU64 sbuf 0 mint
        storeU64 sbuf 8 dest
        storeU64 sbuf 16 pdaAuth
        storeU32 (sbuf + 24) 0 tagU32
        storeU8 (sbuf + 24) 4 bump
        storeU64 (sbuf + 32) 0 (sbuf + 24)
        storeU64 (sbuf + 32) 8 4
        storeU64 (sbuf + 32) 16 keySeedPtr
        storeU64 (sbuf + 32) 24 32
        storeU64 (sbuf + 32) 32 (sbuf + 24 + 4)
        storeU64 (sbuf + 32) 40 1
        storeU64 (sbuf + 80) 0 (sbuf + 32)
        storeU64 (sbuf + 80) 8 3
        mirrorExecMintTo tokProg sbuf amount (sbuf + 80)) := rfl
  rw [hDef] at hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨a, s1, hAlloc, hOk⟩
  have h96 : (96 : UInt64).toNat = 96 := rfl
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have ⟨hSb, hSbHi, hs1⟩ := stackAlloc_ok (n := 96) (by decide) (by omega) hAlloc
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s2, hW0, hOk⟩
  have hs2 := storeU64_ok_elim hW0
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s3, hW1, hOk⟩
  have hs3 := storeU64_ok_elim hW1
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sA0, hW2, hOk⟩
  have hsA0 := storeU64_ok_elim hW2
  have ha24 := ptr_add (b := a) 24 24 (by omega)
  rw [show a + 32 = a + 24 + 8 by
    rw [u64_add_assoc]
    rfl, show a + 80 = a + 24 + 56 by
    rw [u64_add_assoc]
    rfl] at hOk
  obtain ⟨sA, hASp, hAH, hAC, _, _, hAPriv, hPdaBuf, hPdaOut, hExec⟩ := pda3_stores_bind_ok (by omega) hOk
  have ha8 := ptr_add (b := a) 8 8 (by omega)
  have ha16 := ptr_add (b := a) 16 16 (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hS3 : sA0.readU64 a = mint ∧ sA0.readU64 (a + 8) = dest ∧ sA0.readU64 (a + 16) = pdaAuth ∧
      ∀ x, ¬ inSpanNat a 24 x → sA0.mem x = s1.mem x := by
    refine ⟨?_, ?_, ?_, fun x hx => ?_⟩
    · rw [hsA0, hs3, hs2, u64_add_0,
        readU64_eq_of_memEqRange (s2 := s1.writeU64 a mint) (by omega) fun x hx => by
          rw [mem_writeU64_outside_span _ _ x _ (by omega) (fun h => by
              unfold inSpan at hx h
              omega),
            mem_writeU64_outside_span _ _ x _ (by omega) (fun h => by
              unfold inSpan at hx h
              omega)], SvmState.readU64_writeU64_same]
    · rw [hsA0, hs3, readU64_eq_of_memEqRange (s2 := s2.writeU64 (a + 8) dest) (by omega) fun x hx =>
        mem_writeU64_outside_span _ _ x _ (by omega) (fun h => by
          unfold inSpan at hx h
          omega), SvmState.readU64_writeU64_same]
    · rw [hsA0, SvmState.readU64_writeU64_same]
    · rw [hsA0, hs3, hs2, u64_add_0,
        mem_writeU64_outside_span _ _ x _ (by omega) (fun h => hx ⟨by
          unfold inSpan at h
          omega, by
          unfold inSpan at h
          omega⟩),
        mem_writeU64_outside_span _ _ x _ (by omega) (fun h => hx ⟨by
          unfold inSpan at h
          omega, by
          unfold inSpan at h
          omega⟩),
        mem_writeU64_outside_span _ _ x _ (by omega) (fun h => hx ⟨by
          unfold inSpan at h
          omega, by
          unfold inSpan at h
          omega⟩)]
  have hAOut : ∀ x, ¬ inSpanNat a 96 x → sA.mem x = s0.mem x := fun x hx => by
    rw [hPdaOut x (fun hin => hx ⟨by
        unfold inSpanNat at hin
        omega, by
        unfold inSpanNat at hin
        omega⟩),
      hS3.2.2.2 x (fun hin => hx ⟨hin.1, by
        unfold inSpanNat at hin
        omega⟩), hs1]
  have hAbvA := stack_preserves_above_accLo (by omega) hAOut
  have hEq0 : ∀ p, p.toNat + 8 ≤ a.toNat + 24 → sA.readU64 p = sA0.readU64 p := fun p hp =>
    readU64_eq_of_memEqRange (by omega) fun x hx => hPdaOut x (fun hin => by
      unfold inSpan at hx
      unfold inSpanNat at hin
      omega)
  have hAEq : sA.cpiHandler = defaultCpiHandler ∧ sA.callerProgramId = s0.callerProgramId ∧
      sA.callerSlotPrivileges = s0.callerSlotPrivileges ∧ sA.stackSp = a := by
    rw [hAH, hAC, hAPriv, hASp, hsA0, hs3, hs2, hs1]
    exact ⟨hHand, rfl, rfl, rfl⟩
  have hASpLo : 272 ≤ sA.stackSp.toNat := by
    rw [hAEq.2.2.2]
    omega
  have hASpHi : sA.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [hAEq.2.2.2]
    omega
  obtain ⟨h1, h2, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hFr⟩ :=
    mirrorExecMintTo_ok hAEq.1 hAEq.2.1 hAEq.2.2.1 hASpLo hASpHi hAbvA
      ((hEq0 a (by omega)).trans hS3.1) ((hEq0 (a + 8) (by omega)).trans hS3.2.1)
      ((hEq0 (a + 16) (by omega)).trans hS3.2.2.1) hTokLo hTokNW hTokId hMintLo hMintNW
      hDstLo hDstNW hAuthLo hAuthNW hDisjMD hExec
  exact ⟨h1, h2, hFr⟩

/-- Backward CPI frame for `CPI.tokenMintToSigned` (Op 3 `ClaimEpoch`):
    under `defaultCpiHandler`, preserves `owner`/`dataLen` of EVERY non-duplicate slot and
    preserves `SlotBody` of EVERY non-duplicate slot owned by `prog ≠ splTokenProgId`. -/
theorem tokenMintToSigned_preserves_inc {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    (hLen8 : 8 ≤ metas.length)
    (hnd4 : ((txAccSpecs c metas sg)[4]'((txAccSpecs_length c metas sg).symm ▸ by omega)).isDup = false)
    (hnd5 : ((txAccSpecs c metas sg)[5]'((txAccSpecs_length c metas sg).symm ▸ by omega)).isDup = false)
    (hnd7 : ((txAccSpecs c metas sg)[7]'((txAccSpecs_length c metas sg).symm ▸ by omega)).isDup = false)
    {s1 s2 : SvmState} {amt : UInt64} {tag : UInt32} {seed : Ptr} {bump : UInt8}
    (hHand : s1.cpiHandler = defaultCpiHandler)
    (hSpLo : 368 ≤ s1.stackSp.toNat) (hSpHi : s1.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokKey : readPubkey s1 (AccountView.keyPtr (incSlotOf c metas sg 7)) = splTokenProgId)
    (hRun : CPI.tokenMintToSigned (incSlotOf c metas sg 7) (incSlotOf c metas sg 4)
        (incSlotOf c metas sg 5) (incSlotOf c metas sg 6) amt tag seed bump s1 = .ok () s2) :
    (∀ j (hj : j < metas.length),
      ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false →
      ∀ x, (((incSlotOf c metas sg j).toNat + 40 ≤ x.toNat ∧
            x.toNat < (incSlotOf c metas sg j).toNat + 72) ∨
          ((incSlotOf c metas sg j).toNat + 80 ≤ x.toNat ∧
            x.toNat < (incSlotOf c metas sg j).toNat + 88)) →
        s2.mem x = s1.mem x) ∧
    (∀ j (hj : j < metas.length),
      ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false →
      readPubkey s1 (AccountView.ownerPtr (incSlotOf c metas sg j)) ≠ splTokenProgId →
      ∀ x, SlotBody (incSlotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
        s2.mem x = s1.mem x) := by
  have h4lt : 4 < metas.length := by omega
  have h5lt : 5 < metas.length := by omega
  have h7lt : 7 < metas.length := by omega
  have hInfo4 := serializeTx_slot_info c metas sg ix pid hB h4lt hnd4
  have hInfo5 := serializeTx_slot_info c metas sg ix pid hB h5lt hnd5
  have hInfo7 := serializeTx_slot_info c metas sg ix pid hB h7lt hnd7
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hv := serializeTx_valid_input_of_bounds c metas sg ix pid hB
  have h7le : 7 ≤ (txAccSpecs c metas sg).length := (txAccSpecs_length c metas sg).symm ▸ Nat.le_of_lt h7lt
  have hP6 : (incSlotOf c metas sg 6).toNat = _ := hv.accPtr_toNat (k := 6) (by omega)
  have hP7 : (incSlotOf c metas sg 7).toNat = _ := hv.accPtr_toNat h7le
  have hHi7 : (incSlotOf c metas sg 7).toNat + 88 +
      (c.acctOrEmpty (metas[7]'h7lt).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo7.2.1
  have hMono := accOffsetNat_mono (accs := txAccSpecs c metas sg) (i := 6) (j := 7) (by decide) h7le
  obtain ⟨hOwn4, hOwn5, hFr⟩ :=
    tokenMintToSigned_frame hHand hSpLo hSpHi hInfo7.1 (Nat.lt_of_le_of_lt (by omega) hInfo7.2.1) hTokKey
      hInfo4.1 (Nat.lt_of_le_of_lt (by omega) hInfo4.2.1)
      hInfo5.1 (Nat.lt_of_le_of_lt (by omega) hInfo5.2.1)
      (pdaAuth := incSlotOf c metas sg 6) (by omega) (by omega)
      (slot45_disj_170_253 (pid := pid) (h4lt := h4lt) (h5lt := h5lt) hB hnd4 hnd5) hRun
  have hMiss : ∀ j (hj : j < metas.length),
      ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false → ∀ x,
      ((4 ≠ j ∧ 5 ≠ j) ∧ SlotBody (incSlotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x) ∨
        (((incSlotOf c metas sg j).toNat + 40 ≤ x.toNat ∧ x.toNat < (incSlotOf c metas sg j).toNat + 72) ∨
         ((incSlotOf c metas sg j).toNat + 80 ≤ x.toNat ∧ x.toNat < (incSlotOf c metas sg j).toNat + 88)) →
      s2.mem x = s1.mem x := by
    intro j hj hndj x hx
    have hLoJ : ACC_MEM_LO.toNat ≤ (incSlotOf c metas sg j).toNat :=
      (serializeTx_slot_info c metas sg ix pid hB hj hndj).1
    refine hFr x ?_ fun hF => ?_
    · rcases hx with ⟨-, ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      all_goals omega
    · rcases hF with hF | hF
      · exact slot_dataSub_misses_body_or_hdr (pid := pid) hB h4lt hnd4 (off := 36) (w := 8) (by decide)
          hj hndj (hx.imp (fun h => ⟨h.1.1, h.2⟩) id) hF
      · exact slot_dataSub_misses_body_or_hdr (pid := pid) hB h5lt hnd5 (off := 64) (w := 8) (by decide)
          hj hndj (hx.imp (fun h => ⟨h.1.2, h.2⟩) id) hF
  exact ⟨fun j hj hndj x hx => hMiss j hj hndj x (Or.inr hx), fun j hj hndj hNotSpl x hx =>
    hMiss j hj hndj x (Or.inl ⟨⟨fun h => hNotSpl (h ▸ hOwn4), fun h => hNotSpl (h ▸ hOwn5)⟩, hx⟩)⟩

end Percolator.Verify.AbstractIncClaimCpiBack

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncClaimCpiBack."
