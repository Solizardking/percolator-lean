import Percolator.Verify.AbstractRewardOpenStrip
import LeanSVM.Verify.CpiStaging

/-!
Stack-frame preservation (`SpFrame`) and bidirectional handler-stripping equivalences for
`mirrorExecTransferChecked` and `CPI.tokenTransferChecked`.
-/
namespace Percolator.Verify.AbstractRewardOpenCpiEq

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs
open LeanSVM.Verify.LinkedCpiAuto LeanSVM.Verify.CpiStaging
open Percolator Percolator.RewardModule
open Percolator.Verify.AbstractRewardOpenDefs
open Percolator.Verify.AbstractRewardOpenStrip

/-- Frame invariant preserved across stack-buffer marshalling writes after `stackAlloc`. -/
def SpFrame (s0 s : SvmState) : Prop :=
  s.stackSp = s0.stackSp ∧ s.cpiHandler = s0.cpiHandler ∧
  s.linkedCalleeProgs = s0.linkedCalleeProgs ∧
  ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = s0.mem x

theorem spFrame_trans {s1 s2 s3 : SvmState} (h1 : SpFrame s1 s2) (h2 : SpFrame s2 s3) :
    SpFrame s1 s3 :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
    fun x hx => (h2.2.2.2 x hx).trans (h1.2.2.2 x hx)⟩

theorem stack_hi_le_acc_lo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
theorem stack_hi_lt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide

theorem add_nat_of {b c : UInt64} (n : Nat) (hNW : b.toNat + n < 2 ^ 64)
    (hc : c.toNat = n := by rfl) : (b + c).toNat = b.toNat + n := by
  rw [u64_add_toNat_noWrap (by omega), hc]

theorem spFrame_of_alloc {n : UInt64} {s s' : SvmState} {p : Ptr}
    (hAlign : (n + 7 &&& 18446744073709551608) = n) (hGe : n.toNat ≤ s.stackSp.toNat)
    (hOk : stackAlloc n s = .ok p s') :
    p = s.stackSp - n ∧ p.toNat + n.toNat = s.stackSp.toNat ∧
    SpFrame { s with stackSp := p } s' := by
  obtain ⟨hP, hAdd, hs'⟩ := stackAlloc_ok hAlign hGe hOk
  refine ⟨hP, hAdd, ?_, ?_, ?_, fun _ _ => ?_⟩
  · rw [hs', hP]
  · rw [hs']
  · rw [hs']
  · rw [hs']

theorem sp_storeU8 {s s' : SvmState} {p o : Ptr} {v : UInt8}
    (hHi : p.toNat + o.toNat < STACK_MEM_HI.toNat) (h : storeU8 p o v s = .ok () s') : SpFrame s s' := by
  have hs := storeU8_ok_elim h
  have hS := stack_hi_le_acc_lo
  have h64 := stack_hi_lt64
  have hP : (p + o).toNat = p.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
  refine ⟨hs ▸ rfl, hs ▸ rfl, hs ▸ rfl, fun x hx => ?_⟩
  rw [hs]
  exact mem_writeU8_ne s (p + o) x v fun heq => by
    subst heq
    omega

theorem sp_storeU32 {s s' : SvmState} {p o : Ptr} {v : UInt32}
    (hHi : p.toNat + o.toNat + 4 ≤ STACK_MEM_HI.toNat) (h : storeU32 p o v s = .ok () s') :
    SpFrame s s' := by
  have hs := storeU32_ok_elim h
  have hS := stack_hi_le_acc_lo
  have h64 := stack_hi_lt64
  have hP : (p + o).toNat = p.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
  refine ⟨hs ▸ rfl, hs ▸ rfl, hs ▸ rfl, fun x hx => ?_⟩
  rw [hs]
  exact mem_writeU32_outside s (p + o) x v (by omega) fun hin => by
    unfold inSpan at hin
    have : (4 : UInt64).toNat = 4 := rfl
    omega

theorem sp_storeU64 {s s' : SvmState} {p o v : UInt64}
    (hHi : p.toNat + o.toNat + 8 ≤ STACK_MEM_HI.toNat) (h : storeU64 p o v s = .ok () s') :
    SpFrame s s' := by
  have hs := storeU64_ok_elim h
  have hS := stack_hi_le_acc_lo
  have h64 := stack_hi_lt64
  have hP : (p + o).toNat = p.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
  refine ⟨hs ▸ rfl, hs ▸ rfl, hs ▸ rfl, fun x hx => ?_⟩
  rw [hs]
  exact mem_writeU64_outside_span s (p + o) x v (by omega) fun hin => by
    unfold inSpan at hin
    have : (8 : UInt64).toNat = 8 := rfl
    omega

theorem sp_writeMeta {s s' : SvmState} {p : Ptr} {a : AccountView} {w sg : UInt8}
    (hHi : p.toNat + 16 ≤ STACK_MEM_HI.toNat) (h : CPI.writeMeta p a w sg s = .ok () s') :
    SpFrame s s' := by
  have hS := stack_hi_le_acc_lo
  have h64 := stack_hi_lt64
  have hSp := writeMeta_ok_spec p a w sg s s' (by omega) h
  obtain ⟨hD, hN⟩ := (swapCpiFree_writeMeta p a w sg).preserves_cfg h
  exact ⟨hSp.1, hD, hN, fun x hx => hSp.2.2.2.2.2.2.2 x fun hin => by
    have := hin.2
    omega⟩

theorem sp_writeInfo {s s' : SvmState} {p : Ptr} {a : AccountView}
    (hHi : p.toNat + 56 ≤ STACK_MEM_HI.toNat) (h : CPI.writeAccountInfo p a s = .ok () s') :
    SpFrame s s' := by
  have hS := stack_hi_le_acc_lo
  have h64 := stack_hi_lt64
  have hSp := writeAccountInfo_ok_spec p a s s' (by omega) h
  obtain ⟨hD, hN⟩ := (swapCpiFree_writeAccountInfo p a).preserves_cfg h
  exact ⟨hSp.1, hD, hN, fun x hx => hSp.2.2.2.2.2.2.2.2.2.2.2 x fun hin => by
    have := hin.2
    omega⟩

theorem sp_writeIx {s s' : SvmState} {p pk mp nm dp dl : UInt64}
    (hHi : p.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (h : CPI.writeInstruction p pk mp nm dp dl s = .ok () s') :
    s'.readU64 p = pk ∧ SpFrame s s' := by
  have hS := stack_hi_le_acc_lo
  have h64 := stack_hi_lt64
  have hSp := writeInstruction_ok_spec p pk mp nm dp dl s s' (by omega) h
  obtain ⟨hD, hN⟩ := (swapCpiFree_writeInstruction p pk mp nm dp dl).preserves_cfg h
  exact ⟨hSp.2.2.2.2.1, hSp.1, hD, hN, fun x hx => hSp.2.2.2.2.2.2.2.2.2 x fun hin => by
    have := hin.2
    omega⟩

/-- Chain a `SwapCpiFree` monadic action while automatically threading `SpFrame`. -/
theorem step_sp {α β : Type} {coreProgId : Pubkey} {s0 s : SvmState} {m : SolanaM α}
    {f : α → SolanaM β} (hm : SwapCpiFree m) (hF : SpFrame s0 s)
    (hPres : ∀ a s', m s = .ok a s' → SpFrame s s')
    (hf : ∀ a s', m s = .ok a s' → SpFrame s0 s' →
      f a (addLink coreProgId s') = mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId] (f a s')) :
    (m >>= f) (addLink coreProgId s) =
      mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId] ((m >>= f) s) :=
  bind_link_eq (swapCpiFree_mapLink hm _ _ s) fun a s' hOk =>
    hf a s' hOk (spFrame_trans hF (hPres a s' hOk))

macro "peel_sp" h:ident : tactic =>
  `(tactic| first
    | (with_reducible refine step_sp (SwapCpiFree.storeU8 _ _ _) $h ?_ fun _ _ _ $h => ?_
       refine fun _ _ hk => sp_storeU8 ?_ hk
       simp only [UInt64.reduceToNat]
       omega)
    | (with_reducible refine step_sp (SwapCpiFree.storeU32 _ _ _) $h ?_ fun _ _ _ $h => ?_
       refine fun _ _ hk => sp_storeU32 ?_ hk
       simp only [UInt64.reduceToNat]
       omega)
    | (with_reducible refine step_sp (SwapCpiFree.storeU64 _ _ _) $h ?_ fun _ _ _ $h => ?_
       refine fun _ _ hk => sp_storeU64 ?_ hk
       simp only [UInt64.reduceToNat]
       omega))

theorem mirrorExecTransferChecked_link_eq {coreProgId : Pubkey}
    {tokProg : AccountView} {accs4Ptr signersPtr : Ptr} {amount : UInt64} {decimals : UInt8}
    {s : SvmState}
    (hDef : s.cpiHandler = defaultCpiHandler) (hNil : s.linkedCalleeProgs = [])
    (hSpLo : 344 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hNe : accKey s tokProg ≠ coreProgId) :
    mirrorExecTransferChecked tokProg accs4Ptr amount decimals signersPtr (addLink coreProgId s) =
      mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId]
        (mirrorExecTransferChecked tokProg accs4Ptr amount decimals signersPtr s) := by
  unfold mirrorExecTransferChecked
  iterate 4
    refine bind_link_eq (swapCpiFree_mapLink (SwapCpiFree.loadU64 _ _) _ _ s) fun _ _ hL => ?_
    rw [(loadU64_ok_elim hL).2]
  refine bind_link_eq (swapCpiFree_mapLink (SwapCpiFree.stackAlloc _) _ _ s) fun b s1 hAl => ?_
  have h344 : (344 : UInt64).toNat = 344 := rfl
  obtain ⟨_, hbHi, f0⟩ := spFrame_of_alloc (n := 344) (by decide) (by omega) hAl
  have h64 := stack_hi_lt64
  have hD328 := add_nat_of (b := b) (c := 328) 328 (by omega)
  have hM40 := add_nat_of (b := b) (c := 40) 40 (by omega)
  have hM56 := add_nat_of (b := b + 40) (c := 16) 16 (by omega)
  have hM72 := add_nat_of (b := b + 40) (c := 32) 32 (by omega)
  have hM88 := add_nat_of (b := b + 40) (c := 48) 48 (by omega)
  have hI104 := add_nat_of (b := b) (c := 104) 104 (by omega)
  have hI160 := add_nat_of (b := b + 104) (c := 56) 56 (by omega)
  have hI216 := add_nat_of (b := b + 104) (c := 112) 112 (by omega)
  have hI272 := add_nat_of (b := b + 104) (c := 168) 168 (by omega)
  iterate 3 peel_sp f0
  iterate 4
    refine step_sp (swapCpiFree_writeMeta _ _ _ _) f0 ?_ fun _ _ _ f0 => ?_
    exact fun _ _ hk => sp_writeMeta (by omega) hk
  iterate 4
    refine step_sp (swapCpiFree_writeAccountInfo _ _) f0 ?_ fun _ _ _ f0 => ?_
    exact fun _ _ hk => sp_writeInfo (by omega) hk
  refine bind_link_eq (swapCpiFree_mapLink (swapCpiFree_writeInstruction _ _ _ _ _ _) _ _ _)
    fun _ sPre hIx => ?_
  obtain ⟨hRd, fIx⟩ := sp_writeIx (by omega) hIx
  have fAll := spFrame_trans f0 fIx
  have hKeyNe : readPubkey sPre (sPre.readU64 b) ≠ coreProgId := by
    rw [hRd]
    change accKey sPre tokProg ≠ coreProgId
    rw [key_eq_abv tokProg hTokLo hTokNW fAll.2.2.2]
    exact hNe
  exact bind_link_eq
    (sysInvokeSignedC_link_eq (fAll.2.1.trans hDef) (fAll.2.2.1.trans hNil) hKeyNe)
    fun rc t _ => swapCpiFree_mapLink (SwapCpiFree.require (rc == 0) rc) _ _ t

theorem tokenTransferChecked_link_eq {coreProgId : Pubkey}
    {tokProg source mint dest authority : AccountView} {amount : UInt64} {decimals : UInt8}
    {s : SvmState}
    (hDef : s.cpiHandler = defaultCpiHandler) (hNil : s.linkedCalleeProgs = [])
    (hSpLo : 376 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hNe : accKey s tokProg ≠ coreProgId) :
    CPI.tokenTransferChecked tokProg source mint dest authority amount decimals (addLink coreProgId s) =
      mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId]
        (CPI.tokenTransferChecked tokProg source mint dest authority amount decimals s) := by
  let act : SolanaM Unit := do
    let accs4 ← stackAlloc 32
    storeU64 accs4 0 source
    storeU64 accs4 8 mint
    storeU64 accs4 16 dest
    storeU64 accs4 24 authority
    mirrorExecTransferChecked tokProg accs4 amount decimals 0
  change act (addLink coreProgId s) = mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId] (act s)
  dsimp only [act]
  refine bind_link_eq (swapCpiFree_mapLink (SwapCpiFree.stackAlloc _) _ _ s) fun a _ hAl => ?_
  have h32 : (32 : UInt64).toNat = 32 := rfl
  obtain ⟨_, haHi, f0⟩ := spFrame_of_alloc (n := 32) (by decide) (by omega) hAl
  iterate 3 peel_sp f0
  refine step_sp (SwapCpiFree.storeU64 _ _ _) f0 (fun _ _ h => sp_storeU64 (by
    simp only [UInt64.reduceToNat]
    omega) h) fun _ sA _ f4 => ?_
  have hKey : accKey sA tokProg ≠ coreProgId := by
    rw [key_eq_abv tokProg hTokLo hTokNW f4.2.2.2]
    exact hNe
  have hSpA : sA.stackSp = a := f4.1
  exact mirrorExecTransferChecked_link_eq (f4.2.1.trans hDef) (f4.2.2.1.trans hNil)
    (by rw [hSpA]
        omega) (by rw [hSpA]
                   omega) hTokLo hTokNW hKey

end Percolator.Verify.AbstractRewardOpenCpiEq

#print axioms Percolator.Verify.AbstractRewardOpenCpiEq.tokenTransferChecked_link_eq
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardOpenCpiEq."