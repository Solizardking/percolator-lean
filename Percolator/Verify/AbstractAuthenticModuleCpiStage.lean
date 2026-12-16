import Percolator.Verify.AbstractAuthenticCorePoolCpi
import LeanSVM.Verify.CpiStaging

/-! Staging & `WellFormedCorePoolCpi` primitives for `InsuranceModule` CPI wrappers. -/
namespace Percolator.Verify.AbstractAuthenticModuleCpiStage
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiStaging
  Percolator Percolator.InsuranceModule Percolator.Verify.AbstractAuthenticCorePoolFrame WireAuto.CpiBufAuto
  Percolator.Verify.AbstractAuthenticCorePoolCpi Percolator.Verify.AbstractCorePoolHistory
  Percolator.Verify.AbstractInsuranceSpecs Percolator.Verify.AbstractGovernanceSpecs

theorem cpiRunWithin_weaken {P Q : (UInt64 → UInt8) → CpiInvocation → Prop}
    (hImp : ∀ mem inv, P mem inv → Q mem inv) {α : Type} {m : SolanaM α} {s post : SvmState} {v : α}
    (h : CpiRunWithin P m s v post) : CpiRunWithin Q m s v post := by
  induction h with
  | free hf hr hh => exact .free hf hr hh
  | invoke hw hr hh => exact .invoke (hImp _ _ hw) hr hh
  | bind _ _ ih1 ih2 => exact .bind ih1 ih2
theorem cpiRunWithin_free_bind {P : (UInt64 → UInt8) → CpiInvocation → Prop} {α β : Type} {m : SolanaM α}
    {f : α → SolanaM β} {s mid post : SvmState} {a : α} {b : β} (hf : CpiHandlerFree m) (hm : m s = .ok a mid)
    (hh : mid.cpiHandler = s.cpiHandler) (hnext : CpiRunWithin P (f a) mid b post) :
    CpiRunWithin P (m >>= f) s b post := .bind (.free hf hm hh) hnext
theorem cpiHandler_eq_of_free {α : Type} {m : SolanaM α} {s t : SvmState} {v : α} (hf : CpiHandlerFree m)
    (hm : m s = .ok v t) : t.cpiHandler = s.cpiHandler := by
  have h := hf s.cpiHandler s t v hm
  have hs : { s with cpiHandler := s.cpiHandler } = s := by
    cases s
    rfl
  rw [hs, hm] at h
  exact (congrArg SvmState.cpiHandler (SvmStep.ok.inj h).2.symm).symm
theorem sysInvokeSignedC_cpiHandler {ix infos n seeds ns rc : UInt64} {s t : SvmState}
    (h : sysInvokeSignedC ix infos n seeds ns s = .ok rc t) : t.cpiHandler = s.cpiHandler := by
  unfold sysInvokeSignedC at h
  dsimp only at h
  repeat first | split at h | contradiction
  all_goals cases h
  all_goals rfl
theorem cpiFree_log64 (a b c d e : UInt64) : CpiHandlerFree (log64 a b c d e) := cpiFree_step _ fun _ _ => rfl
theorem cpiFree_zeroWords (base off count : Ptr) : CpiHandlerFree (CPI.zeroWords base off count) := by
  induction off, count using CPI.zeroWords.induct with
  | case1 off n hn =>
    rw [CPI.zeroWords, dite_eq_left hn]
    cpi_free
  | case2 off n hn ih =>
    rw [CPI.zeroWords, dite_eq_right hn]
    exact cpiFree_bind (by cpi_free) fun _ => ih
theorem inAccMem_of_slot {s0 : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s0 ACC_MEM_LO specs ixLen) (hLen : 10 ≤ specs.length)
    (hNd : ∀ k : Fin 10, (specs[k.val]'(by omega)).isDup = false) (k : Fin 10) :
    WireAuto.CpiBufAuto.inAccMem (accPtr ACC_MEM_LO specs k.val) 88 := by
  have hb := nonDup_slot_bounds hv (k := k.val) (by omega) (hNd k)
  dsimp only at hb
  rw [hb.2.2.1] at hb
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  exact ⟨by omega, by omega⟩

theorem memReadPubkey_of_scratch {s u : SvmState} {buf p : Ptr}
    (hSc : CpiScratchFrame buf s.stackSp s u) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hp : ACC_MEM_LO.toNat ≤ p.toNat) (hnw : p.toNat + 32 ≤ 2 ^ 64) : memReadPubkey u.mem p = readPubkey s p := by
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have eqW (c : UInt64) (hc : c.toNat + 8 ≤ 32) : u.readU64 (p + c) = s.readU64 (p + c) :=
    have hpc := u64_add_toNat_noWrap (a := p) (b := c) (by omega)
    readU64_eq_of_memEqRange (by omega) fun y hy => hSc.outside y (Or.inr (by
      unfold inSpan at hy
      omega))
  have h0 : u.readU64 p = s.readU64 p := by simpa only [u64_add_0] using eqW 0 (by decide)
  unfold memReadPubkey readPubkey
  simp only [memReadU64_eq_readU64, h0, eqW 8 (by decide), eqW 16 (by decide), eqW 24 (by decide)]

theorem slot_keyPtr_memReadPubkey_of_scratch {s0 s u : SvmState} {specs : List SerializedAccSpec}
    {ixLen : UInt64} {buf : Ptr} {k : Fin 10} (hv : ValidSerializedInput s0 ACC_MEM_LO specs ixLen)
    (hLen : 10 ≤ specs.length) (hNd : ∀ j : Fin 10, (specs[j.val]'(by omega)).isDup = false)
    (hSc : CpiScratchFrame buf s.stackSp s u) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO specs k.val)) = (specs[k.val]'(by omega)).key) :
    memReadPubkey u.mem (AccountView.keyPtr (accPtr ACC_MEM_LO specs k.val)) = (specs[k.val]'(by omega)).key := by
  have hB := nonDup_slot_bounds hv (k := k.val) (by omega) (hNd k)
  dsimp only at hB
  have hKey8 : ABI.accKeyOffset.toNat = 8 := rfl
  have hKp := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO specs k.val) (b := ABI.accKeyOffset) (by omega)
  rw [AccountView.keyPtr] at hK ⊢
  rw [memReadPubkey_of_scratch hSc hHi (by omega) (by omega), hK]

private theorem expectedInfo_disj_slot4 {s0 s : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s0 ACC_MEM_LO specs ixLen) (hLen : 10 ≤ specs.length)
    (hNd4 : (specs[4]'(by omega)).isDup = false) {k : Nat} (hk : k < 10) (hne : k ≠ 4)
    (hNdk : (specs[k]'(by omega)).isDup = false)
    (hDl4 : s.readU64 (accPtr ACC_MEM_LO specs 4 + ABI.accDataLenOffset) = (specs[4]'(by omega)).dataLen)
    (hDlk : s.readU64 (accPtr ACC_MEM_LO specs k + ABI.accDataLenOffset) = (specs[k]'(by omega)).dataLen)
    {ip ip4 : Ptr} (hip : ip.toNat + 24 ≤ STACK_MEM_HI.toNat) :
    let mi := expectedCpiInfo s ip4 (accPtr ACC_MEM_LO specs 4)
    let info := expectedCpiInfo s ip (accPtr ACC_MEM_LO specs k)
    spansDisjoint info.dataPtr info.dataLen mi.dataPtr mi.dataLen ∧
    spansDisjoint info.ownerPtr 32 mi.dataPtr mi.dataLen ∧ spansDisjoint info.lamportsPtr 8 mi.dataPtr mi.dataLen ∧
    spansDisjoint (info.lamportsPtr + 8) 8 mi.dataPtr mi.dataLen ∧
    spansDisjoint (info.infoPtr + 16) 8 mi.dataPtr mi.dataLen := by
  have h4 := nonDup_slot_bounds hv (k := 4) (by omega) hNd4
  have hkb := nonDup_slot_bounds hv (k := k) (by omega) hNdk
  have hD := slot_disj_other hv (i := 4) (j := k) (by omega) (by omega) hne.symm
  dsimp only at h4 hkb
  rw [h4.2.2.1] at h4
  rw [hkb.2.2.1] at hkb
  have hAdd (p off : UInt64) (hFit : p.toNat + off.toNat < 2 ^ 64) := u64_add_toNat_noWrap hFit
  have hC : (8 : UInt64).toNat = 8 ∧ (16 : UInt64).toNat = 16 ∧ (32 : UInt64).toNat = 32 ∧
      ABI.accOwnerOffset.toNat = 40 ∧ ABI.accLamportsOffset.toNat = 72 ∧
      ABI.accDataOffset.toNat = 88 ∧ STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  unfold expectedCpiInfo spansDisjoint AccountView.dataPtr AccountView.ownerPtr
  dsimp only
  rw [hDl4, hDlk, hAdd _ ABI.accDataOffset (by omega), hAdd _ ABI.accDataOffset (by omega),
    hAdd _ ABI.accOwnerOffset (by omega), hAdd _ ABI.accLamportsOffset (by omega),
    hAdd _ 8 (by
      rw [hAdd _ ABI.accLamportsOffset (by omega), hC.2.2.2.2.1, hC.1]
      omega),
    hAdd _ ABI.accLamportsOffset (by omega), hAdd ip 16 (by omega),
    hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2.1, hC.2.2.2.2.2.1]
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem wf_of_seven_slots {s0 s u : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s0 ACC_MEM_LO specs ixLen) (hLen : 10 ≤ specs.length)
    (hNd : ∀ k : Fin 10, (specs[k.val]'(by omega)).isDup = false)
    (hKeyNe : (specs[3]'(by omega)).key ≠ (specs[4]'(by omega)).key) (hDl : ∀ k : Fin 10,
      s.readU64 (accPtr ACC_MEM_LO specs k.val + ABI.accDataLenOffset) = (specs[k.val]'(by omega)).dataLen)
    (hKey3 : memReadPubkey u.mem (AccountView.keyPtr (accPtr ACC_MEM_LO specs 3)) = (specs[3]'(by omega)).key)
    (hKey4 : memReadPubkey u.mem (AccountView.keyPtr (accPtr ACC_MEM_LO specs 4)) = (specs[4]'(by omega)).key)
    {j2 : Fin 10} (hj2 : j2.val ≠ 4) {call : CpiCallArgs} {prog : AccountView} {buf : Ptr}
    (hBuf : buf.toNat + 560 ≤ STACK_MEM_HI.toNat) (hWire : CpiInvokeSpec s u call prog ⟨buf + 544, 9⟩
      [(accPtr ACC_MEM_LO specs 3, 1, 0), (accPtr ACC_MEM_LO specs 4, 1, 0), (accPtr ACC_MEM_LO specs j2.val, 0, 1),
       (accPtr ACC_MEM_LO specs 5, 1, 0), (accPtr ACC_MEM_LO specs 6, 0, 0), (accPtr ACC_MEM_LO specs 7, 1, 0),
       (accPtr ACC_MEM_LO specs 8, 0, 0)]
      [accPtr ACC_MEM_LO specs 3, accPtr ACC_MEM_LO specs 4, accPtr ACC_MEM_LO specs j2.val,
       accPtr ACC_MEM_LO specs 5, accPtr ACC_MEM_LO specs 6, accPtr ACC_MEM_LO specs 7, accPtr ACC_MEM_LO specs 8]) :
    WellFormedCorePoolCpi u.mem (call.inv u) := by
  have hC : STACK_MEM_HI.toNat < 2 ^ 64 ∧ (544 : UInt64).toNat = 544 ∧ (8 : UInt64).toNat = 8 ∧
      ABI.accLamportsOffset.toNat = 72 ∧ ABI.accDataOffset.toNat = 88 ∧ (56 : UInt64).toNat = 56 := by decide
  refine ⟨by
      rw [hWire.dataPtr, u64_add_toNat_noWrap (by omega), hC.2.1]
      omega, fun mi hMi => ?_⟩
  have h4 := nonDup_slot_bounds hv (k := 4) (by omega) (hNd ⟨4, by decide⟩)
  dsimp only at h4
  rw [h4.2.2.1] at h4
  have hMiEq : mi = expectedCpiInfo s (call.infosPtr + 56) (accPtr ACC_MEM_LO specs 4) := by
    unfold AbstractInsuranceSpecs.cpiMetaInfo resolveCpiInfo resolveKey at hMi
    rw [hWire.metas, hWire.infos] at hMi
    simp only [expectedCpiMetasList, expectedCpiMeta, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.bind_some, expectedCpiInfosList, List.find?_cons, cpiInfoKey, expectedCpiInfo, beq_self_eq_true] at hMi
    split at hMi
    · exact absurd (@LawfulBEq.eq_of_beq Pubkey instBEqOfDecidableEq _ _ _ ‹_›) (hKey3 ▸ hKey4 ▸ hKeyNe)
    · exact (Option.some.inj hMi).symm
  subst hMiEq
  have hEnd := hWire.infosEnd
  simp only [List.length_cons, List.length_nil] at hEnd
  have hSlot (k : Fin 10) (hk : k.val ≠ 4) {ip : Ptr} (hip : ip.toNat + 24 ≤ STACK_MEM_HI.toNat) :=
    expectedInfo_disj_slot4 hv hLen (hNd ⟨4, by decide⟩) k.isLt hk (hNd k) (hDl ⟨4, by decide⟩) (hDl k)
      (ip4 := call.infosPtr + 56) hip
  have hAt (n : Nat) (hn : n < 7) : (call.infosPtr + UInt64.ofNat (56 * n)).toNat + 24 ≤ STACK_MEM_HI.toNat := by
    rw [u64_add_ofNat_toNat_noWrap (by omega)]
    omega
  have hDl4 := hDl ⟨4, by decide⟩
  refine ⟨by
      dsimp only [expectedCpiInfo] at hDl4 ⊢
      rw [hDl4, AccountView.dataPtr, u64_add_toNat_noWrap (by omega), hC.2.2.2.2.1]
      omega,
    by
      unfold expectedCpiInfo spansDisjoint
      dsimp only
      rw [u64_add_toNat_noWrap (by omega), hC.2.2.2.1, AccountView.dataPtr,
        u64_add_toNat_noWrap (by omega), hC.2.2.2.2.1, hC.2.2.1]
      omega, fun info hMem hNe => ?_⟩
  rw [hWire.infos] at hMem
  simp only [expectedCpiInfosList, List.mem_cons, List.not_mem_nil, or_false, u64_add_assoc] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hSlot ⟨3, by decide⟩ (by decide) (by omega)
  · exact absurd rfl hNe
  · exact hSlot j2 hj2 (hAt 2 (by decide))
  · exact hSlot ⟨5, by decide⟩ (by decide) (hAt 3 (by decide))
  · exact hSlot ⟨6, by decide⟩ (by decide) (hAt 4 (by decide))
  · exact hSlot ⟨7, by decide⟩ (by decide) (hAt 5 (by decide))
  · exact hSlot ⟨8, by decide⟩ (by decide) (hAt 6 (by decide))
end Percolator.Verify.AbstractAuthenticModuleCpiStage
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractAuthenticModuleCpiStage."
