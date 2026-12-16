import Percolator.Verify.AbstractCoreCpiGeom

/-! `CorePoolCpiPremises` is monotone along the module prefix frame. -/

namespace Percolator.Verify.AbstractCoreCpiDischarge

open LeanSVM
open LeanSVM.Verify
open LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.InsuranceModule
open Percolator.Verify.AbstractInsWithdrawExists

/-! ### Section 5: End-to-End #82-A Composition (`handleWithdrawK` / `Insurance` / `Buffer`) -/

theorem rd32 {s t : SvmState} {W : Ptr → Prop} {p : Ptr}
    (h : MemStackOr s t W) (c : Clear W p 4) : t.readU32 p = s.readU32 p :=
  DoStep.readU32_eq_of_mem_eq_outside (Nat.le_of_lt c.1.2) h fun _ hx hR => c.notStack hx hR

/-- Header readbacks (key, owner, data length, writable flag) of accounts clear of the write footprint. -/
theorem hdr_reads {s t : SvmState} {W : Ptr → Prop} {l : List AccountView} {n : Nat} (fr : MemStackOr s t W)
    (hn : 88 ≤ n) (c : ∀ a ∈ l, Clear W a n) (a : AccountView) (ha : a ∈ l) :
    accKey t a = accKey s a ∧ accOwner t a = accOwner s a ∧
    t.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset) ∧
    t.readU8 (a + ABI.accIsWritableOffset) = s.readU8 (a + ABI.accIsWritableOffset) :=
  ⟨rdPk fr ((c a ha).sub ABI.accKeyOffset 32 (Nat.le_trans (by decide) hn)),
    rdPk fr ((c a ha).sub ABI.accOwnerOffset 32 (Nat.le_trans (by decide) hn)),
    rd64 fr ((c a ha).sub ABI.accDataLenOffset 8 (Nat.le_trans (by decide) hn)),
    rd8 fr ((c a ha).sub ABI.accIsWritableOffset 1 (Nat.le_trans (by decide) hn))⟩

theorem mem6_to_mem7 {dex mkt pool destTok mint vault tokProg a : AccountView}
    (ha : a ∈ [dex, mkt, destTok, mint, vault, tokProg]) :
    a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg] := by
  grind

theorem clear_of_disj {rData pData p : Ptr} {n : Nat}
    (hp : inAccMem p n)
    (hRec : p.toNat + n ≤ rData.toNat ∨ rData.toNat + 136 ≤ p.toNat)
    (hPool : p.toNat + n ≤ (pData + InsPoolOff.totalShares).toNat ∨
      (pData + InsPoolOff.totalShares).toNat + 8 ≤ p.toNat) :
    Clear (Wfoot rData pData) p n := by
  refine ⟨hp, fun x hx hw => ?_⟩
  unfold Wfoot inSpanNat inSpan at *
  uomega

theorem clear_accData {W : Ptr → Prop} {a : AccountView} {s : SvmState} {len : Nat}
    (ha : Clear W a (88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat))
    (hLen : len ≤ (s.readU64 (a + ABI.accDataLenOffset)).toNat)
    {off : UInt64} {m : Nat} (ho : off.toNat + m ≤ len) :
    Clear W (AccountView.dataPtr a + off) m :=
  (ha.sub ABI.accDataOffset len (by uomega)).sub off m ho

section
variable {kind : UInt8} {s : SvmState}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView} {amount : UInt64} {rData : Ptr}
    (C : CorePoolCpiPremises kind s percProg dex mkt pool destTok mint vault tokProg amount)
    (hPoolMem : inAccMem (AccountView.dataPtr pool) 168)
    (hPoolLen : InsPoolOff.size ≤ s.readU64 (pool + ABI.accDataLenOffset))
    (hRecOut : ∀ a ∈ cpi7V dex mkt pool destTok mint vault tokProg,
      rData.toNat + 136 ≤ a.toNat ∨
      a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat ≤ rData.toNat)
    (hPoolOut : ∀ a ∈ [dex, mkt, destTok, mint, vault, tokProg],
      (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat + 8 ≤ a.toNat ∨
      a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat ≤ (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat)
include C hPoolMem hPoolLen hRecOut hPoolOut

theorem clear7_and_acc :
    (∀ a ∈ [dex, mkt, destTok, mint, vault, tokProg],
      Clear (Wfoot rData (AccountView.dataPtr pool)) a (88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat)) ∧
    (∀ a ∈ cpi7V dex mkt pool destTok mint vault tokProg, Clear (Wfoot rData (AccountView.dataPtr pool)) a 88) ∧
    Clear (Wfoot rData (AccountView.dataPtr pool)) (AccountView.dataPtr pool + InsPoolOff.cooldownSlots) 8 ∧
    Clear (Wfoot rData (AccountView.dataPtr pool)) (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots) 8 ∧
    Clear (Wfoot rData (AccountView.dataPtr pool)) (AccountView.dataPtr pool + InsPoolOff.bump) 1 := by
  have hP0 := C.mems pool (by simp)
  have hDpPool := dataPtr_toNat_of_lt (a := pool) hP0.2
  have hTotNW : (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat = pool.toNat + 104 := by
    have := hPoolMem.2
    rw [u64_add_toNat_noWrap (by uomega), hDpPool]
    rfl
  have hAcc6 : ∀ a ∈ [dex, mkt, destTok, mint, vault, tokProg],
      Clear (Wfoot rData (AccountView.dataPtr pool)) a
        (88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat) := fun a ha => by
    have ha7 := mem6_to_mem7 (pool := pool) ha
    have hMa := C.mems a ha7
    have := dataPtr_toNat_of_lt (a := a) hMa.2
    have := (C.lens a ha7).1
    exact clear_of_disj ⟨hMa.1, by uomega⟩
      ((hRecOut a ha7).elim Or.inr (fun _ => Or.inl (by uomega)))
      ((hPoolOut a ha).elim Or.inr (fun _ => Or.inl (by uomega)))
  have hAcc7 : ∀ a ∈ cpi7V dex mkt pool destTok mint vault tokProg,
      Clear (Wfoot rData (AccountView.dataPtr pool)) a 88 := fun a ha => by
    simp only [cpi7V, List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    case inr.inr.inl =>
      exact clear_of_disj hP0 ((hRecOut a (by simp)).elim Or.inr (fun _ => Or.inl (by uomega))) (Or.inl (by omega))
    all_goals simpa only [UInt64.add_zero] using (hAcc6 a (by simp)).sub 0 88 (by uomega)
  have := UInt64.le_iff_toNat_le.mp hPoolLen
  have hPoolSub : ∀ (off : UInt64) (sz : Nat), off.toNat + sz ≤ 168 → (off.toNat + sz ≤ 16 ∨ 24 ≤ off.toNat) →
      Clear (Wfoot rData (AccountView.dataPtr pool)) (AccountView.dataPtr pool + off) sz := fun off sz hFit _ => by
    have := hPoolMem.2
    have : (AccountView.dataPtr pool + off).toNat = pool.toNat + 88 + off.toNat := by
      rw [u64_add_toNat_noWrap (by omega), hDpPool]
    exact clear_of_disj (inAcc_sub hPoolMem off sz hFit)
      ((hRecOut pool (by simp)).elim (fun _ => Or.inr (by uomega)) (fun _ => Or.inl (by uomega))) (by omega)
  exact ⟨hAcc6, hAcc7,
    hPoolSub InsPoolOff.cooldownSlots 8 (by decide) (by decide),
    hPoolSub InsPoolOff.withdrawDelaySlots 8 (by decide) (by decide),
    hPoolSub InsPoolOff.bump 1 (by decide) (by decide)⟩

theorem corePoolCpiPremises_mono {P : SvmState}
    (hCfg : SameCfg s P) (hMem : MemStackOr s P (Wfoot rData (AccountView.dataPtr pool)))
    (hPercClr : Clear (Wfoot rData (AccountView.dataPtr pool)) percProg.keyPtr 32) :
    CorePoolCpiPremises kind P percProg dex mkt pool destTok mint vault tokProg amount := by
  obtain ⟨hAcc6, hAcc7, _, _, _⟩ := clear7_and_acc C hPoolMem hPoolLen hRecOut hPoolOut
  have hd := hdr_reads hMem (Nat.le_refl 88) hAcc7
  have hPercKey : accKey P percProg = accKey s percProg := rdPk hMem hPercClr
  have cd {v : AccountView} {off : UInt64} {m : Nat} (hv : v ∈ [dex, mkt, destTok, mint, vault, tokProg])
      (fit : off.toNat + m ≤ (s.readU64 (v + ABI.accDataLenOffset)).toNat) :
      Clear (Wfoot rData (AccountView.dataPtr pool)) (AccountView.dataPtr v + off) m :=
    clear_accData (hAcc6 v hv) (Nat.le_refl _) fit
  have m8 {p : Ptr} (h : Clear (Wfoot rData (AccountView.dataPtr pool)) p 1) : P.mem p = s.mem p := rd8 hMem h
  have dpk0 : ∀ v ∈ [dex, mkt, destTok, mint, vault, tokProg], 32 ≤ (s.readU64 (v + ABI.accDataLenOffset)).toNat →
      readPubkey P (AccountView.dataPtr v) = readPubkey s (AccountView.dataPtr v) := fun v hv fit => by
    simpa only [UInt64.add_zero] using rdPk hMem (cd (off := 0) hv fit)
  have bal : ∀ v ∈ [dex, mkt, destTok, mint, vault, tokProg],
      SPL_TOKEN_AMOUNT_OFF.toNat + 8 ≤ (s.readU64 (v + ABI.accDataLenOffset)).toNat →
      splBalance P v = splBalance s v := fun v hv fit => rd64 hMem (cd hv fit)
  obtain ⟨hAuFit, hCaFit, hTotFit⟩ := pool_off_fits kind
  have C' := C
  cases C'
  constructor
  case nodup => exact List.map_congr_left (fun a ha => (hd a ha).1) ▸ C.nodup
  case lens => exact fun a ha => (hd a ha).2.2.1.symm ▸ C.lens a ha
  case slotsDisj => exact pairwise_disj_cong (fun a ha => (hd a ha).2.2.1) C.slotsDisj
  all_goals first
    | simp (disch := first | exact cd (by simp) (by simp +decide only [*]) | simp | simp +decide only [*]) only [hd,
        hCfg.alloc, hPercKey, dpk0, bal, m8, rd32 hMem, rd64 hMem, rdPk hMem]
      with_reducible assumption
    | with_reducible assumption

end

end Percolator.Verify.AbstractCoreCpiDischarge

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreCpiDischarge."
