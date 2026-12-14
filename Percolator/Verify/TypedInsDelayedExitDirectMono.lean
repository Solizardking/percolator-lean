import Percolator.Verify.TypedInsDelayedExitDirectAccounts
import LeanSVM.Verify.Hygiene

/-!
# Direct-Mode `WdHyps` & `CorePoolCpiPremises` Monotonicity Helpers (Issue #148)

Transports flat initial-state facts (`CorePoolCpiPremises 0` and market checks) across the
pre-CPI write footprint `Wfoot receipt.dataPtr pool.dataPtr` to construct `WdHyps 0` in
`.direct` CPI mode (`linkedCalleeProgs = []`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsDelayedExitDirectMono

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
  LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)
open Percolator Percolator.Core Percolator.InsuranceModule
  Percolator.Verify.TypedInsCpiForward Percolator.Verify.TypedInsWithdrawExists
  Percolator.Verify.TypedInsWithdrawPayment Percolator.Verify.TypedCoreCpiDischarge
  Percolator.Verify.TypedInsDelayedExitDirectAccounts

theorem clear_of_wfoot_disj {rData pData p : Ptr} {n : Nat} (hp : inAccMem p n)
    (hRec : p.toNat + n ≤ rData.toNat ∨ rData.toNat + 136 ≤ p.toNat)
    (hPool : p.toNat + n ≤ (pData + InsPoolOff.totalShares).toNat ∨
      (pData + InsPoolOff.totalShares).toNat + 8 ≤ p.toNat) :
    Clear (Wfoot rData pData) p n := by
  refine ⟨hp, fun x hx hw => ?_⟩
  unfold inSpanNat at hx
  rcases hw with hr | hpo
  · unfold inSpanNat at hr
    omega
  · unfold inSpan at hpo
    have h8 : (8 : UInt64).toNat = 8 := rfl
    omega

/-- Span-unchanged predicate over a `Nat`-length window `[p, p + n)`. -/
abbrev MemKeep (s t : SvmState) (p : Ptr) (n : Nat) : Prop :=
  ∀ x : Ptr, inSpanNat p n x → t.mem x = s.mem x

theorem memKeep_of_clear {s t : SvmState} {W : Ptr → Prop} {p : Ptr} {n : Nat}
    (hMem : MemStackOr s t W) (c : Clear W p n) : MemKeep s t p n := fun x hx =>
  hMem x (c.notStack hx)

theorem rd8_u {s t : SvmState} {p : Ptr} {n : Nat} (h : MemKeep s t p n) (hNW : p.toNat + n < 2 ^ 64)
    {off : UInt64} (ho : off.toNat < n) : t.mem (p + off) = s.mem (p + off) := by
  have hA : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  exact h (p + off) ⟨by omega, by omega⟩

theorem rd32_u {s t : SvmState} {p : Ptr} {n : Nat} (h : MemKeep s t p n) (hNW : p.toNat + n < 2 ^ 64)
    {off : UInt64} (ho : off.toNat + 4 ≤ n) : t.readU32 (p + off) = s.readU32 (p + off) := by
  have hA : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  refine readU32_eq_of_memEqRange (by omega) fun x hx => h x (by
    unfold inSpan at hx
    have : (4 : UInt64).toNat = 4 := rfl
    exact ⟨by omega, by omega⟩)

theorem rd64_u {s t : SvmState} {p : Ptr} {n : Nat} (h : MemKeep s t p n) (hNW : p.toNat + n < 2 ^ 64)
    {off : UInt64} (ho : off.toNat + 8 ≤ n) : t.readU64 (p + off) = s.readU64 (p + off) := by
  have hA : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  refine readU64_eq_of_memEqRange (by omega) fun x hx => h x (by
    unfold inSpan at hx
    have : (8 : UInt64).toNat = 8 := rfl
    exact ⟨by omega, by omega⟩)

theorem rdPk_u {s t : SvmState} {p : Ptr} {n : Nat} (h : MemKeep s t p n) (hNW : p.toNat + n < 2 ^ 64)
    {off : UInt64} (ho : off.toNat + 32 ≤ n) : readPubkey t (p + off) = readPubkey s (p + off) := by
  have hA : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  refine readPubkey_eq_of_memEqRange (by omega) fun x hx => h x (by
    unfold inSpan at hx
    have : (32 : UInt64).toNat = 32 := rfl
    exact ⟨by omega, by omega⟩)

private theorem pairwise_disj_congr {s P : SvmState} {l : List AccountView}
    (hLen : ∀ a ∈ l, P.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset))
    (hPw : l.Pairwise fun a b =>
      a.toNat + 88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat ≤ b.toNat ∨
      b.toNat + 88 + (s.readU64 (b + ABI.accDataLenOffset)).toNat ≤ a.toNat) :
    l.Pairwise fun a b =>
      a.toNat + 88 + (P.readU64 (a + ABI.accDataLenOffset)).toNat ≤ b.toNat ∨
      b.toNat + 88 + (P.readU64 (b + ABI.accDataLenOffset)).toNat ≤ a.toNat := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    rcases List.pairwise_cons.mp hPw with ⟨hx, hxs⟩
    refine List.pairwise_cons.mpr ⟨fun y hy => ?_, ih (fun a ha => hLen a (List.mem_cons_of_mem _ ha)) hxs⟩
    rw [hLen x List.mem_cons_self, hLen y (List.mem_cons_of_mem _ hy)]
    exact hx y hy

/-- Transport `CorePoolCpiPremises 0` from initial state `s` to `P` when every relevant account span
    is unchanged between `s` and `P`. -/
theorem corePoolCpiPremises_direct_mono {s P : SvmState}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView} {amount : UInt64}
    (hCfg : SameCfg s P)
    (C : CorePoolCpiPremises 0 s percProg dex mkt pool destTok mint vault tokProg amount)
    (hPerc : MemKeep s P percProg 88) (hPercMem : inAccMem percProg 88)
    (hPoolHdr : MemKeep s P pool 88)
    (hAcc6 : ∀ a ∈ [dex, mkt, destTok, mint, vault, tokProg],
      MemKeep s P a (88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat)) :
    CorePoolCpiPremises 0 P percProg dex mkt pool destTok mint vault tokProg amount := by
  have hHdr7 : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], MemKeep s P a 88 := fun a ha => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    case inr.inr.inl => exact hPoolHdr
    all_goals exact fun x hx => hAcc6 a (by simp) x ⟨hx.1, Nat.lt_of_lt_of_le hx.2 (by omega)⟩
  have hK7 : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], accKey P a = accKey s a := fun a ha =>
    rdPk_u (hHdr7 a ha) (C.mems a ha).2 (off := ABI.accKeyOffset) (by decide)
  have hO7 : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], accOwner P a = accOwner s a := fun a ha =>
    rdPk_u (hHdr7 a ha) (C.mems a ha).2 (off := ABI.accOwnerOffset) (by decide)
  have hL7 : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg],
      P.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset) := fun a ha =>
    rd64_u (hHdr7 a ha) (C.mems a ha).2 (off := ABI.accDataLenOffset) (by decide)
  have hPK : accKey P percProg = accKey s percProg := rdPk_u hPerc hPercMem.2 (off := ABI.accKeyOffset) (by decide)
  have hDat : ∀ a ∈ [dex, mkt, destTok, mint, vault, tokProg],
      ∀ (sz : Nat), s.readU64 (a + ABI.accDataLenOffset) = UInt64.ofNat sz → sz < 2 ^ 64 →
      MemKeep s P (AccountView.dataPtr a) sz ∧ (AccountView.dataPtr a).toNat + sz < 2 ^ 64 := by
    intro a ha sz hSz hLt
    have ha7 : a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg] := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha ⊢
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp
    have hM := C.mems a ha7
    have hD := dataPtr_toNat_of_lt (a := a) hM.2
    have hL := (C.lens a ha7).1
    have hU64 : UInt64.size = 2 ^ 64 := rfl
    have hSzN : (s.readU64 (a + ABI.accDataLenOffset)).toNat = sz := by
      rw [hSz]
      exact UInt64.toNat_ofNat_of_lt (by omega)
    exact ⟨fun x hx => hAcc6 a ha x (by
      unfold inSpanNat at hx
      exact ⟨by omega, by omega⟩), by omega⟩
  obtain ⟨uDex, nDex⟩ := hDat dex (by simp) 136 C.dexLen (by decide)
  obtain ⟨uMkt, nMkt⟩ := hDat mkt (by simp) 464 C.mktLen (by decide)
  obtain ⟨uMnt, nMnt⟩ := hDat mint (by simp) 82 C.mintSz (by decide)
  obtain ⟨uVlt, nVlt⟩ := hDat vault (by simp) 165 C.vaultSz (by decide)
  obtain ⟨uDst, nDst⟩ := hDat destTok (by simp) 165 C.destSz (by decide)
  exact
    { txAlloc := hCfg.alloc.symm ▸ C.txAlloc
      mems := C.mems
      nodup := List.map_congr_left hK7 ▸ C.nodup
      lens := fun a ha => (hL7 a ha).symm ▸ C.lens a ha
      slotsDisj := pairwise_disj_congr hL7 C.slotsDisj
      dexOwn := (hO7 dex (by simp)).trans (C.dexOwn.trans hPK.symm)
      dexLen := (hL7 dex (by simp)).trans C.dexLen
      dexMagic := (rd32_u uDex nDex (off := DexOff.magic) (by decide)).trans C.dexMagic
      dexMint := ((hK7 mint (by simp)).trans C.dexMint).trans
        (rdPk_u uDex nDex (off := DexOff.quoteMint) (by decide)).symm
      dexVault := ((hK7 vault (by simp)).trans C.dexVault).trans
        (rdPk_u uDex nDex (off := DexOff.vaultPda) (by decide)).symm
      mktOwn := (hO7 mkt (by simp)).trans (C.mktOwn.trans hPK.symm)
      mktLen := (hL7 mkt (by simp)).trans C.mktLen
      mktMagic := (rd32_u uMkt nMkt (off := MktOff.magic) (by decide)).trans C.mktMagic
      mktDex := ((hK7 dex (by simp)).trans C.mktDex).trans
        (rdPk_u uMkt nMkt (off := MktOff.dex) (by decide)).symm
      authNZ := (rdPk_u uMkt nMkt (off := poolAuthOff 0) (by decide)).symm ▸ C.authNZ
      authEq := ((hK7 pool (by simp)).trans C.authEq).trans
        (rdPk_u uMkt nMkt (off := poolAuthOff 0) (by decide)).symm
      amtPos := C.amtPos
      cashGe := (rd64_u uMkt nMkt (off := poolCashOff 0) (by decide)).symm ▸ C.cashGe
      totGe := (rd64_u uDex nDex (off := DexOff.totalInsurance) (by decide)).symm ▸ C.totGe
      vBalGe := (rd64_u uDex nDex (off := DexOff.vaultBalance) (by decide)).symm ▸ C.vBalGe
      tokId := (hK7 tokProg (by simp)).trans C.tokId
      vaultSz := (hL7 vault (by simp)).trans C.vaultSz
      mintSz := (hL7 mint (by simp)).trans C.mintSz
      destSz := (hL7 destTok (by simp)).trans C.destSz
      vaultOwn := (hO7 vault (by simp)).trans C.vaultOwn
      mintOwn := (hO7 mint (by simp)).trans C.mintOwn
      destOwn := (hO7 destTok (by simp)).trans C.destOwn
      mintInit := (rd8_u uMnt nMnt (off := 45) (by decide)).trans C.mintInit
      mintDec := (rd8_u uMnt nMnt (off := 44) (by decide)).trans
        (C.mintDec.trans (rd8_u uDex nDex (off := DexOff.decimals) (by decide)).symm)
      vaultInit := (rd8_u uVlt nVlt (off := 108) (by decide)).trans C.vaultInit
      destInit := (rd8_u uDst nDst (off := 108) (by decide)).trans C.destInit
      vaultMint := by
        have h := rdPk_u uVlt nVlt (off := 0) (by decide)
        rw [UInt64.add_zero] at h
        rw [h, hK7 mint (by simp)]
        exact C.vaultMint
      destMint := by
        have h := rdPk_u uDst nDst (off := 0) (by decide)
        rw [UInt64.add_zero] at h
        rw [h, hK7 mint (by simp)]
        exact C.destMint
      vaultNN := (rd32_u uVlt nVlt (off := 109) (by decide)).trans C.vaultNN
      destNN := (rd32_u uDst nDst (off := 109) (by decide)).trans C.destNN
      vaultAuth := ((rdPk_u uVlt nVlt (off := 32) (by decide)).trans C.vaultAuth).trans
        (hK7 vault (by simp)).symm
      noDel := by
        rw [rd32_u uVlt nVlt (off := 72) (by decide), rdPk_u uVlt nVlt (off := 76) (by decide),
          hK7 vault (by simp)]
        exact C.noDel
      debit := by
        change amount.toNat ≤ (P.readU64 (AccountView.dataPtr vault + 64)).toNat
        rw [rd64_u uVlt nVlt (off := 64) (by decide)]
        exact C.debit
      credit := by
        change (P.readU64 (AccountView.dataPtr destTok + 64)).toNat + amount.toNat < 2 ^ 64
        rw [rd64_u uDst nDst (off := 64) (by decide)]
        exact C.credit
      pda := by
        rw [rd8_u uDex nDex (off := DexOff.vaultBump) (by decide), hK7 dex (by simp),
          hK7 vault (by simp), hPK]
        exact C.pda
      offCurve := (hK7 vault (by simp)).symm ▸ C.offCurve }

theorem wdMarket_of_flat {s t : SvmState} {percProg mkt pool : AccountView} {ins : UInt64}
    (hMktHdr : inAccMem mkt 88) (hMktMem : inAccMem (AccountView.dataPtr mkt) MktOff.size.toNat)
    (hPoolMem : inAccMem (AccountView.dataPtr pool) 168) (hPercMem : inAccMem percProg 88)
    (hMktOwn : readPubkey s (AccountView.ownerPtr mkt) = readPubkey s percProg.keyPtr)
    (hMktLen : MktOff.size ≤ s.readU64 (mkt + ABI.accDataLenOffset))
    (hMktMag : s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET)
    (hMktId : s.readU64 (AccountView.dataPtr mkt + MktOff.marketId) =
      s.readU64 (AccountView.dataPtr pool + InsPoolOff.marketId))
    (hMktCash : s.readU64 (AccountView.dataPtr mkt + poolCashOff 0) = ins)
    (hMem : MemStackOr s t (fun _ => False)) :
    wdIns 0 percProg mkt (AccountView.dataPtr pool) t = .ok ins t := by
  have uM := memKeep_of_clear hMem (⟨hMktHdr, fun _ _ h => h⟩ : Clear (fun _ => False) mkt 88)
  have uD := memKeep_of_clear hMem
    (⟨hMktMem, fun _ _ h => h⟩ : Clear (fun _ => False) (AccountView.dataPtr mkt) MktOff.size.toNat)
  have uP := memKeep_of_clear hMem
    (⟨hPoolMem, fun _ _ h => h⟩ : Clear (fun _ => False) (AccountView.dataPtr pool) 168)
  have uK := memKeep_of_clear hMem (⟨hPercMem, fun _ _ h => h⟩ : Clear (fun _ => False) percProg 88)
  have own : readPubkey t (AccountView.ownerPtr mkt) = readPubkey t percProg.keyPtr := by
    change readPubkey t (mkt + ABI.accOwnerOffset) = readPubkey t (percProg + ABI.accKeyOffset)
    rw [rdPk_u uM hMktHdr.2 (off := ABI.accOwnerOffset) (by decide),
      rdPk_u uK hPercMem.2 (off := ABI.accKeyOffset) (by decide)]
    exact hMktOwn
  have hOwn : pubkeyEq (AccountView.ownerPtr mkt) percProg.keyPtr t = .ok true t :=
    (pubkeyEq_ok_iff ..).mpr ⟨by simp [own], rfl⟩
  unfold wdIns
  rw [bind_run hOwn]
  simp only [AccountView.dataLen, loadU32, loadU64, rawLoadU32, rawLoadU64, bind, SolanaM.bind, pure,
    rd64_u uM hMktHdr.2 (off := ABI.accDataLenOffset) (by decide),
    rd32_u uD hMktMem.2 (off := MktOff.magic) (by decide),
    rd64_u uD hMktMem.2 (off := MktOff.marketId) (by decide),
    rd64_u uP hPoolMem.2 (off := InsPoolOff.marketId) (by decide),
    hMktMag, hMktId]
  simp [hMktLen, rd64_u uD hMktMem.2 (off := poolCashOff 0) (by decide), hMktCash]

#print axioms corePoolCpiPremises_direct_mono
#print axioms wdMarket_of_flat

end Percolator.Verify.TypedInsDelayedExitDirectMono

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsDelayedExitDirectMono."
