import Percolator.Verify.AbstractIncClaimMintStage

/-!
# SPL Token v1 `MintTo` Data-Length & Handler Discharge Helpers

Auxiliary lemmas connecting `MintStaged` to `defaultCpiHandler` and `cpiDataLensValid`, plus the
above-stack readback helpers and the header/`mintToWrites` disjointness fact.
-/

namespace Percolator.Verify.AbstractIncClaimMintCpiAux

open LeanSVM LeanSVM.Verify
open LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator.Verify.AbstractIncClaimMintStage

theorem cpiDataLensValid_of_mintTo {pre : SvmState} {proposed : Ptr → UInt8}
    {inv : CpiInvocation} {mint dst auth : AccountView} {mi di ai : CpiAccountInfo}
    (hInfos : inv.infos = [mi, di, ai])
    (hMetas : decodeCpiMetas pre.mem inv.metasPtr inv.metasLen.toNat =
      [⟨mint.keyPtr, true, false⟩, ⟨dst.keyPtr, true, false⟩, ⟨auth.keyPtr, false, true⟩])
    (hMiLen : mi.dataLen = 82) (hDiLen : di.dataLen = 165)
    (hMiSlot : memReadU64 pre.mem (mi.lamportsPtr + 8) = 82)
    (hDiSlot : memReadU64 pre.mem (di.lamportsPtr + 8) = 165)
    (hMiInfo : memReadU64 proposed (mi.infoPtr + 16) = 82)
    (hDiInfo : memReadU64 proposed (di.infoPtr + 16) = 165)
    (hMiSlotP : memReadU64 proposed (mi.lamportsPtr + 8) = 82)
    (hDiSlotP : memReadU64 proposed (di.lamportsPtr + 8) = 165)
    (hAiNeM : memEq32 pre.mem ai.keyPtr mint.keyPtr = false)
    (hAiNeD : memEq32 pre.mem ai.keyPtr dst.keyPtr = false) :
    cpiDataLensValid pre.mem proposed inv inv.infos = true := by
  have hAiNoWr : cpiMetaAllowsWrite pre.mem inv ai = false := by
    unfold cpiMetaAllowsWrite
    split
    · rfl
    · simp only [hMetas, List.any_cons, List.any_nil, hAiNeM, hAiNeD, Bool.and_false, Bool.false_and, Bool.or_false]
  rw [hInfos, cpiDataLensValid]
  simp +decide only [List.all_cons, List.all_nil, hMiLen, hDiLen, hMiSlot, hDiSlot, hMiInfo, hDiInfo, hMiSlotP,
    hDiSlotP, hAiNoWr, beq_self_eq_true, Bool.not_false, Bool.true_or, ↓reduceIte, decide_true, Bool.and_self,
    ite_self]

theorem rdU64_abv {s pre : SvmState} (hAbv : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → pre.mem x = s.mem x)
    {p : Ptr} (h1 : STACK_MEM_HI.toNat ≤ p.toNat) (h2 : p.toNat + 8 ≤ 2 ^ 64) :
    memReadU64 pre.mem p = s.readU64 p :=
  (memReadU64_eq_readU64 ..).trans (readU64_eq_of_memEqRange h2 fun x hx => hAbv x (Nat.le_trans h1 hx.1))

theorem rdU32_abv {s pre : SvmState} (hAbv : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → pre.mem x = s.mem x)
    {p : Ptr} (h1 : STACK_MEM_HI.toNat ≤ p.toNat) (h2 : p.toNat + 4 ≤ 2 ^ 64) :
    memReadU32 pre.mem p = s.readU32 p :=
  (memReadU32_eq_readU32 ..).trans (readU32_eq_of_memEqRange h2 fun x hx => hAbv x (Nat.le_trans h1 hx.1))

theorem rdPk_abv {s pre : SvmState} (hAbv : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → pre.mem x = s.mem x)
    {p : Ptr} (h1 : STACK_MEM_HI.toNat ≤ p.toNat) (h2 : p.toNat + 32 ≤ 2 ^ 64) :
    memReadPubkey pre.mem p = readPubkey s p :=
  (memReadPubkey_eq_readPubkey ..).trans (readPubkey_eq_of_memEqRange h2 fun x hx => hAbv x (Nat.le_trans h1 hx.1))

/-- Discharge `defaultCpiHandler pre.mem inv = (0, proposed)` and `mi`/`di` owner/len equations. -/
theorem mintStaged_handler_ok {s st pre : SvmState} {token mint dst auth : AccountView}
    {amount signers : UInt64}
    (inp : MintToInputs s token mint dst auth amount)
    (hFrame : MemStackOr s st (fun _ => False))
    (hSt : MintStaged s st pre token mint dst auth amount signers) :
    let buf := st.stackSp - 272
    let inv := (mintBufLayout buf signers mint dst auth).call.inv pre
    let mi := expectedCpiInfo st (buf + 88) mint
    let di := expectedCpiInfo st (buf + 88 + 56) dst
    let sup := s.readU64 (AccountView.dataPtr mint + 36)
    let dstAmt := s.readU64 (AccountView.dataPtr dst + 64)
    let proposed := memWriteU64 (memWriteU64 pre.mem (AccountView.dataPtr mint + 36) (sup + amount))
      (AccountView.dataPtr dst + 64) (dstAmt + amount)
    defaultCpiHandler pre.mem inv = (0, proposed) ∧ mi.dataLen = 82 ∧ di.dataLen = 165 ∧
    memEq32 pre.mem mi.ownerPtr inv.progKeyPtr = true ∧ memEq32 pre.mem di.ownerPtr inv.progKeyPtr = true ∧
    memReadU64 pre.mem (mi.dataPtr + 36) = sup ∧ memReadU64 pre.mem (di.dataPtr + 64) = dstAmt := by
  intro buf inv mi di sup dstAmt proposed
  have hMData := inAccMem_data (len := 82) inp.mintSpan
  have hDData := inAccMem_data (len := 165) inp.destSpan
  have hSupAddr := hMData.add_toNat (off := 36) (by decide)
  have hDstAddr := hDData.add_toNat (off := 64) (by decide)
  have hProgPtr : inv.progKeyPtr = AccountView.keyPtr token := (memReadU64_eq_readU64 ..).trans hSt.hdr.2.1
  have hDataPtr : inv.dataPtr = buf + 256 := (memReadU64_eq_readU64 ..).trans hSt.hdr.2.2.2.2.1
  have hDataLen : inv.dataLen = 9 := (memReadU64_eq_readU64 ..).trans hSt.hdr.2.2.2.2.2
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have h36 : (36 : UInt64).toNat = 36 := rfl
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have ⟨hT1, hT2⟩ := inp.tokenSpan
  have ⟨hM1, hM2⟩ := inp.mintSpan
  have ⟨hD1, hD2⟩ := inp.destSpan
  have ⟨hA1, hA2⟩ := inp.authoritySpan
  have ⟨hMD1, hMD2⟩ := hMData
  have ⟨hDD1, hDD2⟩ := hDData
  have hProgKey : memReadPubkey pre.mem inv.progKeyPtr = splTokenProgId := by
    have hTokKL := keyPtr_toNat_of_lt (a := token) (by omega)
    rw [hProgPtr]
    exact (rdPk_abv hSt.abv (by omega) (by omega)).trans inp.tokenKey
  have hAcc : ∀ (a : AccountView) (p : Ptr) (n : UInt64), STACK_MEM_HI.toNat ≤ a.toNat → a.toNat + 170 < 2 ^ 64 →
      s.readU64 (a + ABI.accDataLenOffset) = n → accOwner s a = splTokenProgId →
      (expectedCpiInfo st p a).dataLen = n ∧
      memEq32 pre.mem (expectedCpiInfo st p a).ownerPtr inv.progKeyPtr = true := fun a p n lo hi hn ho => by
    have hN : (a + ABI.accDataLenOffset).toNat = a.toNat + 80 := u64_add_toNat_noWrap (by omega)
    have hOL := ownerPtr_toNat_of_lt (a := a) (by omega)
    refine ⟨(readU64_eq_of_memEqRange (by omega) fun x ⟨hx1, _⟩ =>
      hFrame x fun hOr => hOr.elim (by omega) id).trans hn, ?_⟩
    rw [memEq32_iff_memReadPubkey, hProgKey]
    exact (rdPk_abv hSt.abv (p := AccountView.ownerPtr a) (by omega) (by omega)).trans ho
  have ⟨hMLen, hMOwn⟩ := hAcc mint (buf + 88) 82 hM1 hM2 inp.mintSize inp.mintOwner
  have ⟨hDLen, hDOwn⟩ := hAcc dst (buf + 88 + 56) 165 hD1 (by omega) inp.destSize inp.destOwner
  have hMAuth : memEq32 pre.mem (AccountView.dataPtr mint + 4) (AccountView.keyPtr auth) = true := by
    have hA4 := hMData.add_toNat (off := 4) (by decide)
    have hKL := keyPtr_toNat_of_lt (a := auth) (by omega)
    rw [memEq32_iff_memReadPubkey, rdPk_abv hSt.abv (by omega) (by omega), rdPk_abv hSt.abv (by omega) (by omega)]
    exact inp.mintAuth
  have hDMint : memEq32 pre.mem (AccountView.dataPtr dst) (AccountView.keyPtr mint) = true := by
    have hKL := keyPtr_toNat_of_lt (a := mint) (by omega)
    rw [memEq32_iff_memReadPubkey, rdPk_abv hSt.abv hDD1 (by omega), rdPk_abv hSt.abv (by omega) (by omega)]
    exact inp.destMint
  have hSupPre : memReadU64 pre.mem (mi.dataPtr + 36) = sup :=
    rdU64_abv hSt.abv (p := AccountView.dataPtr mint + 36) (by omega) (by omega)
  have hDstPre : memReadU64 pre.mem (di.dataPtr + 64) = dstAmt :=
    rdU64_abv hSt.abv (p := AccountView.dataPtr dst + 64) (by omega) (by omega)
  have hBr9 : pre.mem (buf + 256) :: memReadBytes pre.mem (buf + 256 + 1) 8 = 7 :: u64ToLeBytes amount := by
    simpa [u64ToLeBytes, memReadBytes] using hSt.br.2
  have hOp7 : pre.mem inv.dataPtr = 7 := hDataPtr ▸ (List.cons.inj hBr9).1
  have hAmtEq : memReadU64 pre.mem (inv.dataPtr + 1) = amount := by
    rw [hDataPtr]
    exact u64ToLeBytes_injective ((memReadBytes_8_eq_u64ToLeBytes ..).symm.trans (List.cons.inj hBr9).2)
  have h45 := hMData.add_toNat (off := 45) (by decide)
  have hMInit : pre.mem (AccountView.dataPtr mint + 45) = 1 := (hSt.abv _ (by omega)).trans inp.mintInitialized
  have hMOpt : memReadU32 pre.mem mi.dataPtr = 1 := (rdU32_abv hSt.abv hMD1 (by omega)).trans inp.mintAuthOpt
  have h108 := hDData.add_toNat (off := 108) (by decide)
  have hDInit : pre.mem (AccountView.dataPtr dst + 108) = 1 := (hSt.abv _ (by omega)).trans inp.destInitialized
  have hDef := defaultCpiHandler_splMintTo_ok hProgKey hDataLen hOp7 hAmtEq hSt.resolved
    hSt.w0 hSt.w1 hSt.s2 hMOwn hDOwn hMLen hDLen hMInit hMOpt hMAuth hDInit hDMint
    (hSupPre.symm ▸ inp.supplyFit) (hDstPre.symm ▸ inp.destFit)
  rw [hSupPre, hDstPre] at hDef
  exact ⟨hDef, hMLen, hDLen, hMOwn, hDOwn, hSupPre, hDstPre⟩

theorem miss_hdr_of_mintTo {mint dst a : AccountView}
    (hMint : inAccMem mint 170) (hDst : inAccMem dst 253) (hMD : spansDisjoint mint 170 dst 253)
    (hEq : a = mint ∨ a = dst) {x : Ptr}
    (hx : inSpan (a + ABI.accDataLenOffset) 8 x) (hW : mintToWrites mint dst x) : False := by
  have ⟨_, hM2⟩ := hMint
  have ⟨_, hD2⟩ := hDst
  have hMP := dataPtr_toNat_of_lt (a := mint) (by omega)
  have hDP := dataPtr_toNat_of_lt (a := dst) (by omega)
  have hSup := (inAccMem_data (len := 82) hMint).add_toNat (off := 36) (by decide)
  have hBal := (inAccMem_data (len := 165) hDst).add_toNat (off := 64) (by decide)
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h36 : (36 : UInt64).toNat = 36 := rfl
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h170 : (170 : UInt64).toNat = 170 := rfl
  have h253 : (253 : UInt64).toNat = 253 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  unfold spansDisjoint at hMD
  unfold inSpan at hx
  rcases hEq with rfl | rfl
  all_goals
    have hL : (a + ABI.accDataLenOffset).toNat = a.toNat + 80 := u64_add_toNat_noWrap (by omega)
    rcases hW with ⟨_, _⟩ | ⟨_, _⟩
    all_goals omega

end Percolator.Verify.AbstractIncClaimMintCpiAux

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncClaimMintCpiAux."
