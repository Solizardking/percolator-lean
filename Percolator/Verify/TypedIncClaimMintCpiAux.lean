import Percolator.Verify.TypedIncClaimMintStage

/-!
# SPL Token v1 `MintTo` Data-Length & Handler Discharge Helpers

Auxiliary lemmas connecting `MintStaged` to `defaultCpiHandler`, `cpiDataLensValid`,
`cpiTotalDataIncrease = 0`, and `cpiAddrWritable` for `mintToWrites`.
-/

namespace Percolator.Verify.TypedIncClaimMintCpiAux

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiStaging
open Percolator.Verify.TypedIncClaimMintWire Percolator.Verify.TypedIncClaimMintStage

theorem mintWordAllowed {s : SvmState} {inv : CpiInvocation} {proposed : Ptr → UInt8}
    {i : CpiAccountInfo} {idx : Nat} {off sz : UInt64} {x : Ptr}
    (member : i ∈ inv.infos) (wr : cpiCalleeIsWritable s.mem inv idx i = true)
    (own : memEq32 s.mem i.ownerPtr inv.progKeyPtr = true) (size : i.dataLen = sz)
    (hSzLe : sz ≤ MAX_ACCOUNT_DATA_LEN) (hSzNW : sz.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (addr : (i.dataPtr + off).toNat = i.dataPtr.toNat + off.toNat) (hFit : off.toNat + 8 ≤ sz.toNat)
    (within : inSpan (i.dataPtr + off) 8 x) :
    cpiAddrWritable s.mem proposed inv x = true := by
  have ⟨lo, hi⟩ := within
  have w8 : (8 : UInt64).toNat = 8 := rfl
  apply cpiAddrWritable_of_owned_data _ _ _ _ _ member
    (cpiMetaAllowsWrite_of_calleeWritable _ _ _ _ wr) own (size ▸ hSzNW) (size ▸ hSzLe)
  rw [size, UInt64.lt_iff_toNat_lt, u64_sub_toNat_noWrap (by omega)]
  omega

theorem memWriteU64_outside_inSpan {s : SvmState} {mem : Ptr → UInt8} {a v x : Ptr}
    (hNW : a.toNat + 8 ≤ 2 ^ 64) (hOut : ¬ inSpan a 8 x) : memWriteU64 mem a v x = mem x := by
  rw [memWriteU64_eq_writeU64_mem { s with mem := mem } a v x]
  exact mem_writeU64_outside_span { s with mem := mem } a x v hNW hOut

theorem readU64_memWriteU64_same {s : SvmState} {mem : Ptr → UInt8} {a v : Ptr} :
    memReadU64 (memWriteU64 mem a v) a = v := by
  rw [memWriteU64_eq_writeU64_fun { s with mem := mem } a v, memReadU64_eq_readU64]
  exact SvmState.readU64_writeU64_same { s with mem := mem } a v

theorem readU64_memWriteU64_disj {s : SvmState} {mem : Ptr → UInt8} {a b v : Ptr}
    (hA : a.toNat + 8 ≤ 2 ^ 64) (hB : b.toNat + 8 ≤ 2 ^ 64) (hD : spansDisjoint a 8 b 8) :
    memReadU64 (memWriteU64 mem a v) b = memReadU64 mem b := by
  rw [memReadU64_eq_readU64 (s := { s with mem := memWriteU64 mem a v }),
    memReadU64_eq_readU64 (s := { s with mem := mem })]
  refine readU64_eq_of_memEqRange hB fun x hx => memWriteU64_outside_inSpan (s := s) hA fun hIn => ?_
  unfold spansDisjoint at hD
  unfold inSpan at hx hIn
  omega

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
  have hCheck (info : CpiAccountInfo) (sz : UInt64) (hSz : sz = 82 ∨ sz = 165)
      (hL : info.dataLen = sz) (hS0 : memReadU64 pre.mem (info.lamportsPtr + 8) = sz)
      (hI1 : memReadU64 proposed (info.infoPtr + 16) = sz)
      (hS1 : memReadU64 proposed (info.lamportsPtr + 8) = sz) :
      (if !cpiMetaAllowsWrite pre.mem inv info || !memEq32 pre.mem info.ownerPtr inv.progKeyPtr then true
       else
         let newInfoLen := memReadU64 proposed (info.infoPtr + 16)
         let newSlotLen := memReadU64 proposed (info.lamportsPtr + 8)
         (info.dataLen == memReadU64 pre.mem (info.lamportsPtr + 8)) &&
         (info.dataLen ≤ MAX_ACCOUNT_DATA_LEN) && (newInfoLen == newSlotLen) &&
         (newInfoLen.toNat ≤ info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) &&
         (newInfoLen ≤ MAX_ACCOUNT_DATA_LEN)) = true := by
    by_cases hC : (!cpiMetaAllowsWrite pre.mem inv info || !memEq32 pre.mem info.ownerPtr inv.progKeyPtr) = true
    · simp [hC]
    · rcases hSz with rfl | rfl
      all_goals
        simp only [hC, Bool.false_eq_true, ↓reduceIte, hI1, hS1, hS0, hL, beq_self_eq_true, Bool.true_and]
        decide
  have hAiNoWr : cpiMetaAllowsWrite pre.mem inv ai = false := by
    unfold cpiMetaAllowsWrite
    split
    · rfl
    · simp only [hMetas, List.any_cons, List.any_nil, hAiNeM, hAiNeD, Bool.and_false, Bool.false_and, Bool.or_false]
  rw [hInfos, cpiDataLensValid]
  simp only [List.all_cons, List.all_nil, hCheck mi 82 (Or.inl rfl) hMiLen hMiSlot hMiInfo hMiSlotP,
    hCheck di 165 (Or.inr rfl) hDiLen hDiSlot hDiInfo hDiSlotP, hAiNoWr,
    Bool.not_false, Bool.true_or, ↓reduceIte, Bool.and_true]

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
  have hInfos : inv.infos = [mi, di, expectedCpiInfo st (buf + 88 + 56 + 56) auth] := by
    have hI0 : inv.infos = expectedCpiInfosList st (buf + 88) [mint, dst, auth] := hSt.spec.infos
    simpa [mi, di, expectedCpiInfosList] using hI0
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
  have hMLen : mi.dataLen = 82 := by
    have hN : (mint + ABI.accDataLenOffset).toNat = mint.toNat + 80 := u64_add_toNat_noWrap (by omega)
    exact (readU64_eq_of_memEqRange (by omega) fun x ⟨hx1, _⟩ =>
      hFrame x fun hOr => hOr.elim (by omega) id).trans inp.mintSize
  have hDLen : di.dataLen = 165 := by
    have hN : (dst + ABI.accDataLenOffset).toNat = dst.toNat + 80 := u64_add_toNat_noWrap (by omega)
    exact (readU64_eq_of_memEqRange (by omega) fun x ⟨hx1, _⟩ =>
      hFrame x fun hOr => hOr.elim (by omega) id).trans inp.destSize
  have hMOwn : memEq32 pre.mem mi.ownerPtr inv.progKeyPtr = true := by
    have hOL := ownerPtr_toNat_of_lt (a := mint) (by omega)
    rw [memEq32_iff_memReadPubkey, hProgKey]
    change memReadPubkey pre.mem (AccountView.ownerPtr mint) = splTokenProgId
    exact (rdPk_abv hSt.abv (by omega) (by omega)).trans inp.mintOwner
  have hDOwn : memEq32 pre.mem di.ownerPtr inv.progKeyPtr = true := by
    have hOL := ownerPtr_toNat_of_lt (a := dst) (by omega)
    rw [memEq32_iff_memReadPubkey, hProgKey]
    change memReadPubkey pre.mem (AccountView.ownerPtr dst) = splTokenProgId
    exact (rdPk_abv hSt.abv (by omega) (by omega)).trans inp.destOwner
  have hMAuth : memEq32 pre.mem (mi.dataPtr + 4) (expectedCpiInfo st (buf + 88 + 56 + 56) auth).keyPtr = true := by
    have hA4 := hMData.add_toNat (off := 4) (by decide)
    have hKL := keyPtr_toNat_of_lt (a := auth) (by omega)
    rw [memEq32_iff_memReadPubkey]
    change memReadPubkey pre.mem (AccountView.dataPtr mint + 4) = memReadPubkey pre.mem (AccountView.keyPtr auth)
    rw [rdPk_abv hSt.abv (by omega) (by omega), rdPk_abv hSt.abv (by omega) (by omega)]
    exact inp.mintAuth
  have hDMint : memEq32 pre.mem di.dataPtr mi.keyPtr = true := by
    have hKL := keyPtr_toNat_of_lt (a := mint) (by omega)
    rw [memEq32_iff_memReadPubkey]
    change memReadPubkey pre.mem (AccountView.dataPtr dst) = memReadPubkey pre.mem (AccountView.keyPtr mint)
    rw [rdPk_abv hSt.abv hDD1 (by omega), rdPk_abv hSt.abv (by omega) (by omega)]
    exact inp.destMint
  have hSupPre : memReadU64 pre.mem (mi.dataPtr + 36) = sup := by
    change memReadU64 pre.mem (AccountView.dataPtr mint + 36) = sup
    exact rdU64_abv hSt.abv (by omega) (by omega)
  have hDstPre : memReadU64 pre.mem (di.dataPtr + 64) = dstAmt := by
    change memReadU64 pre.mem (AccountView.dataPtr dst + 64) = dstAmt
    exact rdU64_abv hSt.abv (by omega) (by omega)
  have hBr9 : pre.mem (buf + 256) :: memReadBytes pre.mem (buf + 256 + 1) 8 = 7 :: u64ToLeBytes amount := by
    simpa [u64ToLeBytes, memReadBytes] using hSt.br.2
  have hOp7 : pre.mem inv.dataPtr = 7 := hDataPtr ▸ (List.cons.inj hBr9).1
  have hAmtEq : memReadU64 pre.mem (inv.dataPtr + 1) = amount := by
    rw [hDataPtr]
    exact u64ToLeBytes_injective ((memReadBytes_8_eq_u64ToLeBytes ..).symm.trans (List.cons.inj hBr9).2)
  have hMInit : pre.mem (mi.dataPtr + 45) = 1 := by
    have h45 := hMData.add_toNat (off := 45) (by decide)
    have hc : (45 : UInt64).toNat = 45 := rfl
    change pre.mem (AccountView.dataPtr mint + 45) = 1
    exact (hSt.abv _ (by omega)).trans inp.mintInitialized
  have hMOpt : memReadU32 pre.mem mi.dataPtr = 1 := (rdU32_abv hSt.abv hMD1 (by omega)).trans inp.mintAuthOpt
  have hDInit : pre.mem (di.dataPtr + 108) = 1 := by
    have h108 := hDData.add_toNat (off := 108) (by decide)
    have hc : (108 : UInt64).toNat = 108 := rfl
    change pre.mem (AccountView.dataPtr dst + 108) = 1
    exact (hSt.abv _ (by omega)).trans inp.destInitialized
  have hDef := defaultCpiHandler_splMintTo_ok hProgKey hDataLen hOp7 hAmtEq hSt.resolved
    hSt.w0 hSt.w1 hSt.s2 hMOwn hDOwn hMLen hDLen hMInit hMOpt hMAuth hDInit hDMint
    (hSupPre.symm ▸ inp.supplyFit) (hDstPre.symm ▸ inp.destFit)
  rw [hSupPre, hDstPre] at hDef
  exact ⟨hDef, hMLen, hDLen, hMOwn, hDOwn, hSupPre, hDstPre⟩

theorem miss_hdr_of_mintTo {mint dst a : AccountView}
    (hMint : inAccMem mint 170) (hDst : inAccMem dst 253) (hMD : spansDisjoint mint 170 dst 253)
    (hEq : a = mint ∨ a = dst) {x : Ptr}
    (hx : inSpan (a + ABI.accDataLenOffset) 8 x) (hW : mintToWrites mint dst x) : False := by
  have hMP := dataPtr_toNat_of_lt (a := mint) (by have := hMint.2
                                                  omega)
  have hDP := dataPtr_toNat_of_lt (a := dst) (by have := hDst.2
                                                 omega)
  have hSup := (inAccMem_data (len := 82) hMint).add_toNat (off := 36) (by decide)
  have hBal := (inAccMem_data (len := 165) hDst).add_toNat (off := 64) (by decide)
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h36 : (36 : UInt64).toNat = 36 := rfl
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h170 : (170 : UInt64).toNat = 170 := rfl
  have h253 : (253 : UInt64).toNat = 253 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have ⟨_, hM2⟩ := hMint
  have ⟨_, hD2⟩ := hDst
  unfold spansDisjoint at hMD
  unfold inSpan at hx
  rcases hEq with rfl | rfl
  all_goals
    have hL : (a + ABI.accDataLenOffset).toNat = a.toNat + 80 := u64_add_toNat_noWrap (by omega)
    rcases hW with ⟨_, _⟩ | ⟨_, _⟩
    all_goals omega

theorem mintInfo_len_kept {st pre : SvmState} {mint dst auth : AccountView}
    {signers : UInt64} {proposed : Ptr → UInt8}
    (hHi : st.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hLo : 273 ≤ st.stackSp.toNat)
    (hMint : inAccMem mint 170) (hDst : inAccMem dst 253)
    (hOut : ∀ x, ¬ mintToWrites mint dst x → proposed x = pre.mem x)
    (hInfos : ((mintBufLayout (st.stackSp - 272) signers mint dst auth).call.inv pre).infos =
      [expectedCpiInfo st (st.stackSp - 272 + 88) mint,
       expectedCpiInfo st (st.stackSp - 272 + 88 + 56) dst,
       expectedCpiInfo st (st.stackSp - 272 + 88 + 56 + 56) auth]) :
    ∀ info ∈ ((mintBufLayout (st.stackSp - 272) signers mint dst auth).call.inv pre).infos,
      memReadU64 proposed (info.infoPtr + 16) = info.dataLen := by
  intro info hMem
  let buf := st.stackSp - 272
  have hSt64 := STACK_MEM_HI.toNat_lt
  have h272 : (272 : UInt64).toNat = 272 := rfl
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have h144 : (88 + 56 : UInt64).toNat = 144 := rfl
  have h200 : (88 + (56 + 56) : UInt64).toNat = 200 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have hBufNat : buf.toNat = st.stackSp.toNat - 272 := u64_sub_toNat_noWrap (by omega)
  have hPre : memReadU64 pre.mem (info.infoPtr + 16) = info.dataLen :=
    decodedDataLen pre.mem (buf + 88) 3
      (by simpa [CpiBufLayout.call, CpiCallArgs.inv, decodeCpiInvocation, mintBufLayout, metasFirstLayout] using hMem)
  have hLoI : info.infoPtr.toNat + 24 ≤ STACK_MEM_HI.toNat := by
    rw [hInfos] at hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl
    · have := u64_add_toNat_noWrap (a := buf) (b := 88) (by omega)
      change (buf + 88).toNat + 24 ≤ STACK_MEM_HI.toNat
      omega
    · have := (congrArg UInt64.toNat (u64_add_assoc buf 88 56)).trans
        (u64_add_toNat_noWrap (a := buf) (b := 88 + 56) (by omega))
      change (buf + 88 + 56).toNat + 24 ≤ STACK_MEM_HI.toNat
      omega
    · have h1 : (buf + 88 + 56 + 56).toNat = buf.toNat + 200 := by
        rw [u64_add_assoc, u64_add_assoc]
        exact u64_add_toNat_noWrap (by omega)
      change (buf + 88 + 56 + 56).toNat + 24 ≤ STACK_MEM_HI.toNat
      omega
  have hAdd : (info.infoPtr + 16).toNat = info.infoPtr.toNat + 16 := u64_add_toNat_noWrap (by omega)
  have hSup := (inAccMem_data (len := 82) hMint).add_toNat (off := 36) (by decide)
  have hBal := (inAccMem_data (len := 165) hDst).add_toNat (off := 64) (by decide)
  have hMD1 := (inAccMem_data (len := 82) hMint).1
  have hDD1 := (inAccMem_data (len := 165) hDst).1
  have hEq : memReadU64 proposed (info.infoPtr + 16) = memReadU64 pre.mem (info.infoPtr + 16) := by
    rw [memReadU64_eq_readU64 (s := { pre with mem := proposed }), memReadU64_eq_readU64 (s := pre)]
    refine readU64_eq_of_memEqRange (s1 := { pre with mem := proposed }) (s2 := pre) (by omega)
      fun x hx => hOut x fun hW => ?_
    have ⟨_, hx2⟩ := hx
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rcases hW with hM | hD
    · exact absurd hM.1 (by omega)
    · exact absurd hD.1 (by omega)
  exact hEq.trans hPre

end Percolator.Verify.TypedIncClaimMintCpiAux

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncClaimMintCpiAux."
