import Percolator.Verify.TypedIncClaimMintCpiAux

/-!
# Constructive `CPI.tokenMintToSigned` Execution Under Authentic `defaultCpiHandler`

Composes `TypedIncClaimMintStage.mintToStage` and `TypedIncClaimMintCpiAux.mintStaged_handler_ok`
with `AgaveAuto.invoke_ok` to prove `tokenMintToSigned_exec_ok`.
-/

namespace Percolator.Verify.TypedIncClaimMintCpi

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiStaging
open Percolator.Verify.TypedIncClaimMintWire Percolator.Verify.TypedIncClaimMintStage
open Percolator.Verify.TypedIncClaimMintCpiAux

private theorem bind_step {α β : Type} {m : SolanaM α} {k : α → SolanaM β}
    {s t u : SvmState} {r : α} {q : β} (h : m s = .ok r t) (next : k r t = .ok q u) :
    (m >>= k) s = .ok q u :=
  (bind_ok_iff ..).mpr ⟨r, t, h, next⟩

private theorem mintToInvoke {s st : SvmState} {token mint dst auth : AccountView}
    {amount signers : UInt64}
    (inp : MintToInputs s token mint dst auth amount)
    (stRoom : StackRoom st 273) (hFrame : MemStackOr s st (fun _ => False))
    (hHand : st.cpiHandler = s.cpiHandler) (hAlloc : st.txDataAllocated = s.txDataAllocated)
    (hPriv : st.callerSlotPrivileges = s.callerSlotPrivileges)
    (hBase : st.cpiBaselineMem = s.cpiBaselineMem)
    (hLinked : st.linkedCalleeProgs = s.linkedCalleeProgs) (hSgNe : signers ≠ 0)
    (hSigned : ∀ pre : SvmState,
      (∀ x, ¬ inSpanNat (st.stackSp - 272) 272 x → pre.mem x = st.mem x) →
      (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → pre.mem x = s.mem x) →
      pre.callerProgramId = st.callerProgramId →
      cpiSignedBySeeds pre.mem pre.callerProgramId (AccountView.keyPtr auth) signers 1 = true) :
    ∃ post : SvmState,
      (mintToBuffer token mint dst auth amount fun buf infos => do
        let rc ← sysInvokeSignedC buf infos 3 signers 1
        SolanaM.require (rc == 0) rc) st = .ok () post ∧
      MintToPost mint dst amount s post := by
  obtain ⟨pre, hSt⟩ := mintToStage inp stRoom hFrame hPriv hSgNe hSigned
  obtain ⟨hDefOk, hMLen, hDLen, hMOwn, hDOwn, _, _⟩ := mintStaged_handler_ok inp hFrame hSt
  let buf := st.stackSp - 272
  let inv := (mintBufLayout buf signers mint dst auth).call.inv pre
  let mi := expectedCpiInfo st (buf + 88) mint
  let di := expectedCpiInfo st (buf + 88 + 56) dst
  let ai := expectedCpiInfo st (buf + 88 + 56 + 56) auth
  let sup := s.readU64 (AccountView.dataPtr mint + 36)
  let dstAmt := s.readU64 (AccountView.dataPtr dst + 64)
  let proposed := memWriteU64 (memWriteU64 pre.mem (AccountView.dataPtr mint + 36) (sup + amount))
    (AccountView.dataPtr dst + 64) (dstAmt + amount)
  have hLo := stRoom.1
  have hHi := stRoom.2
  have hSt64 := STACK_MEM_HI.toNat_lt
  have h0N : (0 : UInt64).toNat = 0 := rfl
  have h272 : (272 : UInt64).toNat = 272 := rfl
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h36 : (36 : UInt64).toNat = 36 := rfl
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have hBufNat : buf.toNat = st.stackSp.toNat - 272 := u64_sub_toNat_noWrap (by omega)
  have hBufNz : buf ≠ 0 := by
    intro h0
    have := congrArg UInt64.toNat h0
    omega
  have hInfNz : buf + 88 ≠ 0 := by
    intro h0
    have hN : (buf + 88).toNat = buf.toNat + 88 := u64_add_toNat_noWrap (by omega)
    have := congrArg UInt64.toNat h0
    omega
  have hInfos : inv.infos = [mi, di, ai] := by
    have hI0 : inv.infos = expectedCpiInfosList st (buf + 88) [mint, dst, auth] := hSt.spec.infos
    simpa [mi, di, ai, expectedCpiInfosList] using hI0
  have ⟨hM1, hM2⟩ := inp.mintSpan
  have ⟨hD1, hD2⟩ := inp.destSpan
  have ⟨hA1, hA2⟩ := inp.authoritySpan
  have hMData := inAccMem_data (len := 82) inp.mintSpan
  have hDData := inAccMem_data (len := 165) inp.destSpan
  have ⟨_, hMD2⟩ := hMData
  have ⟨_, hDD2⟩ := hDData
  have hSupAddr := hMData.add_toNat (off := 36) (by decide)
  have hDstAddr := hDData.add_toNat (off := 64) (by decide)
  have hSupNW : (AccountView.dataPtr mint + 36).toNat + 8 ≤ 2 ^ 64 := by omega
  have hDstNW : (AccountView.dataPtr dst + 64).toNat + 8 ≤ 2 ^ 64 := by omega
  have hDisjSD : spansDisjoint (AccountView.dataPtr mint + 36) 8 (AccountView.dataPtr dst + 64) 8 := by
    have hMD := inp.mintDstDisjoint
    have hMP := dataPtr_toNat_of_lt (a := mint) (by omega)
    have hDP := dataPtr_toNat_of_lt (a := dst) (by omega)
    have h170 : (170 : UInt64).toNat = 170 := rfl
    have h253 : (253 : UInt64).toNat = 253 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    unfold spansDisjoint at hMD ⊢
    rw [hSupAddr, hDstAddr, hMP, hDP]
    rcases hMD with h | h
    · left
      omega
    · right
      omega
  have hHandPre : pre.cpiHandler pre.mem inv = (0, proposed) := by
    rw [hSt.sc.handler, hHand, inp.handler]
    exact hDefOk
  have hOutside : ∀ x, ¬ mintToWrites mint dst x → proposed x = pre.mem x := fun x hx =>
    (memWriteU64_outside_inSpan (s := pre) hDstNW fun h => hx (Or.inr h)).trans
      (memWriteU64_outside_inSpan (s := pre) hSupNW fun h => hx (Or.inl h))
  have hPropOutU64 : ∀ p : Ptr, p.toNat + 8 ≤ 2 ^ 64 →
      (∀ x, inSpan p 8 x → ¬ mintToWrites mint dst x) → memReadU64 proposed p = memReadU64 pre.mem p :=
    fun p hNW hDisj => by
      rw [memReadU64_eq_readU64 (s := { pre with mem := proposed }), memReadU64_eq_readU64 (s := pre)]
      exact readU64_eq_of_memEqRange (s1 := { pre with mem := proposed })
        (s2 := pre) hNW fun x hx => hOutside x (hDisj x hx)
  have hInfoKeep := mintInfo_len_kept hHi hLo inp.mintSpan inp.destSpan hOutside hInfos
  have hMi80 : mi.lamportsPtr + 8 = mint + ABI.accDataLenOffset := by
    change mint + 72 + 8 = mint + 80
    rw [u64_add_assoc]
    rfl
  have hDi80 : di.lamportsPtr + 8 = dst + ABI.accDataLenOffset := by
    change dst + 72 + 8 = dst + 80
    rw [u64_add_assoc]
    rfl
  have hMiLNat : (mint + ABI.accDataLenOffset).toNat = mint.toNat + 80 := u64_add_toNat_noWrap (by omega)
  have hDiLNat : (dst + ABI.accDataLenOffset).toNat = dst.toNat + 80 := u64_add_toNat_noWrap (by omega)
  have hMiSlot0 : memReadU64 pre.mem (mi.lamportsPtr + 8) = 82 := by
    rw [hMi80]
    exact (rdU64_abv hSt.abv (by omega) (by omega)).trans inp.mintSize
  have hDiSlot0 : memReadU64 pre.mem (di.lamportsPtr + 8) = 165 := by
    rw [hDi80]
    exact (rdU64_abv hSt.abv (by omega) (by omega)).trans inp.destSize
  have hMiSlotP : memReadU64 proposed (mi.lamportsPtr + 8) = 82 := by
    rw [hMi80]
    exact (hPropOutU64 _ (by omega) fun x hx =>
      miss_hdr_of_mintTo inp.mintSpan inp.destSpan inp.mintDstDisjoint (Or.inl rfl) hx).trans
      (hMi80 ▸ hMiSlot0)
  have hDiSlotP : memReadU64 proposed (di.lamportsPtr + 8) = 165 := by
    rw [hDi80]
    exact (hPropOutU64 _ (by omega) fun x hx =>
      miss_hdr_of_mintTo inp.mintSpan inp.destSpan inp.mintDstDisjoint (Or.inr rfl) hx).trans
      (hDi80 ▸ hDiSlot0)
  have hNeAM : memEq32 pre.mem ai.keyPtr mint.keyPtr = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have hKL1 := keyPtr_toNat_of_lt (a := auth) (by omega)
    have hKL2 := keyPtr_toNat_of_lt (a := mint) (by omega)
    have eq : memReadPubkey pre.mem (AccountView.keyPtr auth) = memReadPubkey pre.mem (AccountView.keyPtr mint) :=
      (memEq32_iff_memReadPubkey ..).mp h
    rw [rdPk_abv hSt.abv (by omega) (by omega), rdPk_abv hSt.abv (by omega) (by omega)] at eq
    exact inp.keysDistinct.2.1 eq.symm
  have hNeAD : memEq32 pre.mem ai.keyPtr dst.keyPtr = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have hKL1 := keyPtr_toNat_of_lt (a := auth) (by omega)
    have hKL2 := keyPtr_toNat_of_lt (a := dst) (by omega)
    have eq : memReadPubkey pre.mem (AccountView.keyPtr auth) = memReadPubkey pre.mem (AccountView.keyPtr dst) :=
      (memEq32_iff_memReadPubkey ..).mp h
    rw [rdPk_abv hSt.abv (by omega) (by omega), rdPk_abv hSt.abv (by omega) (by omega)] at eq
    exact inp.keysDistinct.2.2 eq.symm
  have hMiIn : mi ∈ inv.infos := by
    rw [hInfos]
    simp
  have hDiIn : di ∈ inv.infos := by
    rw [hInfos]
    simp
  have hDataLens : cpiDataLensValid pre.mem proposed inv inv.infos = true :=
    cpiDataLensValid_of_mintTo hInfos hSt.spec.metas hMLen hDLen hMiSlot0 hDiSlot0
      ((hInfoKeep mi hMiIn).trans hMLen) ((hInfoKeep di hDiIn).trans hDLen)
      hMiSlotP hDiSlotP hNeAM hNeAD
  have hGrowth : cpiTotalDataIncrease pre.mem proposed inv inv.infos = 0 :=
    cpiNoGrowth pre.mem proposed inv inv.infos fun info hMem => hInfoKeep info hMem
  have hPinned : cpiAccountInfosValid inv = true := by
    refine expectedCpiInfosList_valid st inv (buf + 88) [mint, dst, auth] hSt.spec.infos hSt.sc.privileges ?_
    intro a ha
    obtain ⟨lo, hi, sp⟩ := inp.callerSlots a ha
    exact ⟨lo, hi, hPriv.symm ▸ sp⟩
  have hBaseOk : pre.cpiBaselineMem.isSome = true →
      cpiDirectDiffValid (pre.cpiBaselineMem.getD pre.mem) pre.mem pre.callerProgramId
        pre.cpiBaselineSlots = true := fun hSome => by
    rw [hSt.cfg.1, hBase, inp.baseline] at hSome
    cases hSome
  have hModeDirect : cpiModeOf pre inv = .direct := by
    unfold cpiModeOf
    rw [hSt.cfg.2.2, hLinked, inp.directMode]
    rfl
  have hCommitOk : cpiModeOf pre inv == .committed →
      cpiCommittedWritebackOk pre.mem proposed inv = true := fun hC => by
    rw [hModeDirect] at hC
    cases hC
  obtain ⟨post, hSys⟩ := AgaveAuto.invoke_ok (al := 3) (sp := signers) (sl := 1)
    hBufNz (fun _ => hInfNz) (by decide) hSt.privOk hPinned hDataLens hBaseOk hHandPre hCommitOk (by
      change pre.txDataAllocated ≤ pre.txDataAllocated + cpiTotalDataIncrease pre.mem proposed inv inv.infos ∧
        pre.txDataAllocated + cpiTotalDataIncrease pre.mem proposed inv inv.infos ≤ MAX_TX_DATA_ALLOC
      rw [hGrowth, u64_add_0, hSt.sc.txAlloc, hAlloc]
      exact ⟨UInt64.le_refl _, inp.budget⟩)
  obtain ⟨_, _, _, memP, hEqH, _, _, _, _, hPostMem, _, _⟩ :=
    sysInvokeSignedC_ok0_elim buf (buf + 88) 3 signers 1 pre post hSys
  change pre.cpiHandler pre.mem inv = _ at hEqH
  rw [hHandPre] at hEqH
  injection hEqH with hMemEq
  subst memP
  have hPostEq : ∀ x, post.mem x = proposed x := fun x => by
    rw [hPostMem]
    by_cases hW : mintToWrites mint dst x
    · have hAllow : cpiAddrWritable pre.mem proposed inv x = true := by
        rcases hW with hM | hD
        · exact mintWordAllowed hMiIn hSt.w0 hMOwn hMLen (by decide) (by decide) hSupAddr (by decide) hM
        · exact mintWordAllowed hDiIn hSt.w1 hDOwn hDLen (by decide) (by decide) hDstAddr (by decide) hD
      change (if cpiAddrWritable pre.mem proposed inv x (cpiModeOf pre inv) = true
        then proposed x else pre.mem x) = _
      rw [hModeDirect, hAllow]
      rfl
    · rw [hOutside x hW]
      split
      · rfl
      · rfl
  have hMemFr : MemStackOr s post (mintToWrites mint dst) := fun x hx => by
    rw [hPostEq x, hOutside x (fun h => hx (Or.inr h))]
    exact hSt.abv x (Nat.le_of_not_gt fun hLt => hx (Or.inl hLt))
  have hSupPost : post.readU64 (AccountView.dataPtr mint + 36) = sup + amount := by
    rw [← memReadU64_eq_readU64,
      show memReadU64 post.mem (AccountView.dataPtr mint + 36) =
        memReadU64 proposed (AccountView.dataPtr mint + 36) from by
          rw [memReadU64_eq_readU64 (s := post), memReadU64_eq_readU64 (s := { pre with mem := proposed })]
          exact readU64_eq_of_memEqRange (s1 := post) (s2 := { pre with mem := proposed })
            hSupNW fun x _ => hPostEq x]
    rw [readU64_memWriteU64_disj (s := pre) hDstNW hSupNW (spansDisjoint_symm hDisjSD),
      readU64_memWriteU64_same (s := pre)]
  have hDstPost : post.readU64 (AccountView.dataPtr dst + 64) = dstAmt + amount := by
    rw [← memReadU64_eq_readU64,
      show memReadU64 post.mem (AccountView.dataPtr dst + 64) =
        memReadU64 proposed (AccountView.dataPtr dst + 64) from by
          rw [memReadU64_eq_readU64 (s := post), memReadU64_eq_readU64 (s := { pre with mem := proposed })]
          exact readU64_eq_of_memEqRange (s1 := post) (s2 := { pre with mem := proposed })
            hDstNW fun x _ => hPostEq x]
    rw [readU64_memWriteU64_same (s := pre)]
  exact ⟨post, hSt.runBuf _ () post (bind_step hSys rfl), ⟨hSupPost, hDstPost, hMemFr⟩⟩

/-- **Constructive `CPI.tokenMintToSigned` Execution**:
    Under authentic `defaultCpiHandler`, a canonical off-curve 3-seed PDA mint authority succeeds
    on SPL Token v1 `MintTo`, incrementing `mint.supply` and `dest.amount` by exact `amount` and
    modifying no other account memory above `STACK_MEM_HI`. -/
theorem tokenMintToSigned_exec_ok {s : SvmState} {token mint dst auth : AccountView}
    {amount : UInt64} {bump : UInt8} {tag : UInt32} {seed : Ptr}
    (inp : MintToInputs s token mint dst auth amount) (room : StackRoom s 369)
    (seedSpan : inAccMem seed 32) (callerLen : s.callerProgramId.length = 32)
    (pda : pdaDerive (pda3SeedsBytes tag (readPubkey s seed) bump) s.callerProgramId =
      pubkeyToBytes (accKey s auth))
    (offCurve : ConcreteIsOffCurvePda (accKey s auth)) :
    ∃ post : SvmState,
      CPI.tokenMintToSigned token mint dst auth amount tag seed bump s = .ok () post ∧
      MintToPost mint dst amount s post := by
  have lo := room.1
  have hi := room.2
  have hMaxSp : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have h0N : (0 : UInt64).toNat = 0 := rfl
  have h96 : (96 : UInt64).toNat = 96 := rfl
  have h80 : (80 : UInt64).toNat = 80 := rfl
  have h272 : (272 : UInt64).toNat = 272 := rfl
  obtain ⟨st, extend, _, _, _, sp, hand, caller, alloc, privSt, hBase, _, hLinked,
    h0, h1, h2, tTag, tBump, se0, se1, se2, se3, se4, se5, sg0, sg1, mem⟩ :=
    writeMintPda3Sbuf_spec s mint dst auth tag seed bump (by omega)
  let p := s.stackSp - 96
  have pn : p.toNat = s.stackSp.toNat - 96 := u64_sub_toNat_noWrap (by omega)
  have stN : st.stackSp.toNat = p.toNat := congrArg UInt64.toNat sp
  have stRoom : StackRoom st 273 := ⟨by omega, by omega⟩
  have hFr : MemStackOr s st (fun _ => False) := fun x hx =>
    mem x fun hOr => hOr.elim (fun hLt => hx (Or.inl (by omega))) id
  have hSgNat : (p + 80).toNat = p.toNat + 80 := u64_add_toNat_noWrap (by omega)
  have hSgNe : p + 80 ≠ 0 := by
    intro hEq
    have := congrArg UInt64.toNat hEq
    omega
  obtain ⟨post, hInv, hPost⟩ := mintToInvoke (st := st) (signers := p + 80)
    inp stRoom hFr hand alloc privSt hBase hLinked hSgNe fun pre out abv pid => by
      have hSub : (st.stackSp - 272).toNat = p.toNat - 272 := by
        rw [u64_sub_toNat_noWrap (by omega), stN, h272]
      exact mintPda3_signedBySeeds_ok s st pre seed auth tag bump p callerLen (pid.trans caller)
        (by omega) (by omega) seedSpan.1 seedSpan.noWrap inp.authoritySpan.1 inp.authoritySpan.2
        (fun x hx => out x fun hIn => by
          have h1 := hx.1
          have h2 := hIn.2
          omega)
        abv tTag tBump se0 se1 se2 se3 se4 se5 sg0 sg1 pda offCurve
  have hBody : mintToBody token p amount (p + 80) st = .ok () post := by
    unfold mintToBody
    exact bind_step ((loadU64_ok_iff ..).mpr ⟨h0.symm, rfl⟩)
      (bind_step ((loadU64_ok_iff ..).mpr ⟨h1.symm, rfl⟩)
        (bind_step ((loadU64_ok_iff ..).mpr ⟨h2.symm, rfl⟩) hInv))
  refine ⟨post, ?_, hPost⟩
  rw [tokenMintToSigned_eq_body]
  exact extend _ () post hBody

end Percolator.Verify.TypedIncClaimMintCpi

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncClaimMintCpi."
