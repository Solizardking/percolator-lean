import Percolator.Verify.AbstractIncClaimMintCpiAux

/-!
# Constructive `CPI.tokenMintToSigned` Execution Under Authentic `defaultCpiHandler`

Composes `AbstractIncClaimMintStage.mintToStage` and `AbstractIncClaimMintCpiAux.mintStaged_handler_ok`
with `CpiMarshalForward.exec_forward` to prove `tokenMintToSigned_exec_ok`.
-/

namespace Percolator.Verify.AbstractIncClaimMintCpi

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.CpiInvokeAuto
open Percolator.Verify.AbstractIncClaimMintWire Percolator.Verify.AbstractIncClaimMintStage
open Percolator.Verify.AbstractIncClaimMintCpiAux

private theorem bind_step {α β : Type} {m : SolanaM α} {k : α → SolanaM β}
    {s t u : SvmState} {r : α} {q : β} (h : m s = .ok r t) (next : k r t = .ok q u) :
    (m >>= k) s = .ok q u :=
  (bind_ok_iff ..).mpr ⟨r, t, h, next⟩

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
  obtain ⟨pre, hSt⟩ := mintToStage inp stRoom hFr privSt hSgNe fun pre out abv pid => by
      have hSub : (st.stackSp - 272).toNat = p.toNat - 272 := by
        rw [u64_sub_toNat_noWrap (by omega), stN, h272]
      exact mintPda3_signedBySeeds_ok s st pre seed auth tag bump p callerLen (pid.trans caller)
        (by omega) (by omega) seedSpan.1 seedSpan.noWrap inp.authoritySpan.1 inp.authoritySpan.2
        (fun x hx => out x fun hIn => by
          have h1 := hx.1
          have h2 := hIn.2
          omega)
        abv tTag tBump se0 se1 se2 se3 se4 se5 sg0 sg1 pda offCurve
  obtain ⟨hDefOk, hMLen, hDLen, hMOwn, hDOwn, _, _⟩ := mintStaged_handler_ok inp hFr hSt
  let buf := st.stackSp - 272
  let inv := (mintBufLayout buf (p + 80) mint dst auth).call.inv pre
  let mi := expectedCpiInfo st (buf + 88) mint
  let di := expectedCpiInfo st (buf + 88 + 56) dst
  let ai := expectedCpiInfo st (buf + 88 + 56 + 56) auth
  let sup := s.readU64 (AccountView.dataPtr mint + 36)
  let dstAmt := s.readU64 (AccountView.dataPtr dst + 64)
  let proposed := memWriteU64 (memWriteU64 pre.mem (AccountView.dataPtr mint + 36) (sup + amount))
    (AccountView.dataPtr dst + 64) (dstAmt + amount)
  have hHi := stRoom.2
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hA80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h36 : (36 : UInt64).toNat = 36 := rfl
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have hBg : CpiScratchBudget st 272 buf := ⟨⟨by omega, hHi⟩, UInt64.lt_iff_toNat_lt.mpr (by omega), rfl⟩
  have hBufNat : buf.toNat = st.stackSp.toNat - 272 := hBg.bNat
  have hInfos : inv.infos = [mi, di, ai] := hSt.spec.infos
  have ⟨hM1, hM2⟩ := inp.mintSpan
  have ⟨hD1, hD2⟩ := inp.destSpan
  have ⟨hA1, hA2⟩ := inp.authoritySpan
  have hMData := inAccMem_data (len := 82) inp.mintSpan
  have hDData := inAccMem_data (len := 165) inp.destSpan
  have ⟨hMD1, hMD2⟩ := hMData
  have ⟨hDD1, hDD2⟩ := hDData
  have hSupAddr := hMData.add_toNat (off := 36) (by decide)
  have hDstAddr := hDData.add_toNat (off := 64) (by decide)
  have hSupNW : (AccountView.dataPtr mint + 36).toNat + 8 ≤ 2 ^ 64 := by omega
  have hDstNW : (AccountView.dataPtr dst + 64).toNat + 8 ≤ 2 ^ 64 := by omega
  have hDisjSD : spansDisjoint (AccountView.dataPtr mint + 36) 8 (AccountView.dataPtr dst + 64) 8 := by
    have hMD := inp.mintDstDisjoint
    have hMP := dataPtr_toNat_of_lt (a := mint) (by omega)
    have hDP := dataPtr_toNat_of_lt (a := dst) (by omega)
    have h253 : (253 : UInt64).toNat = 253 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    unfold spansDisjoint at hMD ⊢
    omega
  have hHandSt : st.cpiHandler pre.mem inv = (0, proposed) := by
    rw [hand, inp.handler]
    exact hDefOk
  have hOutside : ∀ x, ¬ mintToWrites mint dst x → proposed x = pre.mem x := fun x hx =>
    (memWriteU64_outside _ _ _ _ hDstNW fun h => hx (Or.inr h)).trans
      (memWriteU64_outside _ _ _ _ hSupNW fun h => hx (Or.inl h))
  have hWHi : ∀ x, mintToWrites mint dst x → STACK_MEM_HI.toNat ≤ x.toNat := fun x hW =>
    hW.elim (fun h => Nat.le_trans (by omega) h.1) (fun h => Nat.le_trans (by omega) h.1)
  have hStack : ∀ x, x.toNat < STACK_MEM_HI.toNat → proposed x = pre.mem x := fun x hx =>
    hOutside x fun hW => Nat.not_le.mpr hx (hWHi x hW)
  have hPropOutU64 : ∀ p : Ptr, p.toNat + 8 ≤ 2 ^ 64 →
      (∀ x, inSpan p 8 x → ¬ mintToWrites mint dst x) → memReadU64 proposed p = memReadU64 pre.mem p :=
    fun p hNW hDisj => by
      exact readU64_eq_of_memEqRange (s1 := { pre with mem := proposed })
        (s2 := pre) hNW fun x hx => hOutside x (hDisj x hx)
  have hMiIn : mi ∈ inv.infos := hInfos ▸ List.mem_cons_self
  have hDiIn : di ∈ inv.infos := hInfos ▸ List.mem_cons_of_mem _ List.mem_cons_self
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h56 : (56 : UInt64).toNat = 56 := rfl
  have e88 : (buf + 88).toNat = buf.toNat + 88 := u64_add_toNat_noWrap (by omega)
  have e104 : (buf + 88 + 16).toNat = buf.toNat + 104 := (u64_add_toNat_noWrap (by omega)).trans (by omega)
  have e144 : (buf + 88 + 56).toNat = buf.toNat + 144 := (u64_add_toNat_noWrap (by omega)).trans (by omega)
  have e160 : (buf + 88 + 56 + 16).toNat = buf.toNat + 160 := (u64_add_toNat_noWrap (by omega)).trans (by omega)
  have hMiInfo : memReadU64 proposed (buf + 88 + 16) = 82 :=
    (hPropOutU64 _ (by omega) fun x hx hW => absurd (hWHi x hW) (by
      have := hx.2
      omega)).trans ((decodedDataLen pre.mem (buf + 88) 3 hMiIn).trans hMLen)
  have hDiInfo : memReadU64 proposed (buf + 88 + 56 + 16) = 165 :=
    (hPropOutU64 _ (by omega) fun x hx hW => absurd (hWHi x hW) (by
      have := hx.2
      omega)).trans ((decodedDataLen pre.mem (buf + 88) 3 hDiIn).trans hDLen)
  have hSlot : ∀ (a : AccountView) (n : UInt64), a = mint ∨ a = dst → s.readU64 (a + ABI.accDataLenOffset) = n →
      memReadU64 pre.mem (a + 72 + 8) = n ∧ memReadU64 proposed (a + 72 + 8) = n := by
    intro a n ha hn
    have hBd : STACK_MEM_HI.toNat ≤ a.toNat ∧ a.toNat + 170 < 2 ^ 64 := by
      rcases ha with rfl | rfl
      · exact ⟨hM1, hM2⟩
      · exact ⟨hD1, by omega⟩
    have hNat : (a + ABI.accDataLenOffset).toNat = a.toNat + 80 := u64_add_toNat_noWrap (by omega)
    have h0 : memReadU64 pre.mem (a + ABI.accDataLenOffset) = n :=
      (rdU64_abv hSt.abv (by omega) (by omega)).trans hn
    rw [show a + 72 + 8 = a + ABI.accDataLenOffset from u64_add_assoc a 72 8]
    exact ⟨h0, (hPropOutU64 _ (by omega) fun x hx =>
      miss_hdr_of_mintTo inp.mintSpan inp.destSpan inp.mintDstDisjoint ha hx).trans h0⟩
  have ⟨hMiSlot0, hMiSlotP⟩ := hSlot mint 82 (Or.inl rfl) inp.mintSize
  have ⟨hDiSlot0, hDiSlotP⟩ := hSlot dst 165 (Or.inr rfl) inp.destSize
  have hNeA : ∀ b : AccountView, inAccMem b 88 → accKey s b ≠ accKey s auth →
      memEq32 pre.mem ai.keyPtr b.keyPtr = false := fun b hb hne => Bool.eq_false_iff.mpr fun h => by
    have ⟨hb1, hb2⟩ := hb
    have hKL1 := keyPtr_toNat_of_lt (a := auth) (by omega)
    have hKL2 := keyPtr_toNat_of_lt (a := b) (by omega)
    have eq : memReadPubkey pre.mem (AccountView.keyPtr auth) = memReadPubkey pre.mem (AccountView.keyPtr b) :=
      (memEq32_iff_memReadPubkey ..).mp h
    rw [rdPk_abv hSt.abv (by omega) (by omega), rdPk_abv hSt.abv (by omega) (by omega)] at eq
    exact hne eq.symm
  have hDataLens : cpiDataLensValid pre.mem proposed inv inv.infos = true :=
    cpiDataLensValid_of_mintTo hInfos hSt.spec.metas hMLen hDLen hMiSlot0 hDiSlot0 hMiInfo hDiInfo
      hMiSlotP hDiSlotP (hNeA mint ⟨hM1, by omega⟩ inp.keysDistinct.2.1)
      (hNeA dst ⟨hD1, by omega⟩ inp.keysDistinct.2.2)
  have hBaseOk : pre.cpiBaselineMem.isSome = true →
      cpiDirectDiffValid (pre.cpiBaselineMem.getD pre.mem) pre.mem pre.callerProgramId
        pre.cpiBaselineSlots = true := fun hSome => by
    rw [hSt.cfg.1, hBase, inp.baseline] at hSome
    cases hSome
  have hCommitOk : cpiModeOf pre inv == .committed →
      cpiCommittedWritebackOk pre.mem proposed inv = true := fun hC => by
    unfold cpiModeOf at hC
    rw [hSt.cfg.2.2, hLinked, inp.directMode] at hC
    cases hC
  obtain ⟨post, hRun, ok⟩ := CpiMarshalForward.exec_forward (err := fun rc => rc) hSt.spec
    hBg.nz0 (fun _ => hBg.off_ne_zero (k := 88) (by decide)) (by decide : 3 ≤ 255) hSt.privOk hDataLens hBaseOk
    hHandSt hCommitOk (by
      change pre.txDataAllocated ≤ pre.txDataAllocated + cpiTotalDataIncrease pre.mem proposed inv inv.infos ∧
        pre.txDataAllocated + cpiTotalDataIncrease pre.mem proposed inv inv.infos ≤ MAX_TX_DATA_ALLOC
      rw [cpiTotalDataIncrease_eq_zero_of_stackPreserved hSt.spec proposed hStack, u64_add_0,
        hSt.sc.txAlloc, alloc]
      exact ⟨UInt64.le_refl _, inp.budget⟩) fun a ha => by
      obtain ⟨lo, hi, sp⟩ := inp.callerSlots a ha
      exact ⟨lo, hi, privSt.symm ▸ sp⟩
  have hProp : proposal _ pre = proposed :=
    congrArg Prod.snd (ok.success.symm.trans ((congrFun (congrFun hSt.sc.handler _) _).trans hHandSt))
  have hMemFr : MemStackOr s post (mintToWrites mint dst) := fun x hx => by
    have hAbvX := hSt.abv x (Nat.le_of_not_gt fun hLt => hx (Or.inl hLt))
    rw [ok.writeback x, hProp]
    split
    · exact (hOutside x fun h => hx (Or.inr h)).trans hAbvX
    · exact hAbvX
  have hSupPost : post.readU64 (AccountView.dataPtr mint + 36) = sup + amount := by
    refine (ok.writeback_owned_u64 (info := mi) (off := 36) hMiIn
      (cpiMetaAllowsWrite_of_calleeWritable _ _ _ _ hSt.w0) hMOwn (hMLen ▸ by decide)
      (hMLen ▸ Nat.le_of_lt hMD2) (hMLen ▸ by decide)).trans ?_
    rw [hProp]
    exact (memReadU64_writeU64_disjoint _ _ _ _ hDstNW hSupNW (spansDisjoint_symm hDisjSD)).trans
      (memReadU64_writeU64_same _ _ _)
  have hDstPost : post.readU64 (AccountView.dataPtr dst + 64) = dstAmt + amount := by
    refine (ok.writeback_owned_u64 (info := di) (off := 64) hDiIn
      (cpiMetaAllowsWrite_of_calleeWritable _ _ _ _ hSt.w1) hDOwn (hDLen ▸ by decide)
      (hDLen ▸ Nat.le_of_lt hDD2) (hDLen ▸ by decide)).trans ?_
    rw [hProp]
    exact memReadU64_writeU64_same _ _ _
  refine ⟨post, ?_, hSupPost, hDstPost, hMemFr⟩
  rw [tokenMintToSigned_eq_body]
  exact extend _ () post (bind_step ((loadU64_ok_iff ..).mpr ⟨h0.symm, rfl⟩)
    (bind_step ((loadU64_ok_iff ..).mpr ⟨h1.symm, rfl⟩)
      (bind_step ((loadU64_ok_iff ..).mpr ⟨h2.symm, rfl⟩) (hSt.runBuf _ () post hRun))))

end Percolator.Verify.AbstractIncClaimMintCpi

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncClaimMintCpi."
