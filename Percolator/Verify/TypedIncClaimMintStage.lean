import Percolator.Verify.TypedIncClaimMintWire
import LeanSVM.Verify.CpiStaging

/-!
# SPL Token v1 `MintTo` Staging & Authentic `defaultCpiHandler` Evaluation

Proves:
1. `defaultCpiHandler_splMintTo_ok`: authentic `defaultCpiHandler` on SPL Token v1 `MintTo` (op 7)
   succeeds with exact `mint.supply += amount` and `dest.amount += amount`.
2. `mintToStage`: stages the 272-byte `mintToBuffer` frame via `CpiStaging.stageWord`, discharges
   `cpiPrivilegesValid`, callee writable/signer checks, and `MintStaged`.
-/

namespace Percolator.Verify.TypedIncClaimMintStage

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiStaging
open Percolator.Verify.TypedIncClaimMintWire

/-- Two 8-byte write locations of SPL Token v1 `MintTo`: `mint.supply@36` and `dest.amount@64`. -/
def mintToWrites (mint dst : AccountView) (x : Ptr) : Prop :=
  inSpan (AccountView.dataPtr mint + 36) 8 x ∨ inSpan (AccountView.dataPtr dst + 64) 8 x

/-- Pre-state inputs guaranteeing constructive `CPI.tokenMintToSigned` under `defaultCpiHandler`. -/
structure MintToInputs (s : SvmState) (token mint dst auth : AccountView) (amount : UInt64) : Prop where
  handler : s.cpiHandler = defaultCpiHandler
  budget : s.txDataAllocated.toNat ≤ MAX_TX_DATA_ALLOC.toNat
  tokenSpan : inAccMem token 88
  mintSpan : inAccMem mint 170
  destSpan : inAccMem dst 253
  authoritySpan : inAccMem auth 88
  tokenKey : accKey s token = splTokenProgId
  mintOwner : accOwner s mint = splTokenProgId
  destOwner : accOwner s dst = splTokenProgId
  mintSize : s.readU64 (mint + ABI.accDataLenOffset) = 82
  destSize : s.readU64 (dst + ABI.accDataLenOffset) = 165
  mintWritable : accCallerWritable s mint = true
  destWritable : accCallerWritable s dst = true
  mintInitialized : s.mem (AccountView.dataPtr mint + 45) = 1
  mintAuthOpt : s.readU32 (AccountView.dataPtr mint) = 1
  mintAuth : readPubkey s (AccountView.dataPtr mint + 4) = accKey s auth
  destInitialized : s.mem (AccountView.dataPtr dst + 108) = 1
  destMint : readPubkey s (AccountView.dataPtr dst) = accKey s mint
  keysDistinct : accKey s mint ≠ accKey s dst ∧ accKey s mint ≠ accKey s auth ∧ accKey s dst ≠ accKey s auth
  mintDstDisjoint : spansDisjoint mint 170 dst 253
  supplyFit : (s.readU64 (AccountView.dataPtr mint + 36)).toNat + amount.toNat < 2 ^ 64
  destFit : (s.readU64 (AccountView.dataPtr dst + 64)).toNat + amount.toNat < 2 ^ 64
  baseline : s.cpiBaselineMem = none
  directMode : s.linkedCalleeProgs = []
  callerSlots : ∀ a ∈ [mint, dst, auth], CallerAccount s a

/-- Exact post-state contract of `CPI.tokenMintToSigned`. -/
structure MintToPost (mint dst : AccountView) (amount : UInt64) (s t : SvmState) : Prop where
  mintSupply : t.readU64 (AccountView.dataPtr mint + 36) =
    s.readU64 (AccountView.dataPtr mint + 36) + amount
  destBalance : t.readU64 (AccountView.dataPtr dst + 64) =
    s.readU64 (AccountView.dataPtr dst + 64) + amount
  memory : MemStackOr s t (mintToWrites mint dst)

private theorem not_sys_of_spl {mem : Ptr → UInt8} {p : Ptr}
    (hSpl : memReadPubkey mem p = splTokenProgId) :
    ((memReadU64 mem p ||| memReadU64 mem (p + 8) |||
      memReadU64 mem (p + 16) ||| memReadU64 mem (p + 24)) == 0) = false := by
  have h0 : memReadU64 mem p = splTokenProgId.w0 := congrArg Pubkey.w0 hSpl
  have h1 : memReadU64 mem (p + 8) = splTokenProgId.w1 := congrArg Pubkey.w1 hSpl
  have h2 : memReadU64 mem (p + 16) = splTokenProgId.w2 := congrArg Pubkey.w2 hSpl
  have h3 : memReadU64 mem (p + 24) = splTokenProgId.w3 := congrArg Pubkey.w3 hSpl
  rw [h0, h1, h2, h3]
  decide

private theorem is_spl_of_key {mem : Ptr → UInt8} {p : Ptr}
    (hSpl : memReadPubkey mem p = splTokenProgId) :
    (memReadU64 mem p == 0x93a165d7e1f6dd06 && memReadU64 mem (p + 8) == 0xac79ebce46e1cbd9 &&
     memReadU64 mem (p + 16) == 0x91375b5fed85b41c && memReadU64 mem (p + 24) == 0xa900ff7e85f58c3a) = true := by
  have h0 : memReadU64 mem p = splTokenProgId.w0 := congrArg Pubkey.w0 hSpl
  have h1 : memReadU64 mem (p + 8) = splTokenProgId.w1 := congrArg Pubkey.w1 hSpl
  have h2 : memReadU64 mem (p + 16) = splTokenProgId.w2 := congrArg Pubkey.w2 hSpl
  have h3 : memReadU64 mem (p + 24) = splTokenProgId.w3 := congrArg Pubkey.w3 hSpl
  rw [h0, h1, h2, h3]
  decide

/-- Authentic `defaultCpiHandler` succeeds on SPL Token v1 `MintTo` (op 7) with exact writes. -/
theorem defaultCpiHandler_splMintTo_ok {mem : Ptr → UInt8} {inv : CpiInvocation}
    {mi di ai : CpiAccountInfo} {amt : UInt64}
    (hProg : memReadPubkey mem inv.progKeyPtr = splTokenProgId)
    (hLen : inv.dataLen = 9) (hOp : mem inv.dataPtr = 7)
    (hAmt : memReadU64 mem (inv.dataPtr + 1) = amt)
    (hInfos : resolveDefaultCpiInfos mem inv = some [mi, di, ai])
    (hW0 : cpiCalleeIsWritable mem inv 0 mi = true)
    (hW1 : cpiCalleeIsWritable mem inv 1 di = true)
    (hS2 : cpiCalleeIsSigner mem inv 2 ai = true)
    (hMOwn : memEq32 mem mi.ownerPtr inv.progKeyPtr = true)
    (hDOwn : memEq32 mem di.ownerPtr inv.progKeyPtr = true)
    (hMLen : mi.dataLen = 82) (hDLen : di.dataLen = 165)
    (hMInit : mem (mi.dataPtr + 45) = 1) (hMOpt : memReadU32 mem mi.dataPtr = 1)
    (hMAuth : memEq32 mem (mi.dataPtr + 4) ai.keyPtr = true)
    (hDInit : mem (di.dataPtr + 108) = 1) (hDMint : memEq32 mem di.dataPtr mi.keyPtr = true)
    (hSupFit : (memReadU64 mem (mi.dataPtr + 36)).toNat + amt.toNat < 2 ^ 64)
    (hDstFit : (memReadU64 mem (di.dataPtr + 64)).toNat + amt.toNat < 2 ^ 64) :
    let sup := memReadU64 mem (mi.dataPtr + 36)
    let dstAmt := memReadU64 mem (di.dataPtr + 64)
    defaultCpiHandler mem inv =
      (0, memWriteU64 (memWriteU64 mem (mi.dataPtr + 36) (sup + amt))
        (di.dataPtr + 64) (dstAmt + amt)) := by
  dsimp only
  have hNSys := not_sys_of_spl hProg
  have hSpl := is_spl_of_key hProg
  have hSupNoWrap : ¬ (memReadU64 mem (mi.dataPtr + 36) + amt < memReadU64 mem (mi.dataPtr + 36)) := by
    rw [UInt64.lt_iff_toNat_lt, u64_add_toNat_noWrap hSupFit]
    omega
  have hDstNoWrap : ¬ (memReadU64 mem (di.dataPtr + 64) + amt < memReadU64 mem (di.dataPtr + 64)) := by
    rw [UInt64.lt_iff_toNat_lt, u64_add_toNat_noWrap hDstFit]
    omega
  unfold defaultCpiHandler
  simp only [hNSys, hSpl, hLen, hOp, hInfos, hAmt, hW0, hW1, hS2, hMOwn, hDOwn, hMLen, hDLen,
    hMInit, hMOpt, hMAuth, hDInit, hDMint, hSupNoWrap, hDstNoWrap,
    show ¬ ((9 : UInt64) < 1) by decide, show ¬ ((9 : UInt64) < 9) by decide,
    show ((7 : UInt8) == 3) = false by decide, show ((7 : UInt8) == 12) = false by decide,
    show ((7 : UInt8) == 7) = true by decide,
    show ((82 : UInt64) == 82) = true by decide, show ((165 : UInt64) == 165) = true by decide,
    show ((1 : UInt8) != 1) = false by decide, show ((1 : UInt32) != 1) = false by decide,
    Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte, decide_false]

/-- Canonical 272-byte `CpiBufLayout` for `mintToBuffer`. -/
abbrev mintBufLayout (buf signers : Ptr) (mint dst auth : AccountView) : CpiBufLayout :=
  metasFirstLayout buf [(mint, 1, 0), (dst, 1, 0), (auth, 0, 1)] [mint, dst, auth] signers 1

/-- Staged `mintToBuffer` result ready for `AgaveAuto.invoke_ok`. -/
structure MintStaged (s st pre : SvmState) (token mint dst auth : AccountView)
    (amount signers : UInt64) : Prop where
  runBuf : ∀ {α : Type} (k : Ptr → Ptr → SolanaM α) (r : α) (u : SvmState),
    k (st.stackSp - 272) (st.stackSp - 272 + 88) pre = .ok r u →
    mintToBuffer token mint dst auth amount k st = .ok r u
  sc : CpiScratchFrame (st.stackSp - 272) st.stackSp st pre
  cfg : CfgKept st pre
  spec : CpiInvokeSpec st pre (mintBufLayout (st.stackSp - 272) signers mint dst auth).call
    token ⟨st.stackSp - 272 + 256, 9⟩ [(mint, 1, 0), (dst, 1, 0), (auth, 0, 1)] [mint, dst, auth]
  hdr : IxHdrReady pre (st.stackSp - 272) token.keyPtr (st.stackSp - 272 + 40) 3
    (st.stackSp - 272 + 256) 9
  br : BytesReady pre (st.stackSp - 272 + 256) ([7] ++ u64ToLeBytes amount)
  abv : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → pre.mem x = s.mem x
  privOk : cpiPrivilegesValid pre.mem
    ((mintBufLayout (st.stackSp - 272) signers mint dst auth).call.inv pre) = true
  w0 : cpiCalleeIsWritable pre.mem
    ((mintBufLayout (st.stackSp - 272) signers mint dst auth).call.inv pre) 0
    (expectedCpiInfo st (st.stackSp - 272 + 88) mint) = true
  w1 : cpiCalleeIsWritable pre.mem
    ((mintBufLayout (st.stackSp - 272) signers mint dst auth).call.inv pre) 1
    (expectedCpiInfo st (st.stackSp - 272 + 88 + 56) dst) = true
  s2 : cpiCalleeIsSigner pre.mem
    ((mintBufLayout (st.stackSp - 272) signers mint dst auth).call.inv pre) 2
    (expectedCpiInfo st (st.stackSp - 272 + 88 + 56 + 56) auth) = true
  resolved : resolveDefaultCpiInfos pre.mem
    ((mintBufLayout (st.stackSp - 272) signers mint dst auth).call.inv pre) =
    some [expectedCpiInfo st (st.stackSp - 272 + 88) mint,
      expectedCpiInfo st (st.stackSp - 272 + 88 + 56) dst,
      expectedCpiInfo st (st.stackSp - 272 + 88 + 56 + 56) auth]

private theorem inAccMem_shrink {a : AccountView} {m n : Nat} (h : inAccMem a m) (hle : n ≤ m) :
    inAccMem a n :=
  ⟨h.1, Nat.lt_of_le_of_lt (Nat.add_le_add_left hle a.toNat) h.2⟩

/-- Stage `mintToBuffer` and prove `cpiPrivilegesValid`, callee writable, and PDA signer checks. -/
theorem mintToStage {s st : SvmState} {token mint dst auth : AccountView}
    {amount signers : UInt64}
    (inp : MintToInputs s token mint dst auth amount)
    (stRoom : StackRoom st 273) (hFrame : MemStackOr s st (fun _ => False))
    (hPriv : st.callerSlotPrivileges = s.callerSlotPrivileges) (hSgNe : signers ≠ 0)
    (hSigned : ∀ pre : SvmState,
      (∀ x, ¬ inSpanNat (st.stackSp - 272) 272 x → pre.mem x = st.mem x) →
      (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → pre.mem x = s.mem x) →
      pre.callerProgramId = st.callerProgramId →
      cpiSignedBySeeds pre.mem pre.callerProgramId (AccountView.keyPtr auth) signers 1 = true) :
    ∃ pre, MintStaged s st pre token mint dst auth amount signers := by
  let buf := st.stackSp - 272
  have hLo := stRoom.1
  have hHi := stRoom.2
  have h272 : (272 : UInt64).toNat = 272 := rfl
  have hBg : CpiScratchBudget st 272 buf :=
    ⟨⟨by omega, hHi⟩, UInt64.lt_iff_toNat_lt.mpr (by omega), rfl⟩
  let L := mintBufLayout buf signers mint dst auth
  have hFit : L.Fits buf st.stackSp :=
    hBg.fits_metasFirst (by decide : 40 + 16 * 3 + 56 * 3 ≤ 272)
      (by decide : 3 ≤ 255) (by decide : 3 ≤ 255)
  have hMint88 : inAccMem mint 88 := inAccMem_shrink inp.mintSpan (by decide)
  have hDst88 : inAccMem dst 88 := inAccMem_shrink inp.destSpan (by decide)
  have hMems : ∀ a ∈ L.views, inAccMem a 88 := by
    intro a ha
    simp only [L, metasFirstLayout, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact hMint88
    · exact hDst88
    · exact inp.authoritySpan
  obtain ⟨s2, sM, sI, pre, hOp, hM, hI, hX, hSpec, hSc, hCfg, _, _, hHdr, hBr, _⟩ :=
    stageWord (L := L) (km := 40) (ki := 88) (kd := 256) token 7 amount hBg hFit hMems
      rfl rfl rfl (by decide) (by decide : 40 + 16 * 3 ≤ 256)
      (by decide : 88 + 56 * 3 ≤ 256) (by decide)
  have hAbv : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → pre.mem x = s.mem x := fun x hx =>
    (hSc.agreeAccMem hHi x hx).trans (hFrame x fun hOr => hOr.elim (by omega) id)
  have hSPre : ∀ x, ¬ inSpanNat buf 272 x → pre.mem x = st.mem x := fun x hx =>
    hSc.outside x (by
      have hb := hBg.bNat
      unfold inSpanNat at hx
      omega)
  have hSign := hSigned pre hSPre hAbv hSc.caller
  have hEqPK : ∀ a : AccountView, inAccMem a 88 → readPubkey pre (AccountView.keyPtr a) = accKey s a := by
    intro a ha
    have ha1 := ha.1
    have ha2 := ha.2
    have hKL := keyPtr_toNat_of_lt (a := a) (by omega)
    exact readPubkey_eq_of_memEqRange (by omega) fun x hx =>
      hAbv x (by
        unfold inSpan at hx
        omega)
  let inv := L.call.inv pre
  let mi := expectedCpiInfo st (buf + 88) mint
  let di := expectedCpiInfo st (buf + 88 + 56) dst
  let ai := expectedCpiInfo st (buf + 88 + 56 + 56) auth
  have hInfos : inv.infos = [mi, di, ai] := by
    have h88 : L.infosPtr = buf + 88 := rfl
    have hI0 := hSpec.infos
    change inv.infos = expectedCpiInfosList st L.infosPtr [mint, dst, auth] at hI0
    rw [h88] at hI0
    simpa [mi, di, ai, expectedCpiInfosList] using hI0
  have hPrivMap : inv.callerSlotPrivileges = s.callerSlotPrivileges := hSc.privileges.trans hPriv
  have hMintW : (cpiCallerPrivileges inv.callerSlotPrivileges pre.mem mi).2 = true := by
    have hM2 := hMint88.2
    have h := cpiCallerPrivileges_eq_accCaller_hi (s0 := s) (sPrep := pre) (acc := mint) (info := mi)
      rfl rfl hMint88.1 (by omega) hAbv
    rw [hPrivMap, h]
    exact inp.mintWritable
  have hDstW : (cpiCallerPrivileges inv.callerSlotPrivileges pre.mem di).2 = true := by
    have hD2 := hDst88.2
    have h := cpiCallerPrivileges_eq_accCaller_hi (s0 := s) (sPrep := pre) (acc := dst) (info := di)
      rfl rfl hDst88.1 (by omega) hAbv
    rw [hPrivMap, h]
    exact inp.destWritable
  have hNe : ∀ a b : AccountView, inAccMem a 88 → inAccMem b 88 → accKey s a ≠ accKey s b →
      memEq32 pre.mem a.keyPtr b.keyPtr = false := by
    intro a b ha hb hne
    apply Bool.eq_false_iff.mpr
    intro h
    exact hne ((hEqPK a ha).symm.trans (((memEq32_iff_readPubkey pre _ _).mp h).trans (hEqPK b hb)))
  have hNeMD := hNe mint dst hMint88 hDst88 inp.keysDistinct.1
  have hNeMA := hNe mint auth hMint88 inp.authoritySpan inp.keysDistinct.2.1
  have hNeDA := hNe dst auth hDst88 inp.authoritySpan inp.keysDistinct.2.2
  have hMetasPtr : inv.metasPtr = buf + 40 := (memReadU64_eq_readU64 ..).trans hHdr.2.2.1
  have hMetasNz : (inv.metasPtr == 0) = false := beq_false_of_ne (hMetasPtr ▸ hBg.off_ne_zero (by decide))
  have hMetasL : inv.metasLen = 3 := (memReadU64_eq_readU64 ..).trans hHdr.2.2.2.1
  have hMetas3 : decodeCpiMetas pre.mem inv.metasPtr (3 : UInt64).toNat =
      [⟨mint.keyPtr, true, false⟩, ⟨dst.keyPtr, true, false⟩, ⟨auth.keyPtr, false, true⟩] := by
    rw [← hMetasL]
    exact hSpec.metas
  have hSeedsNz : (signers == 0) = false := beq_false_of_ne hSgNe
  have hKm : mi.keyPtr = mint.keyPtr := rfl
  have hKd : di.keyPtr = dst.keyPtr := rfl
  have hKa : ai.keyPtr = auth.keyPtr := rfl
  have hRunBuf : ∀ {α : Type} (k : Ptr → Ptr → SolanaM α) (r : α) (u : SvmState),
      k buf (buf + 88) pre = .ok r u → mintToBuffer token mint dst auth amount k st = .ok r u := by
    intro α k r u hk
    obtain ⟨_, s1, hS8, hS64⟩ := (bind_ok_iff ..).mp hOp
    unfold mintToBuffer
    refine (bind_ok_iff ..).mpr ⟨buf, { st with stackSp := buf }, rfl,
      (bind_ok_iff ..).mpr ⟨(), s1, hS8, (bind_ok_iff ..).mpr ⟨(), s2, hS64,
        (bind_ok_iff ..).mpr ⟨(), sM, hM, (bind_ok_iff ..).mpr ⟨(), sI, hI,
          (bind_ok_iff ..).mpr ⟨(), pre, hX, hk⟩⟩⟩⟩⟩⟩
  refine ⟨pre, hRunBuf, hSc, hCfg, hSpec, hHdr, hBr, hAbv, ?_, ?_, ?_, ?_, ?_⟩
  · change cpiPrivilegesValid pre.mem inv = true
    unfold cpiPrivilegesValid
    have hCid : inv.callerProgramId = pre.callerProgramId := rfl
    simp only [hMetasNz, hMetasL, hSeedsNz, show inv.seedsPtr = signers from rfl,
      show inv.seedsLen = 1 from rfl, hCid, show ((3 : UInt64) == 0) = false by decide,
      show decide ((1 : UInt64) > MAX_CPI_SIGNERS) = false by decide,
      show decide ((3 : UInt64) > 255) = false by decide, hMetas3, hInfos, hKm, hKd, hKa,
      hMintW, hDstW, hSign, memEq32_self, hNeMD, hNeMA, hNeDA, Bool.false_or, Bool.or_false,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.all_cons, List.all_nil, List.find?,
      Bool.not_true, Bool.not_false, Bool.true_or, Bool.or_true, Bool.and_true]
  · change cpiCalleeIsWritable pre.mem inv 0 mi = true
    unfold cpiCalleeIsWritable
    simp only [hMintW, hMetasNz, hMetasL, hMetas3, hKm, memEq32_self,
      show ((3 : UInt64) == 0) = false by decide, Bool.not_true, Bool.false_or, Bool.false_eq_true,
      ↓reduceIte, List.getElem?_cons_zero, Bool.true_and]
  · change cpiCalleeIsWritable pre.mem inv 1 di = true
    unfold cpiCalleeIsWritable
    simp only [hDstW, hMetasNz, hMetasL, hMetas3, hKd, memEq32_self,
      show ((3 : UInt64) == 0) = false by decide, Bool.not_true, Bool.false_or, Bool.false_eq_true,
      ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero, Bool.true_and]
  · change cpiCalleeIsSigner pre.mem inv 2 ai = true
    unfold cpiCalleeIsSigner
    have hCid : inv.callerProgramId = pre.callerProgramId := rfl
    simp only [hCid, hSign, hMetasNz, hMetasL, hMetas3, hKa, memEq32_self,
      show ((3 : UInt64) == 0) = false by decide, show inv.seedsPtr = signers from rfl,
      show inv.seedsLen = 1 from rfl, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Bool.or_true, Bool.true_and]
  · change resolveDefaultCpiInfos pre.mem inv = some [mi, di, ai]
    unfold resolveDefaultCpiInfos
    simp only [hMetasNz, hMetasL, hMetas3, hInfos, hKm, hKd, hKa, memEq32_self,
      hNeMD, hNeMA, hNeDA, show ((3 : UInt64) != 0) = true by decide,
      show decide ((3 : UInt64) > 255) = false by decide,
      Bool.true_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      resolveCpiMetaInfos, List.find?]

end Percolator.Verify.TypedIncClaimMintStage

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncClaimMintStage."
