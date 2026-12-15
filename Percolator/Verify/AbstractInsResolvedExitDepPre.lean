import Percolator.Verify.AbstractInsResolvedExitFixture
import Percolator.Verify.TypedAuthenticModuleDepositStage
import Percolator.Verify.TypedAuthenticLinkedMetaPres
import LeanSVM.Verify.ConstructiveAuto
import LeanSVM.Verify.Hygiene
/-! # Concrete Stage 2a: Pre-CPI Execution & Flat Memory Bridge for LP B `Deposit(1000)` (Issue #163) -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractInsResolvedExitDepPre
open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Verify.WitnessAuto LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiStaging LeanSVM.Verify.SymExec
open Percolator Percolator.Core Percolator.InsuranceModule AccountView
open Percolator.Verify.TypedInsDelayedExitFixture Percolator.Verify.TypedInsDelayedExitBridge
open Percolator.Verify.AbstractInsResolvedExitFixture
open Percolator.Verify.TypedAuthenticModuleDepositStage Percolator.Verify.TypedAuthenticLinkedMetaPres

def s2CpiSetup (percProg : AccountView) (accs7Ptr : Ptr) (amount : UInt64)
    (op : UInt8 := IxOp.depositInsurance) : SolanaM (Ptr × Ptr) := do
  let dex ← loadU64 accs7Ptr 0
  let mkt ← loadU64 accs7Ptr 8
  let owner ← loadU64 accs7Ptr 16
  let srcTok ← loadU64 accs7Ptr 24
  let mint ← loadU64 accs7Ptr 32
  let vaultPda ← loadU64 accs7Ptr 40
  let tokProg ← loadU64 accs7Ptr 48
  let buf ← stackAlloc 560
  storeU8 (buf + 544) 0 op
  storeU64 (buf + 544) 1 amount
  writeMetasList (buf + 40) [(dex, 1, 0), (mkt, 1, 0), (owner, 0, 1), (srcTok, 1, 0),
    (mint, 0, 0), (vaultPda, 1, 0), (tokProg, 0, 0)]
  writeInfosList (buf + 152) [dex, mkt, owner, srcTok, mint, vaultPda, tokProg]
  CPI.writeInstruction buf (AccountView.keyPtr percProg) (buf + 40) 7 (buf + 544) 9
  pure (buf, buf + 152)

theorem s2_cpiDep_eq_setup (percProg : AccountView) (accs7Ptr : Ptr) (amount : UInt64) (op : UInt8) :
    cpiDepositInsurance percProg accs7Ptr amount op =
      (s2CpiSetup percProg accs7Ptr amount op >>= fun bi =>
        sysInvokeSignedC bi.1 bi.2 7 0 0 >>= fun rc => SolanaM.require (rc == 0) rc) := by
  simp only [cpiDepositInsurance, s2CpiSetup, writeMetasList, writeInfosList, u64_add_assoc,
    UInt64.reduceAdd, bind_assoc, pure_bind]
def s2PreProg : SolanaM (Ptr × Ptr × UInt64 × UInt64 × UInt64 × UInt64) := do
  let r ← depPreInit 0 ACC_MEM_LO
  depInitReceipt r.1.receipt r.1.pool r.1.owner
  let accs7 ← depWrites r.1 r.2.2.1 r.2.2.2.1
  let (buf, infos) ← s2CpiSetup r.1.core accs7 r.2.1 (poolDepositOp 0)
  pure (buf, infos, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2)
def s2Specs : List SerializedAccSpec :=
  [mkSpec fInsPool fModProg false true false 168, mkSpec fRecB fModProg false true false 136,
   mkSpec fOwnerB systemProgId true false false 0, mkSpec fDexKey fCoreProg false true false 136,
   mkSpec fMktKey fCoreProg false true false 464, mkSpec fSrcB splTokenProgId false true false 165,
   mkSpec fMintKey splTokenProgId false false false 82, mkSpec fVaultKey splTokenProgId false true false 165,
   mkSpec splTokenProgId systemProgId false false true 0, mkSpec fCoreProg systemProgId false false true 0]
private def s2TailDpairs : List (List BufPiece × Nat × SerializedAccSpec) :=
  [([], 0, mkSpec fOwnerB systemProgId true false false 0),
   (rDexPieces 4520 1520 3000, 136, mkSpec fDexKey fCoreProg false true false 136),
   (rMkt0Pieces, 464, mkSpec fMktKey fCoreProg false true false 464),
   (rTokPieces fOwnerB 5000, 165, mkSpec fSrcB splTokenProgId false true false 165),
   (rMintPieces, 82, mkSpec fMintKey splTokenProgId false false false 82),
   (rTokPieces fVaultKey 4520, 165, mkSpec fVaultKey splTokenProgId false true false 165),
   ([], 0, mkSpec splTokenProgId systemProgId false false true 0),
   ([], 0, mkSpec fCoreProg systemProgId false false true 0)]
def s2Dpairs : List (List BufPiece × Nat × SerializedAccSpec) :=
  (rPoolPieces 0 1 3000, 168, mkSpec fInsPool fModProg false true false 168) ::
  (rRecB0Pieces, 136, mkSpec fRecB fModProg false true false 136) :: s2TailDpairs
def s2PostPreDpairs : List (List BufPiece × Nat × SerializedAccSpec) :=
  (rPoolPieces 0 1 4000, 168, mkSpec fInsPool fModProg false true false 168) ::
  (rRecBDepPieces, 136, mkSpec fRecB fModProg false true false 136) :: s2TailDpairs
def s2Fast : SvmState :=
  fastSerializeLinkedInsTx rChain1 s2Specs s2Dpairs 10 (totalAccsBytes s2Specs) rIxDep fModProg fCoreProg
theorem s2_fast_eq :
    serializeLinkedInsTx rChain1 rMetasDep rSgDep rIxDep fModProg fCoreProg = s2Fast := by
  apply fastSerializeMem_eq_serializeLinkedInsTx rChain1 rMetasDep rSgDep rIxDep fModProg fCoreProg
    s2Specs s2Dpairs 10 (totalAccsBytes s2Specs) (by decide +kernel) (by decide) ?_ (by decide) rfl
  intro j _ _
  match j with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => exact ⟨rfl, rfl, rfl⟩
def s2PostPreMem : Ptr → UInt8 :=
  fastSerializeMem s2PostPreDpairs 10 (totalAccsBytes s2Specs) rIxDep fModProg
abbrev s2A (k : Nat) : AccountView := accPtr ACC_MEM_LO s2Specs k
def s2Buf : Ptr := STACK_MEM_HI - 656
def s2Infos : Ptr := STACK_MEM_HI - 504
def rIxCoreDep : ByteArray := ByteArray.mk #[IxOp.depositInsurance] ++ WitnessAuto.wWord 1000
def s2Accs : Percolator.Verify.TypedModuleMathAndIns.InsLiquidityAccounts :=
  ⟨10, s2A 0, s2A 1, s2A 2, s2A 3, s2A 4, s2A 5, s2A 6, s2A 7, s2A 8, s2A 9,
   { ptr := afterAccsPtr ACC_MEM_LO s2Specs + 8, len := 17 }, afterAccsPtr ACC_MEM_LO s2Specs + 8 + 17⟩
def s2CpiEntries : List MetaEntry :=
  [(s2A 3, 1, 0), (s2A 4, 1, 0), (s2A 2, 0, 1), (s2A 5, 1, 0), (s2A 6, 0, 0), (s2A 7, 1, 0), (s2A 8, 0, 0)]
def s2CpiViews : List AccountView := [s2A 3, s2A 4, s2A 2, s2A 5, s2A 6, s2A 7, s2A 8]
def s2CpiLayout : CpiBufLayout := metasFirstLayout s2Buf s2CpiEntries s2CpiViews 0 0
private def s2PreACheck : Bool :=
  let prog : SolanaM (Ptr × TypedModuleMathAndIns.InsLiquidityAccounts × UInt64 × UInt64 × UInt64 × UInt64) := do
    let r ← depPreInit 0 ACC_MEM_LO
    depInitReceipt r.1.receipt r.1.pool r.1.owner
    let accs7 ← depWrites r.1 r.2.2.1 r.2.2.2.1
    pure (accs7, r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2)
  stepOkPred (prog s2Fast) fun res sW =>
    let a := res.2.1
    (res.1 == STACK_MEM_HI - 96) && (res.2.2 == (1000, 1000, 4000, 3000)) && (a.count == 10) &&
    (a.pool == s2A 0) && (a.receipt == s2A 1) && (a.owner == s2A 2) && (a.dex == s2A 3) &&
    (a.market == s2A 4) && (a.token == s2A 5) && (a.mint == s2A 6) && (a.vault == s2A 7) &&
    (a.tokenProgram == s2A 8) && (a.core == s2A 9) &&
    (a.ix.ptr == afterAccsPtr ACC_MEM_LO s2Specs + 8) && (a.ix.len == 17) &&
    (a.program == afterAccsPtr ACC_MEM_LO s2Specs + 8 + 17) && (sW.stackSp == STACK_MEM_HI - 96) &&
    (sW.slot == 2900) && sW.cpiBaselineMem.isNone && (sW.callerProgramId == pubkeyToBytes fModProg) &&
    (sW.readU64 (STACK_MEM_HI - 96) == s2A 3) && (sW.readU64 (STACK_MEM_HI - 96 + 8) == s2A 4) &&
    (sW.readU64 (STACK_MEM_HI - 96 + 16) == s2A 2) && (sW.readU64 (STACK_MEM_HI - 96 + 24) == s2A 5) &&
    (sW.readU64 (STACK_MEM_HI - 96 + 32) == s2A 6) && (sW.readU64 (STACK_MEM_HI - 96 + 40) == s2A 7) &&
    (sW.readU64 (STACK_MEM_HI - 96 + 48) == s2A 8) &&
    (List.range 168).all (fun k =>
      sW.mem (dataPtr (s2A 0) + UInt64.ofNat k) == s2PostPreMem (dataPtr (s2A 0) + UInt64.ofNat k)) &&
    (List.range 136).all (fun k =>
      sW.mem (dataPtr (s2A 1) + UInt64.ofNat k) == s2PostPreMem (dataPtr (s2A 1) + UInt64.ofNat k))
private theorem s2_fast_eq_postPre_outside (a : Ptr) (hAcc : ACC_MEM_LO.toNat ≤ a.toNat)
    (h0 : ¬ inSpan (dataPtr (s2A 0)) 168 a) (h1 : ¬ inSpan (dataPtr (s2A 1)) 136 a) :
    s2Fast.mem a = s2PostPreMem a := by
  have hOut (sps : SerializedAccSpec) (ps1 ps2 : List BufPiece) (sz off : Nat)
      (hNo : 88 ≤ off → off < 88 + sz → False) : fastSlotByte sps ps1 sz off = fastSlotByte sps ps2 sz off := by
    unfold fastSlotByte
    iterate 9 refine ite_congr rfl (fun _ => rfl) fun _ => ?_
    refine ite_congr rfl (fun _ => rfl) fun h88 => ?_
    exact ite_congr rfl (fun hLt => absurd hLt (hNo (Nat.le_of_not_lt h88))) fun _ => rfl
  change fastSerializeMem s2Dpairs 10 (totalAccsBytes s2Specs) rIxDep fModProg a =
    fastSerializeMem s2PostPreDpairs 10 (totalAccsBytes s2Specs) rIxDep fModProg a
  unfold fastSerializeMem
  simp only [show ¬ (a.toNat < ACC_MEM_LO.toNat) by omega, ↓reduceIte]
  split
  · rfl
  · split
    · unfold s2Dpairs s2PostPreDpairs fastReadAccsMem
      split
      · refine hOut _ _ _ 168 _ fun hGe hLt => h0 ?_
        have : (dataPtr (s2A 0)).toNat = ACC_MEM_LO.toNat + 8 + 88 := by decide
        have : (168 : UInt64).toNat = 168 := rfl
        unfold inSpan
        omega
      · unfold fastReadAccsMem
        split
        · refine hOut _ _ _ 136 _ fun hGe hLt => h1 ?_
          have : (dataPtr (s2A 1)).toNat =
            ACC_MEM_LO.toNat + 8 + (mkSpec fInsPool fModProg false true false 168).stride.toNat + 88 := by decide
          have : (136 : UInt64).toNat = 136 := rfl
          unfold inSpan
          omega
        · rfl
    · rfl
theorem s2_preProg_spec :
    ∃ sW sPre, s2PreProg s2Fast = .ok (s2Buf, s2Infos, 1000, 1000, 4000, 3000) sPre ∧
      CpiInvokeSpec sW sPre s2CpiLayout.call (s2A 9) ⟨s2Buf + 544, 9⟩ s2CpiEntries s2CpiViews ∧
      IxHdrReady sPre s2Buf (s2A 9).keyPtr (s2Buf + 40) 7 (s2Buf + 544) 9 ∧
      BytesReady sPre (s2Buf + 544) ([IxOp.depositInsurance] ++ u64ToLeBytes 1000) ∧
      (∀ a, ACC_MEM_LO.toNat ≤ a.toNat → sPre.mem a = s2PostPreMem a) ∧
      sW.stackSp = STACK_MEM_HI - 96 ∧ (∀ a, ACC_MEM_LO.toNat ≤ a.toNat → sW.mem a = s2PostPreMem a) ∧
      sPre.cpiBaselineMem = none ∧ sPre.txDataAllocated = 0 ∧
      sPre.cpiHandler = calleeLinkedProgramCpiHandler fCoreProg Core.dispatch defaultCpiHandler ∧
      sPre.linkedCalleeProgs = [pubkeyToBytes fCoreProg] ∧
      sPre.callerProgramId = pubkeyToBytes fModProg ∧ sPre.callerSlotPrivileges = s2Fast.callerSlotPrivileges ∧
      MemStackOr s2Fast sW (fun x => inSpan (dataPtr (s2A 0)) 168 x ∨ inSpan (dataPtr (s2A 1)) 136 x) := by
  have ⟨⟨accs7, a, amt, mnt, nt, nv⟩, sW, hPreA, hBool⟩ := of_stepOkPred (by decide +kernel : s2PreACheck = true)
  simp only [Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq] at hBool
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hA7, ⟨hAmt, hMnt, hNt, hNv⟩⟩, hCnt⟩, hP⟩, hR⟩, hO⟩, hD⟩, hM⟩,
    hT⟩, hMi⟩, hV⟩, hTp⟩, hC⟩, hIxP⟩, hIxL⟩, hPr⟩, hSpW⟩, hSl⟩, hBl⟩, hPid⟩, hT0⟩, hT1⟩,
    hT2⟩, hT3⟩, hT4⟩, hT5⟩, hT6⟩, hBytes0⟩, hBytes1⟩ := hBool
  subst hA7 hAmt hMnt hNt hNv
  rcases a with ⟨n, p, rc, o, d, m, t, mi, v, tp, c, ⟨ip, il⟩, pr⟩
  simp only at hCnt hP hR hO hD hM hT hMi hV hTp hC hIxP hIxL hPr
  subst hCnt hP hR hO hD hM hT hMi hV hTp hC hIxP hIxL hPr
  obtain ⟨⟨r1, r21, r221, r2221, r2222⟩, s1, hPre1, hRest⟩ := (bind_ok_iff ..).mp hPreA
  obtain ⟨_, sI, hInit, hRest2⟩ := (bind_ok_iff ..).mp hRest
  obtain ⟨accs7', sW', hWrites, hPureW⟩ := (bind_ok_iff ..).mp hRest2
  obtain ⟨hEqP, rfl⟩ := (pure_ok_iff ..).mp hPureW
  simp only [Prod.mk.injEq] at hEqP
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hEqP
  have hPreFacts := depPreInit_facts ⟨by decide, Nat.le_refl _⟩ hPre1
  have hMeta1 := linkedMeta_depPreInit 0 ACC_MEM_LO s2Fast _ s1 hPre1
  have hMeta2 := linkedMeta_depInitReceipt (s2A 1) (s2A 0) (s2A 2) s1 _ sI hInit
  have hMeta3 := linkedMeta_depWrites s2Accs 1000 4000 sI _ sW hWrites
  have hSt1 : 97 ≤ s1.stackSp.toNat :=
    Nat.le_trans (by decide : 97 ≤ s2Fast.stackSp.toNat - 16) hPreFacts.2.2.2.1.1
  have hFrW := (TypedShareLedgerIns.ins_deposit_init_writes_frame (a := s2Accs) (priced := s1)
    (initialized := sI) (written := sW) hSt1 hPreFacts.2.2.2.1.2 (by decide) (by decide) (Or.inl (by decide))
    (by decide) (by decide) (Or.inr (by decide)) (Or.inl (by decide)) hInit hWrites).1
  have hSpan (p : Ptr) (n : Nat) (h64 : p.toNat + n < 2 ^ 64) (x : Ptr) (hIn : inSpan p (UInt64.ofNat n) x)
      (hNL : n < 2 ^ 64)
      (hAll : (List.range n).all (fun k => sW.mem (p + UInt64.ofNat k) ==
        s2PostPreMem (p + UInt64.ofNat k)) = true) : sW.mem x = s2PostPreMem x := by
    unfold inSpan at hIn
    have hN : (UInt64.ofNat n).toNat = n := UInt64.toNat_ofNat'.trans (Nat.mod_eq_of_lt hNL)
    have hLt : x.toNat - p.toNat < n := by omega
    have hEq : x = p + UInt64.ofNat (x.toNat - p.toNat) := UInt64.toNat_inj.mp (by
      rw [u64_add_ofNat_toNat_noWrap (by omega)]
      omega)
    exact hEq ▸ eq_of_beq (List.all_eq_true.mp hAll _ (List.mem_range.mpr hLt))
  have hLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hFr : MemStackOr s2Fast sW (fun x => inSpan (dataPtr (s2A 0)) 168 x ∨ inSpan (dataPtr (s2A 1)) 136 x) := by
    intro x hx
    simp only [stackOrRegion, not_or] at hx
    refine (hFrW x fun hBad => ?_).trans (hPreFacts.2.2.2.2.mem x fun hBad => ?_)
    · rcases hBad with h | h | h
      · exact hx.1 h
      · exact hx.2.1 h
      · exact hx.2.2 h
    · rcases hBad with h | h
      · exact absurd (show s2Fast.stackSp.toNat = STACK_MEM_HI.toNat from rfl) (by omega)
      · exact h
  have hAccW : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sW.mem x = s2PostPreMem x := fun x hx => by
    by_cases h0 : inSpan (dataPtr (s2A 0)) 168 x
    · exact hSpan _ 168 (by decide) x h0 (by decide) hBytes0
    · by_cases h1 : inSpan (dataPtr (s2A 1)) 136 x
      · exact hSpan _ 136 (by decide) x h1 (by decide) hBytes1
      · exact (hFr x fun hBad => by
          rcases hBad with h | h | h
          · omega
          · exact h0 h
          · exact h1 h).trans (s2_fast_eq_postPre_outside x hx h0 h1)
  have hBuf := CpiScratchBudget.of_room (s := sW) (reserve := 560)
    ⟨hSpW ▸ by decide, hSpW ▸ by decide⟩ (hSpW ▸ by decide)
  have hBufEq : sW.stackSp - 560 = s2Buf := hSpW ▸ rfl
  have hFit : s2CpiLayout.Fits (sW.stackSp - 560) sW.stackSp :=
    hBufEq ▸ hBuf.fits_metasFirst (entries := s2CpiEntries) (views := s2CpiViews) (groups := 0) (count := 0)
      (by decide) (by decide) (by decide)
  have hMems : ∀ v ∈ s2CpiLayout.views, WireAuto.CpiBufAuto.inAccMem v 88 := fun v hv => by
    simp only [s2CpiLayout, s2CpiViews, metasFirstLayout, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨by decide, by decide⟩
  obtain ⟨s2, sM, sI2, sPre, hOp, hM2, hI2, hX, hWire, hSc, hCfg, _, _, hHdr, hBr, _⟩ :=
    CpiStaging.stageWord (L := s2CpiLayout) (km := 40) (ki := 152) (kd := 544) (s2A 9) IxOp.depositInsurance 1000
      hBuf hFit hMems (hBufEq ▸ rfl) (hBufEq ▸ rfl) (hBufEq ▸ rfl) (by decide) (by decide) (by decide) (by decide)
  rw [hBufEq] at hOp hX hWire hHdr hBr
  have hProg : s2PreProg s2Fast = .ok (s2Buf, s2Infos, 1000, 1000, 4000, 3000) sPre := by
    have hLd {β : Type} (p off : Ptr) (f : UInt64 → SolanaM β) (st : SvmState) :
        (loadU64 p off >>= f) st = f (st.readU64 (p + off)) st := rfl
    have hBind {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {st u : SvmState} {r : α}
        (hm : m st = .ok r u) : (m >>= f) st = f r u := by simp only [Bind.bind, SolanaM.bind, hm]
    dsimp only [s2CpiLayout, s2CpiEntries, s2CpiViews, metasFirstLayout] at hM2 hI2 hX
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul, UInt64.reduceOfNat] at hI2 hX
    have hSetup : s2CpiSetup (s2A 9) (STACK_MEM_HI - 96) 1000 IxOp.depositInsurance sW =
        .ok (s2Buf, s2Infos) sPre := by
      rw [s2CpiSetup, hLd, hLd, hLd, hLd, hLd, hLd, hLd,
        show (STACK_MEM_HI - 96 + 0 : Ptr) = STACK_MEM_HI - 96 from rfl, hT0, hT1, hT2, hT3, hT4, hT5, hT6,
        hBind (show stackAlloc 560 sW = .ok s2Buf { sW with stackSp := s2Buf } from by
          simp only [stackAlloc, rawStackAlloc, hSpW]
          rfl), ← bind_assoc, hBind hOp, hBind hM2, hBind hI2, hBind hX]
      simp only [Pure.pure, SolanaM.pure, show (s2Buf + 152 : Ptr) = s2Infos from by decide]
    dsimp only at hInit hWrites
    unfold s2PreProg
    rw [hBind hPre1]
    dsimp only
    rw [hBind hInit, hBind hWrites, poolDepositOp, show ((0 : UInt8) == 0) = true from rfl,
      ite_eq_left rfl, hBind hSetup]
    rfl
  exact ⟨sW, sPre, hProg, hWire, hHdr, hBr,
    fun x hx => (hSc.agreeAbove x (hSpW ▸ Nat.le_trans (by decide : (STACK_MEM_HI - 96).toNat ≤ ACC_MEM_LO.toNat)
      hx)).trans (hAccW x hx), hSpW, hAccW, hCfg.1.trans (Option.isNone_iff_eq_none.mp hBl),
    hSc.txAlloc.trans (hMeta3.2.2.1.trans (hMeta2.2.2.1.trans hMeta1.2.2.1)),
    hSc.handler.trans (hMeta3.1.trans (hMeta2.1.trans hMeta1.1)),
    hCfg.2.2.trans (hMeta3.2.1.trans (hMeta2.2.1.trans hMeta1.2.1)),
    hSc.caller.trans hPid, hSc.privileges.trans (hMeta3.2.2.2.trans (hMeta2.2.2.2.trans hMeta1.2.2.2)), hFr⟩
def s2cSpecs : List SerializedAccSpec :=
  [mkSpec fDexKey fCoreProg false true false 136, mkSpec fMktKey fCoreProg false true false 464,
   mkSpec fOwnerB systemProgId true false false 0, mkSpec fSrcB splTokenProgId false true false 165,
   mkSpec fMintKey splTokenProgId false false false 82, mkSpec fVaultKey splTokenProgId false true false 165,
   mkSpec splTokenProgId systemProgId false false true 0]
def s2cA (k : Nat) : AccountView := accPtr ACC_MEM_LO s2cSpecs k
def s2cDpairs : List (List BufPiece × Nat × SerializedAccSpec) :=
  [(rDexPieces 4520 1520 3000, 136, s2cSpecs[0]), (rMkt0Pieces, 464, s2cSpecs[1]), ([], 0, s2cSpecs[2]),
   (rTokPieces fOwnerB 5000, 165, s2cSpecs[3]), (rMintPieces, 82, s2cSpecs[4]),
   (rTokPieces fVaultKey 4520, 165, s2cSpecs[5]), ([], 0, s2cSpecs[6])]
def s2CoreMem : Ptr → UInt8 := fastSerializeMem s2cDpairs 7 (totalAccsBytes s2cSpecs) rIxCoreDep fCoreProg
def s2CoreCs : SvmState :=
  { mem := s2CoreMem, stackSp := STACK_MEM_HI, callerProgramId := pubkeyToBytes fCoreProg, txDataAllocated := 0,
    cpiHandler := defaultCpiHandler, linkedCalleeProgs := [], cpiBaselineMem := some s2CoreMem,
    cpiBaselineSlots := cpiBaselineSlotsOf s2cSpecs, callerSlotPrivileges := pinCpiCallerSlots fun p =>
      ((List.range 7).find? fun i => p == s2cA i + ABI.accLamportsOffset).bind fun i =>
        match s2cSpecs[i]? with
        | some sp0 => if sp0.isDup then none else some (sp0.isSigner != 0, sp0.isWritable != 0) | none => none }
theorem s2_handleDepositK_eq : handleDepositK 0 ACC_MEM_LO s2Fast = (s2PreProg >>= fun x =>
    sysInvokeSignedC x.1 x.2.1 7 0 0 >>= fun rc => SolanaM.require (rc == 0) rc >>= fun _ =>
      log64 EVT_INS_DEPOSIT x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) s2Fast := by
  rw [handleDepositK_eq_stages]
  simp only [s2PreProg, s2_cpiDep_eq_setup, bind_assoc, pure_bind]
theorem s2c_ok (x : Fin 7) : (s2cSpecs[x.1]'(show x.1 < s2cSpecs.length from x.isLt)).isDup = false ∧
    (x.1 ∈ [0, 1, 3, 5] → (s2cSpecs[x.1]'(show x.1 < s2cSpecs.length from x.isLt)).isExecutable = 0) :=
  match x.1, x.isLt with
  | 0, _ | 1, _ | 3, _ | 5, _ => ⟨rfl, fun _ => rfl⟩
  | 2, _ | 4, _ | 6, _ => ⟨rfl, fun h => by simp at h⟩ | _ + 7, h => by omega
end Percolator.Verify.AbstractInsResolvedExitDepPre
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsResolvedExitDepPre."
