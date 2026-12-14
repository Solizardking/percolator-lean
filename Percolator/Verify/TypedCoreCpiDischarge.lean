import Percolator.Core.Dispatch
import Percolator.Verify.TypedInsWithdrawPayment
import Percolator.Verify.TypedVaultWithdrawFinal
import Percolator.Verify.TypedVaultSpecs
import Percolator.Verify.TypedChainComposition
import LeanSVM.Verify.CpiCommitted
import LeanSVM.Verify.CpiStaging
import LeanSVM.Verify.SplTransport
import LeanSVM.Verify.CalleeLink
import LeanSVM.Verify.ConstructiveAuto
import LeanSVM.Verify.LinkedCpiAuto
import LeanSVM.Verify.CpiCommitAuto

/-!
# End-to-End Core CPI Discharge (#101)

Part 1 constructively discharges #82-A Insurance/Buffer pool withdraw CPIs (Ref #101):
`CalleeOk` and `PayContract` against compiled `Percolator.Core.dispatch`
(`VaultOps.handleWithdrawInsurance` and `VaultOps.handleWithdrawBuffer`) under
`calleeLinkedProgramCpiHandler` and `defaultCpiHandler` SPL Token `TransferChecked`, composing with
`TypedInsWithdrawPayment` to obtain end-to-end module-to-Core-to-SPL pool withdrawal theorems.
Part 2 (`TypedVaultCpiDischarge`) discharges #82-B (`CoreVaultWithdrawPaymentContract`)
and adds concrete positive-payout insurance, buffer, and vault regression witnesses.
-/

namespace Percolator.Verify.TypedCoreCpiDischarge

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe
  getClockSlot
open LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiCommitted LeanSVM.Verify.SplTransport
open LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.TxForward
open Percolator Percolator.Core Percolator.Core.VaultOps Percolator.InsuranceModule
open Percolator.Verify.TypedInsCpiForward Percolator.Verify.TypedInsWithdrawExists
open Percolator.Verify.TypedInsWithdrawPayment
open Percolator.Verify.TypedVaultWithdrawExists Percolator.Verify.TypedVaultWithdrawCpi
open Percolator.Verify.TypedVaultWithdrawFinal

/-! ### Section 1: Generic `commitCpiCalleeWritable` Readback & Agave CPI Validation -/

private theorem add_ofNat_eq {b : UInt64} {k n : Nat} (hb : b.toNat + n ≤ 2 ^ 64) (hk : k < n) :
    (b + UInt64.ofNat k).toNat = b.toNat + k :=
  u64_add_ofNat_toNat_noWrap (by omega)

private theorem ptr_add_ofNat_eq {p o : UInt64} {j : Nat} (h : p.toNat + o.toNat + j < 2 ^ 64) :
    p + o + UInt64.ofNat j = p + UInt64.ofNat (o.toNat + j) := by
  refine UInt64.toNat_inj.mp ?_
  have h1 : (p + o).toNat = p.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
  rw [u64_add_ofNat_toNat_noWrap (by omega), h1, u64_add_ofNat_toNat_noWrap (by omega)]
  omega

/-- Disjointness & bounds of a resolved `CpiAccountInfo` against a caller `AccountView`. -/
structure InfoSlotShape (info : CpiAccountInfo) (a : AccountView) : Prop where
  keyEq : info.keyPtr = a + ABI.accKeyOffset
  ownEq : info.ownerPtr = a + ABI.accOwnerOffset
  lamEq : info.lamportsPtr = a + ABI.accLamportsOffset
  dataEq : info.dataPtr = AccountView.dataPtr a
  infoHi : info.infoPtr.toNat + 56 ≤ STACK_MEM_HI.toNat
  accLo : STACK_MEM_HI.toNat ≤ a.toNat
  accNW : a.toNat + 88 + info.dataLen.toNat < 2 ^ 64

private theorem InfoSlotShape.toAuto {info : CpiAccountInfo} {a : AccountView} (sh : InfoSlotShape info a) :
    CpiCommitAuto.InfoSlotShape info a :=
  ⟨sh.keyEq, sh.ownEq, sh.lamEq, sh.dataEq, sh.infoHi, sh.accLo, sh.accNW⟩

private theorem InfoSlotShape.ofAuto {info : CpiAccountInfo} {a : AccountView}
    (sh : CpiCommitAuto.InfoSlotShape info a) : InfoSlotShape info a :=
  ⟨sh.keyEq, sh.ownEq, sh.lamEq, sh.dataEq, sh.infoHi, sh.accLo, sh.accNW⟩

private theorem mkAutoGeom {resolved : List CpiAccountInfo} {views : List AccountView}
    (hLenV : resolved.length = views.length)
    (hSh : ∀ (j : Nat) (hj : j < resolved.length), InfoSlotShape (resolved[j]'hj) (views[j]'(by omega)))
    (hDisj : ∀ (j1 j2 : Nat) (h1 : j1 < resolved.length) (h2 : j2 < resolved.length), j1 ≠ j2 →
      ((views[j1]'(by omega)).toNat + 88 + (resolved[j1]'h1).dataLen.toNat ≤ (views[j2]'(by omega)).toNat ∨
       (views[j2]'(by omega)).toNat + 88 + (resolved[j2]'h2).dataLen.toNat ≤ (views[j1]'(by omega)).toNat) ∧
      ((resolved[j1]'h1).infoPtr.toNat + 24 ≤ (resolved[j2]'(by omega)).infoPtr.toNat ∨
       (resolved[j2]'h2).infoPtr.toNat + 24 ≤ (resolved[j1]'h1).infoPtr.toNat)) :
    CpiCommitAuto.CpiSlotsGeom resolved views :=
  ⟨hLenV, fun j hj => (hSh j hj).toAuto, fun j1 j2 h1 h2 hne =>
    let h := hDisj j1 j2 h1 h2 hne
    ⟨h.1, h.2⟩⟩

theorem infoSlotShape_of_expected {s : SvmState} {p : Ptr} {a : AccountView}
    (hp : p.toNat + 56 ≤ STACK_MEM_HI.toNat) (ma : inAccMem a 88)
    (hnw : a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat < 2 ^ 64) :
    InfoSlotShape (expectedCpiInfo s p a) a :=
  InfoSlotShape.ofAuto (CpiCommitAuto.infoSlotShape_of_expected hp ma hnw)

theorem expectedCpiInfosList_shape {s : SvmState} (p : Ptr) (views : List AccountView)
    (hp : p.toNat + 56 * views.length ≤ STACK_MEM_HI.toNat)
    (mems : ∀ a ∈ views, inAccMem a 88)
    (nws : ∀ a ∈ views, a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat < 2 ^ 64) :
    ∀ (i : Nat) (hi : i < (expectedCpiInfosList s p views).length),
      ∃ (hiV : i < views.length),
        InfoSlotShape ((expectedCpiInfosList s p views)[i]'hi) (views[i]'hiV) := fun i hi =>
  let ⟨hiV, hSh⟩ := CpiCommitAuto.expectedCpiInfosList_shape p views hp mems nws i hi
  ⟨hiV, InfoSlotShape.ofAuto hSh⟩

theorem expectedCpiInfosList_disjoint_ptrs {s : SvmState} (p : Ptr) (views : List AccountView)
    (hp : p.toNat + 56 * views.length ≤ STACK_MEM_HI.toNat) :
    ∀ (j1 j2 : Nat) (h1 : j1 < (expectedCpiInfosList s p views).length)
      (h2 : j2 < (expectedCpiInfosList s p views).length), j1 ≠ j2 →
      ((expectedCpiInfosList s p views)[j1]'h1).infoPtr.toNat + 24 ≤
        ((expectedCpiInfosList s p views)[j2]'h2).infoPtr.toNat ∨
      ((expectedCpiInfosList s p views)[j2]'h2).infoPtr.toNat + 24 ≤
        ((expectedCpiInfosList s p views)[j1]'h1).infoPtr.toNat :=
  CpiCommitAuto.expectedCpiInfosList_disjoint_ptrs p views hp

theorem memReadU64_eq_of_8bytes_ptrs {m1 m2 : UInt64 → UInt8} {p1 p2 : UInt64}
    (hb : ∀ k : Nat, k < 8 → m1 (p1 + UInt64.ofNat k) = m2 (p2 + UInt64.ofNat k)) :
    memReadU64 m1 p1 = memReadU64 m2 p2 :=
  CpiCommitAuto.memReadU64_eq_of_8bytes_ptrs hb

private theorem memReadU64_eq_of_8bytes {m1 m2 : UInt64 → UInt8} {p : UInt64}
    (hb : ∀ k : Nat, k < 8 → m1 (p + UInt64.ofNat k) = m2 (p + UInt64.ofNat k)) :
    memReadU64 m1 p = memReadU64 m2 p :=
  CpiCommitAuto.memReadU64_eq_of_8bytes hb

/-- Exact readback of `commitCpiCalleeWritable` on any writable non-duplicate slot `i`, regardless of owner. -/
theorem commitCpiCalleeWritable_slot_readback {calleeProgId : Pubkey} {origMem : UInt64 → UInt8}
    {inv : CpiInvocation} {cs cs' : SvmState} {resolved : List CpiAccountInfo} {views : List AccountView}
    (hM : marshalCpiCalleeState calleeProgId origMem inv = some cs)
    (hRes : resolveCpiInfos origMem inv = some resolved)
    (hLenV : resolved.length = views.length)
    (hNd : (resolved.map (cpiInfoKey origMem)).Nodup)
    (hSh : ∀ (j : Nat) (hj : j < resolved.length),
      InfoSlotShape (resolved[j]'hj) (views[j]'(by omega)))
    (hDisj : ∀ (j1 j2 : Nat) (h1 : j1 < resolved.length) (h2 : j2 < resolved.length), j1 ≠ j2 →
      ((views[j1]'(by omega)).toNat + 88 + (resolved[j1]'h1).dataLen.toNat ≤ (views[j2]'(by omega)).toNat ∨
       (views[j2]'(by omega)).toNat + 88 + (resolved[j2]'h2).dataLen.toNat ≤ (views[j1]'(by omega)).toNat) ∧
      ((resolved[j1]'h1).infoPtr.toNat + 24 ≤ (resolved[j2]'(by omega)).infoPtr.toNat ∨
       (resolved[j2]'h2).infoPtr.toNat + 24 ≤ (resolved[j1]'h1).infoPtr.toNat))
    {i : Nat} (hi : i < resolved.length)
    (hW : cpiMetaAllowsWrite origMem inv (resolved[i]'hi) = true) :
    let prop := commitCpiCalleeWritable origMem inv cs'
    let specs := cpiCalleeAccSpecs origMem inv
    let slot := accPtr ACC_MEM_LO specs i
    let info := resolved[i]'hi
    memReadU64 prop info.lamportsPtr = cs'.readU64 (slot + ABI.accLamportsOffset) ∧
    memReadU64 prop (info.infoPtr + 16) = cs'.readU64 (slot + ABI.accDataLenOffset) ∧
    memReadU64 prop (info.lamportsPtr + 8) = cs'.readU64 (slot + ABI.accDataLenOffset) ∧
    (∀ k : Nat, k < 32 → prop (info.ownerPtr + UInt64.ofNat k) =
      cs'.mem (slot + ABI.accOwnerOffset + UInt64.ofNat k)) ∧
    (∀ off : Nat, off < info.dataLen.toNat →
      prop (info.dataPtr + UInt64.ofNat off) = cs'.mem (AccountView.dataPtr slot + UInt64.ofNat off)) :=
  let _ := hM
  CpiCommitAuto.commitCpiCalleeWritable_slot_readback hRes hNd (mkAutoGeom hLenV hSh hDisj) hi hW

theorem cpiDirectDiffValid_refl (m : UInt64 → UInt8) (progId : List UInt8)
    (slots : List (UInt64 × Bool))
    (hLen : ∀ sl ∈ slots, (memReadU64 m (sl.1 + 80)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64) :
    cpiDirectDiffValid m m progId slots = true :=
  CpiCommitAuto.cpiDirectDiffValid_refl m progId slots hLen

/-- Exact slot-range evaluation of `commitCpiCalleeWritable`: at any address inside slot `i`'s account
    window or `infoPtr + [16, 24)`, the result equals `commitOneCpiAccount` for slot `i` over some `cm`. -/
theorem commitCpiCalleeWritable_ro_slot {origMem : UInt64 → UInt8}
    {inv : CpiInvocation} {cs' : SvmState} {resolved : List CpiAccountInfo} {views : List AccountView}
    (hRes : resolveCpiInfos origMem inv = some resolved)
    (hLenV : resolved.length = views.length)
    (hNd : (resolved.map (cpiInfoKey origMem)).Nodup)
    (hSh : ∀ (j : Nat) (hj : j < resolved.length),
      InfoSlotShape (resolved[j]'hj) (views[j]'(by omega)))
    (hDisj : ∀ (j1 j2 : Nat) (h1 : j1 < resolved.length) (h2 : j2 < resolved.length), j1 ≠ j2 →
      ((views[j1]'(by omega)).toNat + 88 + (resolved[j1]'h1).dataLen.toNat ≤ (views[j2]'(by omega)).toNat ∨
       (views[j2]'(by omega)).toNat + 88 + (resolved[j2]'h2).dataLen.toNat ≤ (views[j1]'(by omega)).toNat) ∧
      ((resolved[j1]'h1).infoPtr.toNat + 24 ≤ (resolved[j2]'(by omega)).infoPtr.toNat ∨
       (resolved[j2]'h2).infoPtr.toNat + 24 ≤ (resolved[j1]'h1).infoPtr.toNat))
    {i : Nat} (hi : i < resolved.length)
    (hRO : cpiMetaAllowsWrite origMem inv (resolved[i]'hi) = false) :
    ∀ x : UInt64,
      (x.toNat < (views[i]'(by omega)).toNat + 88 + (resolved[i]'hi).dataLen.toNat ∧
        (views[i]'(by omega)).toNat ≤ x.toNat ∨
        ((resolved[i]'hi).infoPtr.toNat + 16 ≤ x.toNat ∧ x.toNat < (resolved[i]'hi).infoPtr.toNat + 24)) →
      commitCpiCalleeWritable origMem inv cs' x = origMem x := by
  intro x hxSelf
  unfold commitCpiCalleeWritable
  rw [hRes]
  dsimp only
  exact CpiCommitAuto.commitCpiCalleeWritableGo_skip (mkAutoGeom hLenV hSh hDisj) hi hxSelf 0 resolved
    (cpiCalleeAccSpecsOf origMem inv resolved) origMem
    (fun u hu => ⟨by omega, by simp, by
      by_cases hEq : 0 + u = i
      · right
        have : u = i := by omega
        subst this
        simpa using hRO
      · exact Or.inl hEq⟩)
    (fun u hu => CpiCommitAuto.specs_nonDup_of_nodup hNd u (by
      rw [cpiCalleeAccSpecsOf_length] at hu
      exact hu))

/-- Under `commitCpiCalleeWritable` with unchanged slot metadata (lamports, dataLen, owner), Agave's
    `cpiDataLensValid`, `cpiCommittedWritebackOk`, and `cpiTotalDataIncrease = 0` all hold. -/
theorem agave_commit_checks_ok {calleeProgId : Pubkey} {origMem : UInt64 → UInt8}
    {inv : CpiInvocation} {cs cs' : SvmState} {resolved : List CpiAccountInfo} {views : List AccountView}
    (hM : marshalCpiCalleeState calleeProgId origMem inv = some cs)
    (hRes : resolveCpiInfos origMem inv = some resolved)
    (hInvInfos : inv.infos = resolved)
    (hLenV : resolved.length = views.length)
    (hNd : (resolved.map (cpiInfoKey origMem)).Nodup)
    (hSh : ∀ (j : Nat) (hj : j < resolved.length),
      InfoSlotShape (resolved[j]'hj) (views[j]'(by omega)))
    (hDisj : ∀ (j1 j2 : Nat) (h1 : j1 < resolved.length) (h2 : j2 < resolved.length), j1 ≠ j2 →
      ((views[j1]'(by omega)).toNat + 88 + (resolved[j1]'h1).dataLen.toNat ≤ (views[j2]'(by omega)).toNat ∨
       (views[j2]'(by omega)).toNat + 88 + (resolved[j2]'h2).dataLen.toNat ≤ (views[j1]'(by omega)).toNat) ∧
      ((resolved[j1]'h1).infoPtr.toNat + 24 ≤ (resolved[j2]'(by omega)).infoPtr.toNat ∨
       (resolved[j2]'h2).infoPtr.toNat + 24 ≤ (resolved[j1]'h1).infoPtr.toNat))
    (hOrigLen : ∀ i (hi : i < resolved.length),
      (resolved[i]'hi).dataLen = memReadU64 origMem ((resolved[i]'hi).lamportsPtr + 8) ∧
      (resolved[i]'hi).dataLen ≤ MAX_ACCOUNT_DATA_LEN)
    (hUnch : ∀ i (hi : i < resolved.length), cpiMetaAllowsWrite origMem inv (resolved[i]'hi) = true →
      let slot := accPtr ACC_MEM_LO (cpiCalleeAccSpecs origMem inv) i
      cs'.readU64 (slot + ABI.accLamportsOffset) = memReadU64 origMem (resolved[i]'hi).lamportsPtr ∧
      cs'.readU64 (slot + ABI.accDataLenOffset) = (resolved[i]'hi).dataLen ∧
      (∀ k : Nat, k < 32 → cs'.mem (slot + ABI.accOwnerOffset + UInt64.ofNat k) =
        origMem ((resolved[i]'hi).ownerPtr + UInt64.ofNat k))) :
    let prop := commitCpiCalleeWritable origMem inv cs'
    cpiDataLensValid origMem prop inv inv.infos = true ∧
    cpiCommittedWritebackOk origMem prop inv = true ∧
    cpiTotalDataIncrease origMem prop inv inv.infos = 0 :=
  let _ := hM
  CpiCommitAuto.agave_commit_checks_ok hRes hInvInfos hNd (mkAutoGeom hLenV hSh hDisj) hOrigLen hUnch

/-! ### Section 2: Shared SPL Tail & Compiled Core `WithdrawInsurance` / `WithdrawBuffer` -/

/-- Footprint of Core's balance/bucket updates on `dex` (`88..136`) and `subj` (`88..408` of market/portfolio data). -/
def coreWriteFoot (dex subj : AccountView) (x : Ptr) : Prop :=
  inSpan (AccountView.dataPtr dex + 88) 48 x ∨ inSpan (AccountView.dataPtr subj + 88) 320 x

/-- Baseline invariant preserved from Core entry `s` through Core writes to `tokenTransferCheckedSigned`. -/
def CoreBaselineOk (s : SvmState) (dex subj : AccountView) (subjLen : UInt64) : Prop :=
  s.cpiBaselineMem.isSome = true →
    ∃ bmem, s.cpiBaselineMem = some bmem ∧
      cpiDirectDiffValid bmem s.mem s.callerProgramId s.cpiBaselineSlots = true ∧
      (∀ sl ∈ s.cpiBaselineSlots,
        STACK_MEM_HI.toNat ≤ sl.1.toNat ∧
        sl.1.toNat + 88 + (memReadU64 bmem (sl.1 + 80)).toNat < 2 ^ 64 ∧
        ((sl.2 = true ∧ memReadBytes bmem (sl.1 + 40) 32 == s.callerProgramId ∧
            Avoids (sl.1 + 80) 8 (coreWriteFoot dex subj)) ∨
          (spansDisjoint sl.1 (88 + memReadU64 bmem (sl.1 + 80)) dex 224 ∧
           spansDisjoint sl.1 (88 + memReadU64 bmem (sl.1 + 80)) subj (88 + subjLen))))

/-- SPL Token, DEX-vault, and slot disjointness premises for Core's `tokenTransferCheckedSigned` tail. -/
structure CoreSplFacts (s : SvmState) (dex tokProg vaultPda mint destTok : AccountView)
    (amount : UInt64) : Prop where
  handler : s.cpiHandler = defaultCpiHandler
  budget : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC
  directMode : ¬ s.linkedCalleeProgs.contains (pubkeyToBytes splTokenProgId)
  callerLen : s.callerProgramId.length = 32
  dexSpan : inAccMem dex 224
  tokSpan : inAccMem tokProg 88
  vaultSpan : inAccMem vaultPda 253
  mintSpan : inAccMem mint 170
  destSpan : inAccMem destTok 253
  disjDV : spansDisjoint dex 224 vaultPda 253
  disjDM : spansDisjoint dex 224 mint 170
  disjDD : spansDisjoint dex 224 destTok 253
  disjDT : spansDisjoint dex 224 tokProg 88
  disjVD : spansDisjoint vaultPda 253 destTok 253
  disjVM : spansDisjoint vaultPda 253 mint 170
  disjDMt : spansDisjoint destTok 253 mint 170
  disjBal : spansDisjoint (AccountView.dataPtr vaultPda + 64) 8 (AccountView.dataPtr destTok + 64) 8
  tokNonDup : s.mem tokProg = ABI.nonDupMarker
  mintNonDup : s.mem mint = ABI.nonDupMarker
  vaultNonDup : s.mem vaultPda = ABI.nonDupMarker
  tokKey : accKey s tokProg = splTokenProgId
  dexMint : accKey s mint = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint)
  dexVault : accKey s vaultPda = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda)
  destNeVault : accKey s destTok ≠ accKey s vaultPda
  mintNeDest : accKey s mint ≠ accKey s destTok
  vaultNeMint : accKey s vaultPda ≠ accKey s mint
  vaultOwn : accOwner s vaultPda = splTokenProgId
  mintOwn : accOwner s mint = splTokenProgId
  destOwn : accOwner s destTok = splTokenProgId
  vaultSz : s.readU64 (vaultPda + ABI.accDataLenOffset) = 165
  mintSz : s.readU64 (mint + ABI.accDataLenOffset) = 82
  destSz : s.readU64 (destTok + ABI.accDataLenOffset) = 165
  vaultWritable : SplTokenSpecs.accCallerWritable s vaultPda = true
  destWritable : SplTokenSpecs.accCallerWritable s destTok = true
  mintInit : s.mem (AccountView.dataPtr mint + 45) = 1
  mintDec : s.mem (AccountView.dataPtr mint + 44) = s.mem (AccountView.dataPtr dex + DexOff.decimals)
  vaultInit : s.mem (AccountView.dataPtr vaultPda + 108) = 1
  destInit : s.mem (AccountView.dataPtr destTok + 108) = 1
  vaultMint : readPubkey s (AccountView.dataPtr vaultPda) = accKey s mint
  destMint : readPubkey s (AccountView.dataPtr destTok) = accKey s mint
  vaultNN : s.readU32 (AccountView.dataPtr vaultPda + 109) = 0
  destNN : s.readU32 (AccountView.dataPtr destTok + 109) = 0
  vaultAuth : readPubkey s (AccountView.dataPtr vaultPda + 32) = accKey s vaultPda
  noDel : s.readU32 (AccountView.dataPtr vaultPda + 72) ≠ 1 ∨
    readPubkey s (AccountView.dataPtr vaultPda + 76) ≠ accKey s vaultPda
  debit : amount.toNat ≤ (splBalance s vaultPda).toNat
  credit : (splBalance s destTok).toNat + amount.toNat < 2 ^ 64
  slots : ∀ a ∈ [vaultPda, mint, destTok], CallerAccount s a
  pda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey s dex) (s.mem (AccountView.dataPtr dex + DexOff.vaultBump)))
    s.callerProgramId = pubkeyToBytes (accKey s vaultPda)
  offCurve : ConcreteIsOffCurvePda (accKey s vaultPda)

private theorem invoke_baseline {s t : SvmState} {ix infos n seeds ns rc : UInt64}
    (run : sysInvokeSignedC ix infos n seeds ns s = .ok rc t) :
    t.cpiBaselineMem = (if s.cpiBaselineMem.isSome then some t.mem else s.cpiBaselineMem) := by
  unfold sysInvokeSignedC at run
  dsimp only at run
  repeat first | split at run | contradiction
  all_goals cases run
  all_goals simp_all

private theorem tokenTransferCheckedSigned_ok_baseline {s t : SvmState} {tok src mint dst auth : AccountView}
    {amt : UInt64} {dec bump : UInt8} {tag : UInt32} {seed : Ptr}
    (h : CPI.tokenTransferCheckedSigned tok src mint dst auth amt dec tag seed bump s = .ok () t)
    (hB : s.cpiBaselineMem.isSome = true) :
    t.cpiBaselineMem = some t.mem := by
  have hDef : CPI.tokenTransferCheckedSigned tok src mint dst auth amt dec tag seed bump s =
      (do
        let sbuf ← stackAlloc 104
        storeU64 sbuf 0 src
        storeU64 sbuf 8 mint
        storeU64 sbuf 16 dst
        storeU64 sbuf 24 auth
        let seedBuf := sbuf + 32
        let seedsArr := sbuf + 40
        let signersArr := sbuf + 88
        storeU32 seedBuf 0 tag
        storeU8 seedBuf 4 bump
        storeU64 seedsArr 0 seedBuf
        storeU64 seedsArr 8 4
        storeU64 seedsArr 16 seed
        storeU64 seedsArr 24 32
        storeU64 seedsArr 32 (seedBuf + 4)
        storeU64 seedsArr 40 1
        storeU64 signersArr 0 seedsArr
        storeU64 signersArr 8 3
        SplTokenSpecs.mirrorExecTransferChecked tok sbuf amt dec signersArr) s := rfl
  rw [hDef] at h
  unfold SplTokenSpecs.mirrorExecTransferChecked CPI.writeMeta CPI.writeAccountInfo
    CPI.writeInstruction AccountView.dataLen stackAlloc rawStackAlloc storeU64 storeU32 storeU8 loadU64
    rawStoreU64 rawStoreU32 rawStoreU8 rawLoadU64 rawLoadU8 at h
  dsimp only [bind, SolanaM.bind, pure, SolanaM.pure] at h
  split at h
  · rename_i rc s33 h33
    obtain ⟨-, rfl⟩ := (require_ok_iff ..).mp h
    have hW64 : ∀ (st : SvmState) p v, (st.writeU64 p v).cpiBaselineMem = st.cpiBaselineMem := fun _ _ _ => rfl
    have hW32 : ∀ (st : SvmState) p v, (st.writeU32 p v).cpiBaselineMem = st.cpiBaselineMem := fun _ _ _ => rfl
    have hW8 : ∀ (st : SvmState) p v, (st.writeU8 p v).cpiBaselineMem = st.cpiBaselineMem := fun _ _ _ => rfl
    rw [invoke_baseline h33]
    simp only [hW64, hW32, hW8, hB, ↓reduceIte]
  · cases h

private theorem memEqRangeBool_congr_right (len : Nat) (base : UInt64) {bmem m1 m2 : UInt64 → UInt8}
    (hNW : base.toNat + len ≤ 2 ^ 64)
    (hEq : ∀ x : UInt64, base.toNat ≤ x.toNat → x.toNat < base.toNat + len → m1 x = m2 x) :
    memEqRangeBool bmem m1 base len = memEqRangeBool bmem m2 base len := by
  induction len generalizing base with
  | zero => simp [memEqRangeBool]
  | succ n ih =>
    have hCur : m1 base = m2 base := hEq base (Nat.le_refl _) (by omega)
    cases n with
    | zero => simp [memEqRangeBool, hCur]
    | succ m =>
      have h1 : (base + 1).toNat = base.toNat + 1 := u64_add_toNat_noWrap (by
        have : (1 : UInt64).toNat = 1 := rfl
        omega)
      have hRec := ih (base + 1) (by omega) fun x hx1 hx2 => hEq x (by omega) (by omega)
      change (bmem base == m1 base && memEqRangeBool bmem m1 (base + 1) (m + 1)) =
        (bmem base == m2 base && memEqRangeBool bmem m2 (base + 1) (m + 1))
      rw [hCur, hRec]

private theorem dataPtr_add_toNat {a off : UInt64} (h : a.toNat + 88 + off.toNat < 2 ^ 64) :
    (AccountView.dataPtr a + off).toNat = a.toNat + 88 + off.toNat := by
  have hD := dataPtr_toNat_of_lt (a := a) (by omega)
  rw [u64_add_toNat_noWrap (by omega), hD]

private structure CoreCfgEq (s t : SvmState) : Prop where
  cpi : t.cpiHandler = s.cpiHandler
  alloc : t.txDataAllocated = s.txDataAllocated
  cid : t.callerProgramId = s.callerProgramId
  priv : t.callerSlotPrivileges = s.callerSlotPrivileges
  base : t.cpiBaselineMem = s.cpiBaselineMem
  slots : t.cpiBaselineSlots = s.cpiBaselineSlots
  linked : t.linkedCalleeProgs = s.linkedCalleeProgs

private theorem CoreCfgEq.refl (s : SvmState) : CoreCfgEq s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem CoreCfgEq.trans {s t u : SvmState} (h1 : CoreCfgEq s t) (h2 : CoreCfgEq t u) :
    CoreCfgEq s u :=
  ⟨h2.cpi.trans h1.cpi, h2.alloc.trans h1.alloc, h2.cid.trans h1.cid, h2.priv.trans h1.priv,
    h2.base.trans h1.base, h2.slots.trans h1.slots, h2.linked.trans h1.linked⟩

private theorem CoreCfgEq.of_writeU64 {s t : SvmState} {p v : UInt64} (h : CoreCfgEq s t) :
    CoreCfgEq s (t.writeU64 p v) :=
  ⟨h.cpi, h.alloc, h.cid, h.priv, h.base, h.slots, h.linked⟩

local macro "uomega" : tactic =>
  `(tactic| (
    try simp only [UInt64.reduceToNat, DexOff.size, Dex.size, DexOff.vaultBalance, Dex.vaultBalanceOff,
      PflOff.size, MktOff.size, ABI.accKeyOffset, ABI.accDataLenOffset, ABI.accLamportsOffset,
      SPL_TOKEN_AMOUNT_OFF] at *
    omega))

private theorem coreWriteFoot_avoids {dex subj base sz subjLen : UInt64}
    (hDex : inAccMem dex 224) (hSubj : inAccMem subj (88 + subjLen.toNat)) (hSubjGe : 408 ≤ subjLen.toNat)
    (hD : dex.toNat + 224 ≤ base.toNat ∨ base.toNat + sz.toNat ≤ dex.toNat + 176)
    (hS : subj.toNat + 88 + subjLen.toNat ≤ base.toNat ∨ base.toNat + sz.toNat ≤ subj.toNat + 176) :
    Avoids base sz (coreWriteFoot dex subj) := by
  have hDD := dataPtr_add_toNat (a := dex) (off := 88) (Nat.lt_of_le_of_lt (by uomega) hDex.2)
  have hSD := dataPtr_add_toNat (a := subj) (off := 88) (Nat.lt_of_le_of_lt (by uomega) hSubj.2)
  intro x hx hw
  unfold inSpan at hx
  rcases hw with hw | hw
  · unfold inSpan at hw
    uomega
  · unfold inSpan at hw
    uomega

private theorem coreWriteFoot_avoids_sub {dex subj a : AccountView} {sz : UInt64} {subjLen : UInt64}
    (hDex : inAccMem dex 224) (hSubj : inAccMem subj (88 + subjLen.toNat)) (hSubjGe : 408 ≤ subjLen.toNat)
    (dD : spansDisjoint dex 224 a sz) (dS : spansDisjoint subj (88 + subjLen) a sz) :
    Avoids a sz (coreWriteFoot dex subj) := by
  have hEq : (88 + subjLen).toNat = 88 + subjLen.toNat :=
    u64_add_toNat_noWrap (Nat.lt_of_le_of_lt (by uomega) hSubj.2)
  exact coreWriteFoot_avoids hDex hSubj hSubjGe (dD.imp (fun h => by uomega) (fun h => by uomega))
    (dS.imp (fun h => by uomega) (fun h => by uomega))

private theorem coreWriteFoot_avoids_dexPrefix {dex subj base sz : UInt64} {subjLen : UInt64}
    (hDex : inAccMem dex 224) (hLo : dex.toNat ≤ base.toNat) (hHi : base.toNat + sz.toNat ≤ dex.toNat + 176)
    (hSubj : inAccMem subj (88 + subjLen.toNat)) (hSubjGe : 408 ≤ subjLen.toNat)
    (dDS : spansDisjoint dex 224 subj (88 + subjLen)) :
    Avoids base sz (coreWriteFoot dex subj) := by
  have hEq : (88 + subjLen).toNat = 88 + subjLen.toNat :=
    u64_add_toNat_noWrap (Nat.lt_of_le_of_lt (by uomega) hSubj.2)
  exact coreWriteFoot_avoids hDex hSubj hSubjGe (Or.inr hHi)
    (dDS.symm.imp (fun h => by uomega) (fun h => by uomega))

private theorem readU64_of_accKeep {sW s : SvmState} {base sz off : UInt64}
    (hKeep : AccMemUnchanged sW s base sz) (hNW : base.toNat + sz.toNat ≤ 2 ^ 64)
    (hFit : off.toNat + 8 ≤ sz.toNat) :
    memReadU64 sW.mem (base + off) = memReadU64 s.mem (base + off) := by
  have hOff : (base + off).toNat = base.toNat + off.toNat := u64_add_toNat_noWrap (by uomega)
  refine memReadU64_eq_of_8bytes fun k hk => ?_
  have := add_ofNat_eq (b := base + off) (n := 8) (by uomega) hk
  exact hKeep _ ⟨by uomega, by uomega⟩

private theorem core_spl_tail_succeeds {s sW : SvmState} {dex subj tokProg vaultPda mint destTok : AccountView}
    {amount : UInt64} {subjLen : UInt64}
    (spl : CoreSplFacts s dex tokProg vaultPda mint destTok amount)
    (hSubjSpan : inAccMem subj (88 + subjLen.toNat)) (hSubjGe : 408 ≤ subjLen.toNat)
    (hDisjSD : spansDisjoint subj (88 + subjLen) dex 224)
    (hDisjSV : spansDisjoint subj (88 + subjLen) vaultPda 253)
    (hDisjSM : spansDisjoint subj (88 + subjLen) mint 170)
    (hDisjSDt : spansDisjoint subj (88 + subjLen) destTok 253)
    (hDisjST : spansDisjoint subj (88 + subjLen) tokProg 88)
    (hFrame : MemStackOr s sW (coreWriteFoot dex subj)) (hCfg : CoreCfgEq s sW)
    (hBaseOk : CoreBaselineOk s dex subj subjLen) (hRoom : StackRoom sW 449) :
    ∃ s', CPI.tokenTransferCheckedSigned tokProg vaultPda mint destTok vaultPda amount
        (s.mem (AccountView.dataPtr dex + DexOff.decimals))
        TAG_DEX_VAULT (AccountView.keyPtr dex) (s.mem (AccountView.dataPtr dex + DexOff.vaultBump)) sW = .ok () s' ∧
      splBalance s' vaultPda = splBalance s vaultPda - amount ∧
      splBalance s' destTok = splBalance s destTok + amount ∧
      MemStackOr sW s' (transferBalanceWrites vaultPda destTok) ∧
      (s.cpiBaselineMem.isSome = true → s'.cpiBaselineMem = some s'.mem) := by
  have mkKeep : ∀ {a sz : UInt64}, inAccMem a sz.toNat →
      spansDisjoint dex 224 a sz → spansDisjoint subj (88 + subjLen) a sz →
      AccMemUnchanged sW s a sz := fun {a sz} hSp hD hS x hx =>
    (hFrame.accMemUnchanged hSp
      (coreWriteFoot_avoids_sub spl.dexSpan hSubjSpan hSubjGe hD hS) x hx).symm
  have keepV := mkKeep spl.vaultSpan spl.disjDV hDisjSV
  have keepM := mkKeep spl.mintSpan spl.disjDM hDisjSM
  have keepD := mkKeep spl.destSpan spl.disjDD hDisjSDt
  have keepT := mkKeep spl.tokSpan spl.disjDT hDisjST
  have keepA : AccMemUnchanged sW s vaultPda 88 := fun x hx =>
    keepV x ⟨hx.1, (by
      unfold inSpan at hx
      uomega)⟩
  have keepDex176 : AccMemUnchanged sW s dex 176 := fun x hx =>
    (hFrame.accMemUnchanged ⟨spl.dexSpan.1, Nat.lt_of_le_of_lt (by uomega) spl.dexSpan.2⟩
      (coreWriteFoot_avoids_dexPrefix (base := dex) (sz := 176) spl.dexSpan (Nat.le_refl _) (Nat.le_refl _)
        hSubjSpan hSubjGe (spansDisjoint_symm hDisjSD)) x hx).symm
  obtain ⟨kT, kV, kM, kD, kA, oV, oM, oD, zV, zM, zD, wV, wD, mI, mDec, vS, dS, vM, dM, vA, vP, vN, dN,
      vDel, bV, bD⟩ :=
    SplTransport.acct_reads keepT keepV keepM keepD keepA
      spl.tokSpan spl.vaultSpan spl.mintSpan spl.destSpan
      ⟨spl.vaultSpan.1, Nat.lt_of_le_of_lt (by uomega) spl.vaultSpan.2⟩
  have hD8 : (AccountView.keyPtr dex).toNat = dex.toNat + 8 :=
    u64_add_toNat_noWrap (Nat.lt_of_le_of_lt (by uomega) spl.dexSpan.2)
  have hKeyDex : accKey sW dex = accKey s dex :=
    readPubkey_eq_of_memEqRange (Nat.le_of_lt (Nat.lt_of_le_of_lt (by uomega) spl.dexSpan.2)) fun x hx =>
      keepDex176 x ⟨Nat.le_trans (by uomega) hx.1, Nat.lt_of_lt_of_le hx.2 (by uomega)⟩
  have hWrEq : ∀ a ∈ [vaultPda, destTok], SplTokenSpecs.accCallerWritable sW a =
      SplTokenSpecs.accCallerWritable s a := fun a ha => by
    unfold SplTokenSpecs.accCallerWritable
    rw [hCfg.priv]
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [wV]
    · rw [List.mem_singleton.mp ha, wD]
  have hBaseW : sW.cpiBaselineMem.isSome = true →
      cpiDirectDiffValid (sW.cpiBaselineMem.getD sW.mem) sW.mem sW.callerProgramId sW.cpiBaselineSlots = true ∧
      ∀ sl ∈ sW.cpiBaselineSlots, STACK_MEM_HI.toNat ≤ sl.1.toNat ∧
        sl.1.toNat + 88 + (memReadU64 (sW.cpiBaselineMem.getD sW.mem) (sl.1 + 80)).toNat < 2 ^ 64 := by
    intro hSome
    obtain ⟨bmem, hbEq, hValidS, hAllSl⟩ := hBaseOk (hCfg.base ▸ hSome)
    rw [hCfg.base, hbEq, hCfg.cid, hCfg.slots]
    dsimp only [Option.getD]
    refine ⟨?_, fun sl hsl => ⟨(hAllSl sl hsl).1, (hAllSl sl hsl).2.1⟩⟩
    unfold cpiDirectDiffValid at hValidS ⊢
    rw [List.all_eq_true] at hValidS ⊢
    intro sl hsl
    have hsOk := hValidS sl hsl
    obtain ⟨hSlLo, hSlNW, hCase⟩ := hAllSl sl hsl
    dsimp only at hsOk ⊢
    rcases hCase with ⟨hWTrue, hOwnEq, hAv80⟩ | ⟨hDjD, hDjS⟩
    · have hSl80 : (sl.1 + 80).toNat = sl.1.toNat + 80 := u64_add_toNat_noWrap (by uomega)
      have hLenEq : memReadU64 sW.mem (sl.1 + 80) = memReadU64 s.mem (sl.1 + 80) :=
        memReadU64_eq_of_8bytes fun k hk => by
          have := add_ofNat_eq (b := sl.1 + 80) (n := 8) (by uomega) hk
          exact (hFrame.accMemUnchanged ⟨by uomega, by uomega⟩ hAv80 _ ⟨by uomega, by uomega⟩).symm
      simpa only [hWTrue, Bool.not_true, Bool.false_eq_true, hOwnEq, ↓reduceIte, hLenEq] using hsOk
    · have hEqS : (88 + memReadU64 bmem (sl.1 + 80)).toNat = 88 + (memReadU64 bmem (sl.1 + 80)).toNat :=
        u64_add_toNat_noWrap (by uomega)
      have hKeepSl : AccMemUnchanged sW s sl.1 (88 + memReadU64 bmem (sl.1 + 80)) :=
        mkKeep ⟨hSlLo, by uomega⟩ (spansDisjoint_symm hDjD) (spansDisjoint_symm hDjS)
      have hRng : ∀ (off : UInt64) (len : Nat), off.toNat + len ≤ 88 + (memReadU64 bmem (sl.1 + 80)).toNat →
          memEqRangeBool bmem sW.mem (sl.1 + off) len = memEqRangeBool bmem s.mem (sl.1 + off) len :=
        fun off len hFit => by
          have := u64_add_toNat_noWrap (a := sl.1) (b := off) (by uomega)
          exact memEqRangeBool_congr_right len (sl.1 + off) (by uomega) fun x hx1 hx2 =>
            hKeepSl x ⟨by uomega, by uomega⟩
      have h40 := hRng 40 32 (by uomega)
      have h88b := hRng 88 (memReadU64 bmem (sl.1 + 80)).toNat (by uomega)
      have h72 := readU64_of_accKeep hKeepSl (off := 72) (by uomega) (by uomega)
      have h80 := readU64_of_accKeep hKeepSl (off := 80) (by uomega) (by uomega)
      rwa [h40, h72, h80, h88b]
  have hInp : TransferInputsGeneral sW tokProg vaultPda mint destTok vaultPda amount
      (s.mem (AccountView.dataPtr dex + DexOff.decimals)) :=
    { handler := hCfg.cpi.trans spl.handler
      budget := hCfg.alloc.symm ▸ spl.budget
      tokenSpan := spl.tokSpan, sourceSpan := spl.vaultSpan, mintSpan := spl.mintSpan
      destSpan := spl.destSpan, authoritySpan := ⟨spl.vaultSpan.1, Nat.lt_of_le_of_lt (by uomega) spl.vaultSpan.2⟩
      tokenKey := kT.trans spl.tokKey, sourceOwner := oV.trans spl.vaultOwn
      mintOwner := oM.trans spl.mintOwn, destOwner := oD.trans spl.destOwn
      sourceSize := zV.trans spl.vaultSz, mintSize := zM.trans spl.mintSz, destSize := zD.trans spl.destSz
      sourceWritable := (hWrEq vaultPda (by simp)).trans spl.vaultWritable
      destWritable := (hWrEq destTok (by simp)).trans spl.destWritable
      mintInitialized := mI.trans spl.mintInit, mintDecimals := mDec.trans spl.mintDec
      sourceInitialized := vS.trans spl.vaultInit, destInitialized := dS.trans spl.destInit
      sourceMint := vM.trans (spl.vaultMint.trans kM.symm), destMint := dM.trans (spl.destMint.trans kM.symm)
      sourceNonNative := vN.trans spl.vaultNN, destNonNative := dN.trans spl.destNN
      sourceAuthority := vA.trans (spl.vaultAuth.trans kA.symm)
      noMatchingDelegate := by
        rw [vDel, vP, kA]
        exact spl.noDel
      distinct := fun he => spl.destNeVault.symm ((kV.symm.trans he).trans kD)
      mintDistinct := fun he => spl.mintNeDest ((kM.symm.trans he).trans kD)
      srcMintDistinct := fun he => spl.vaultNeMint ((kV.symm.trans he).trans kM)
      authCanonical := ⟨fun _ => rfl, fun h => absurd ((kA.symm.trans h).trans kD) spl.destNeVault.symm,
        fun h => absurd ((kA.symm.trans h).trans kM) spl.vaultNeMint⟩
      balanceDisjoint := spl.disjBal, srcDstDisjoint := spl.disjVD
      srcMintDisjoint := spl.disjVM, dstMintDisjoint := spl.disjDMt
      debit := bV.symm ▸ spl.debit, credit := bD.symm ▸ spl.credit
      baseline := hBaseW, directMode := hCfg.linked ▸ spl.directMode
      callerSlots := fun a ha => by
        have hCa := spl.slots a (by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha ⊢
          rcases ha with h | h | h | h
          all_goals simp [h])
        unfold CallerAccount at hCa ⊢
        rwa [hCfg.priv] }
  have hSeedSpan : inAccMem (AccountView.keyPtr dex) 32 :=
    ⟨Nat.le_trans spl.dexSpan.1 (by uomega), Nat.lt_of_le_of_lt (by uomega) spl.dexSpan.2⟩
  have hPdaW : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (readPubkey sW (AccountView.keyPtr dex))
        (s.mem (AccountView.dataPtr dex + DexOff.vaultBump))) sW.callerProgramId =
      pubkeyToBytes (accKey sW vaultPda) := by
    rw [hCfg.cid, kV]
    exact (congrArg (fun k => pdaDerive (pda3SeedsBytes TAG_DEX_VAULT k _) s.callerProgramId)
      hKeyDex).trans spl.pda
  obtain ⟨s', hRun, hPost⟩ := tokenTransferCheckedSigned_exec_ok_general hInp hRoom hSeedSpan
    (hCfg.cid ▸ spl.callerLen) hPdaW (kV.symm ▸ spl.offCurve)
  exact ⟨s', hRun, hPost.sourceBalance.trans (congrArg (· - amount) bV),
    hPost.destBalance.trans (congrArg (· + amount) bD), hPost.memory,
    fun hSome => tokenTransferCheckedSigned_ok_baseline hRun (hCfg.base ▸ hSome)⟩

private theorem core_checkOwnedMagic_ok {acc : AccountView} {progId : Ptr} {exactLen : UInt64} {magic : UInt32}
    {err : UInt64} {s : SvmState} (hO : accOwner s acc = readPubkey s progId)
    (hL : s.readU64 (acc + ABI.accDataLenOffset) = exactLen) (hM : s.readU32 (AccountView.dataPtr acc + 0) = magic) :
    LeanSVM.Verify.checkOwnedMagic acc progId exactLen magic err s = .ok () s :=
  bind_step (fwd_checkOwned acc progId exactLen s hO hL).run
    (fwd_checkMagic acc magic err s (by simpa only [u64_add_0] using! hM)).run

private theorem core_checkDexVaultAndMint_ok {dex mint vaultPda tokProg : AccountView} {s : SvmState}
    (hT : s.mem tokProg = ABI.nonDupMarker) (hM : s.mem mint = ABI.nonDupMarker)
    (hV : s.mem vaultPda = ABI.nonDupMarker) (hTok : accKey s tokProg = splTokenProgId)
    (hMint : accKey s mint = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint))
    (hVault : accKey s vaultPda = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda))
    (hMintOwn : accOwner s mint = accKey s tokProg)
    (hVaultOwn : accOwner s vaultPda = accKey s tokProg) :
    Core.Kernels.checkDexVaultAndMint (AccountView.dataPtr dex) mint vaultPda tokProg s = .ok () s :=
  bind_step ((AccountView.requireNonDup_ok_iff ..).mpr ⟨hT, rfl⟩)
    (bind_step ((AccountView.requireNonDup_ok_iff ..).mpr ⟨hM, rfl⟩)
    (bind_step ((AccountView.requireNonDup_ok_iff ..).mpr ⟨hV, rfl⟩)
    (bind_step ((TypedVaultSpecs.kernel_checkToken_iff _ _ _).mpr ⟨Or.inl hTok, rfl⟩)
    (bind_step ((requireKeyEq_ok_iff ..).mpr ⟨hMint, rfl⟩)
    (bind_step ((requireKeyEq_ok_iff ..).mpr ⟨hVault, rfl⟩)
    (bind_step ((requireKeyEq_ok_iff ..).mpr ⟨hMintOwn, rfl⟩)
      ((requireKeyEq_ok_iff ..).mpr ⟨hVaultOwn, rfl⟩)))))))

private theorem core_pubkeyIsZero_false {p : Ptr} {s : SvmState} (h : readPubkey s p ≠ Pubkey.zero) :
    Core.Kernels.pubkeyIsZero p s = .ok false s :=
  (fwd_pubkeyIsZero_false p s h).run

private theorem avoids_transferBalanceWrites {a vaultPda destTok p sz aSz : UInt64}
    (hV : inAccMem vaultPda 253) (hD : inAccMem destTok 253)
    (hSub : a.toNat ≤ p.toNat ∧ p.toNat + sz.toNat ≤ a.toNat + aSz.toNat)
    (dV : spansDisjoint a aSz vaultPda 253) (dD : spansDisjoint a aSz destTok 253) :
    Avoids p sz (transferBalanceWrites vaultPda destTok) := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h253 : (253 : UInt64).toNat = 253 := rfl
  have hV64 := dataPtr_add_toNat (a := vaultPda) (off := 64) (by
    have := hV.2
    omega)
  have hD64 := dataPtr_add_toNat (a := destTok) (off := 64) (by
    have := hD.2
    omega)
  intro x hx hw
  unfold inSpan at hx
  unfold transferBalanceWrites inSpan at hw
  unfold spansDisjoint at dV dD
  rcases hw with hw | hw
  · rcases dV with h | h
    all_goals uomega
  · rcases dD with h | h
    all_goals uomega

private theorem core_dex_spl_tail {s s1 : SvmState} {dex subj tokProg vaultPda mint destTok : AccountView}
    {subjOff subjLen dTotOff amount err1 err2 : UInt64}
    (spl : CoreSplFacts s dex tokProg vaultPda mint destTok amount)
    (hSubjSpan : inAccMem subj (88 + subjLen.toNat)) (hSubjGe : 408 ≤ subjLen.toNat)
    (hSubjOff : 88 ≤ subjOff.toNat ∧ subjOff.toNat + 8 ≤ 408)
    (hDTotOff : 96 ≤ dTotOff.toNat ∧ dTotOff.toNat + 8 ≤ 136)
    (hDisjSD : spansDisjoint subj (88 + subjLen) dex 224)
    (hDisjSV : spansDisjoint subj (88 + subjLen) vaultPda 253)
    (hDisjSM : spansDisjoint subj (88 + subjLen) mint 170)
    (hDisjSDt : spansDisjoint subj (88 + subjLen) destTok 253)
    (hDisjST : spansDisjoint subj (88 + subjLen) tokProg 88)
    (hFrame1 : MemStackOr s s1 (inSpan (AccountView.dataPtr subj + subjOff) 8))
    (hCfg1 : CoreCfgEq s s1) (hBaseOk : CoreBaselineOk s dex subj subjLen)
    (hDTotGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + dTotOff)).toNat)
    (hVBalGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat)
    (hRoom1 : StackRoom s1 449) :
    ∃ s',
      (do
        let _ ← LeanSVM.subU64At (AccountView.dataPtr dex) dTotOff amount err1
        let _ ← LeanSVM.subU64At (AccountView.dataPtr dex) DexOff.vaultBalance amount err2
        let dec ← loadU8 (AccountView.dataPtr dex) DexOff.decimals
        let bump ← loadU8 (AccountView.dataPtr dex) DexOff.vaultBump
        CPI.tokenTransferCheckedSigned tokProg vaultPda mint destTok vaultPda amount dec
          TAG_DEX_VAULT (AccountView.keyPtr dex) bump) s1 = .ok () s' ∧
      s'.readU64 (AccountView.dataPtr subj + subjOff) = s1.readU64 (AccountView.dataPtr subj + subjOff) ∧
      s'.readU64 (AccountView.dataPtr dex + dTotOff) = s.readU64 (AccountView.dataPtr dex + dTotOff) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) =
        s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount ∧
      splBalance s' vaultPda = splBalance s vaultPda - amount ∧
      splBalance s' destTok = splBalance s destTok + amount ∧
      MemStackOr s s' (fun x => inSpan (AccountView.dataPtr subj + subjOff) 8 x ∨
        inSpan (AccountView.dataPtr dex + dTotOff) 8 x ∨
        inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x ∨
        transferBalanceWrites vaultPda destTok x) ∧
      (s.cpiBaselineMem.isSome = true → s'.cpiBaselineMem = some s'.mem) := by
  have hDx1 := spl.dexSpan.1
  have hDx2 := spl.dexSpan.2
  have hSb1 := hSubjSpan.1
  have hSb2 := hSubjSpan.2
  have hDD := dataPtr_toNat_of_lt (a := dex) (by uomega)
  have hSubjPt := dataPtr_add_toNat (a := subj) (off := subjOff) (by uomega)
  have hDTotPt := dataPtr_add_toNat (a := dex) (off := dTotOff) (by uomega)
  have hDVBPt := dataPtr_add_toNat (a := dex) (off := DexOff.vaultBalance) (by uomega)
  have hD88 := dataPtr_add_toNat (a := dex) (off := 88) (by uomega)
  have hS88 := dataPtr_add_toNat (a := subj) (off := 88) (by uomega)
  have hEqS : (88 + subjLen).toNat = 88 + subjLen.toNat := u64_add_toNat_noWrap (by uomega)
  have hDisjSD' := hDisjSD
  unfold spansDisjoint at hDisjSD'
  have hSubjAvoidDex : ∀ (p sz : UInt64), dex.toNat ≤ p.toNat → p.toNat + sz.toNat ≤ dex.toNat + 224 →
      Avoids p sz (inSpan (AccountView.dataPtr subj + subjOff) 8) := fun p sz hp1 hp2 x hx hw => by
    unfold inSpan at hx hw
    rcases hDisjSD' with hd | hd
    all_goals uomega
  have hDTot1 : s1.readU64 (AccountView.dataPtr dex + dTotOff) = s.readU64 (AccountView.dataPtr dex + dTotOff) :=
    readU64_outside_writes hFrame1 ⟨by uomega, by uomega⟩ (hSubjAvoidDex _ 8 (by uomega) (by uomega))
  have hDVB1 : s1.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) =
      s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) :=
    readU64_outside_writes hFrame1 ⟨by uomega, by uomega⟩ (hSubjAvoidDex _ 8 (by uomega) (by uomega))
  let s2 := s1.writeU64 (AccountView.dataPtr dex + dTotOff) (s.readU64 (AccountView.dataPtr dex + dTotOff) - amount)
  have hStep2 : LeanSVM.subU64At (AccountView.dataPtr dex) dTotOff amount err1 s1 =
      .ok (s.readU64 (AccountView.dataPtr dex + dTotOff) - amount) s2 := by
    simpa only [hDTot1] using (fwd_subU64AtErr (AccountView.dataPtr dex) dTotOff amount err1 s1
      (hDTot1.symm ▸ hDTotGe) (by uomega)).run
  have hDisjDTotVb : spansDisjoint (AccountView.dataPtr dex + dTotOff) 8
      (AccountView.dataPtr dex + DexOff.vaultBalance) 8 := Or.inr (by uomega)
  have hDVB2 : s2.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) =
      s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) :=
    (readU64_writeU64_disjoint_span s1 _ _ _ (by uomega) (by uomega) hDisjDTotVb).trans hDVB1
  let s3 := s2.writeU64 (AccountView.dataPtr dex + DexOff.vaultBalance)
    (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount)
  have hStep3 : LeanSVM.subU64At (AccountView.dataPtr dex) DexOff.vaultBalance amount err2 s2 =
      .ok (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount) s3 := by
    simpa only [hDVB2] using (fwd_subU64AtErr (AccountView.dataPtr dex) DexOff.vaultBalance amount err2 s2
      (hDVB2.symm ▸ hVBalGe) (by uomega)).run
  have hFr12 : MemStackOr s1 s2 (inSpan (AccountView.dataPtr dex + dTotOff) 8) := memStackOr_writeU64 _ (by uomega)
  have hFr23 : MemStackOr s2 s3 (inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8) :=
    memStackOr_writeU64 _ (by uomega)
  have hExactPre : MemStackOr s s3 (fun x => inSpan (AccountView.dataPtr subj + subjOff) 8 x ∨
      inSpan (AccountView.dataPtr dex + dTotOff) 8 x ∨
      inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x) :=
    (hFrame1.trans (hFr12.trans hFr23)).weaken fun _ hx =>
      hx.elim Or.inl fun h => h.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr)
  have hCorePre : MemStackOr s s3 (coreWriteFoot dex subj) :=
    hExactPre.weaken fun x hx => by
      unfold coreWriteFoot inSpan
      unfold inSpan at hx
      rcases hx with h | h | h
      · exact .inr ⟨by uomega, by uomega⟩
      · exact .inl ⟨by uomega, by uomega⟩
      · exact .inl ⟨by uomega, by uomega⟩
  have hDexPreByte : ∀ (off : UInt64), off.toNat < 88 →
      s3.mem (AccountView.dataPtr dex + off) = s.mem (AccountView.dataPtr dex + off) := fun off hoff => by
    have := dataPtr_add_toNat (a := dex) (off := off) (by uomega)
    exact readU8_outside_writes hCorePre ⟨by uomega, by uomega⟩
      (coreWriteFoot_avoids_dexPrefix spl.dexSpan (by uomega) (by uomega) hSubjSpan hSubjGe
        (spansDisjoint_symm hDisjSD))
  obtain ⟨s', hSplRun, hVBal', hDBal', hTailFr, hBase'⟩ :=
    core_spl_tail_succeeds spl hSubjSpan hSubjGe
      hDisjSD hDisjSV hDisjSM hDisjSDt hDisjST hCorePre hCfg1.of_writeU64.of_writeU64 hBaseOk hRoom1
  have hRunAll :
      (do
        let _ ← LeanSVM.subU64At (AccountView.dataPtr dex) dTotOff amount err1
        let _ ← LeanSVM.subU64At (AccountView.dataPtr dex) DexOff.vaultBalance amount err2
        let dec ← loadU8 (AccountView.dataPtr dex) DexOff.decimals
        let bump ← loadU8 (AccountView.dataPtr dex) DexOff.vaultBump
        CPI.tokenTransferCheckedSigned tokProg vaultPda mint destTok vaultPda amount dec
          TAG_DEX_VAULT (AccountView.keyPtr dex) bump) s1 = .ok () s' := by
    refine bind_step hStep2 (bind_step hStep3
      (bind_step ((loadU8_ok_iff ..).mpr ⟨rfl, rfl⟩) (bind_step ((loadU8_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_)))
    dsimp only [SvmState.readU8]
    rw [hDexPreByte DexOff.decimals (by decide), hDexPreByte DexOff.vaultBump (by decide)]
    exact hSplRun
  have hAvTailDex := avoids_transferBalanceWrites spl.vaultSpan spl.destSpan
    (p := AccountView.dataPtr dex) (sz := 136) ⟨by uomega, by uomega⟩ spl.disjDV spl.disjDD
  have hAvTailSubj := avoids_transferBalanceWrites spl.vaultSpan spl.destSpan
    (p := AccountView.dataPtr subj + subjOff) (sz := 8) ⟨by uomega, by uomega⟩ hDisjSV hDisjSDt
  have hSubjKeep : s'.readU64 (AccountView.dataPtr subj + subjOff) =
      s1.readU64 (AccountView.dataPtr subj + subjOff) :=
    (readU64_outside_writes hTailFr ⟨by uomega, by uomega⟩ hAvTailSubj).trans
      (readU64_outside_writes (hFr12.trans hFr23) ⟨by uomega, by uomega⟩ fun x hx hw => by
        unfold inSpan at hx
        rcases hw with hw | hw
        all_goals unfold inSpan at hw
        all_goals rcases hDisjSD' with h | h
        all_goals uomega)
  have hTailDex : ∀ (off : UInt64), off.toNat + 8 ≤ 136 →
      s'.readU64 (AccountView.dataPtr dex + off) = s3.readU64 (AccountView.dataPtr dex + off) := fun off ho => by
    have := dataPtr_add_toNat (a := dex) (off := off) (by uomega)
    exact readU64_outside_writes hTailFr ⟨by uomega, by uomega⟩ fun x hx hw =>
      hAvTailDex x (by
        unfold inSpan at hx ⊢
        uomega) hw
  have hDTotKeep : s'.readU64 (AccountView.dataPtr dex + dTotOff) =
      s.readU64 (AccountView.dataPtr dex + dTotOff) - amount := by
    rw [hTailDex dTotOff (by uomega),
      readU64_writeU64_disjoint_span s2 _ _ _ (by uomega) (by uomega) (spansDisjoint_symm hDisjDTotVb)]
    exact SvmState.readU64_writeU64_same s1 (AccountView.dataPtr dex + dTotOff) _
  have hVBalKeep : s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) =
      s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount := by
    rw [hTailDex DexOff.vaultBalance (by uomega)]
    exact SvmState.readU64_writeU64_same s2 (AccountView.dataPtr dex + DexOff.vaultBalance) _
  refine ⟨s', hRunAll, hSubjKeep, hDTotKeep, hVBalKeep, hVBal', hDBal', ?_, hBase'⟩
  exact (hExactPre.trans hTailFr).weaken fun _ hx =>
    hx.elim (fun h => h.elim Or.inl fun h => h.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inl))
      (Or.inr ∘ Or.inr ∘ Or.inr)

/-- Core-side premises for `VaultOps.handleWithdrawInsurance` and `VaultOps.handleWithdrawBuffer`. -/
structure CorePoolWithdrawHyps (s : SvmState) (input : Ptr)
    (dex mkt auth destTok mint vaultPda tokProg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (mAuthOff mCashOff dTotOff amount : UInt64) : Prop where
  spl : CoreSplFacts s dex tokProg vaultPda mint destTok amount
  unpack : VaultOps.VaultTransferAccs.unpack input s =
    .ok (dex, mkt, auth, destTok, mint, vaultPda, tokProg, ix, progId) s
  mktSpan : inAccMem mkt (88 + MktOff.size.toNat)
  disjDM : spansDisjoint dex 224 mkt (88 + MktOff.size)
  disjMV : spansDisjoint mkt (88 + MktOff.size) vaultPda 253
  disjMM : spansDisjoint mkt (88 + MktOff.size) mint 170
  disjMD : spansDisjoint mkt (88 + MktOff.size) destTok 253
  disjMT : spansDisjoint mkt (88 + MktOff.size) tokProg 88
  ixLen : ix.len ≥ 9
  amtLoad : s.readU64 (ix.ptr + 1) = amount
  amtPos : amount > 0
  authSig : s.mem (auth + ABI.accIsSignerOffset) ≠ 0
  dexWr : s.mem (dex + ABI.accIsWritableOffset) ≠ 0
  mktWr : s.mem (mkt + ABI.accIsWritableOffset) ≠ 0
  destWr : s.mem (destTok + ABI.accIsWritableOffset) ≠ 0
  vaultWr : s.mem (vaultPda + ABI.accIsWritableOffset) ≠ 0
  dexOwn : accOwner s dex = readPubkey s progId
  dexLen : s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size
  dexMagic : s.readU32 (AccountView.dataPtr dex + DexOff.magic) = MAGIC_DEX
  mktOwn : accOwner s mkt = readPubkey s progId
  mktLen : s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size
  mktMagic : s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET
  mktDex : accKey s dex = readPubkey s (AccountView.dataPtr mkt + MktOff.dex)
  authNZ : readPubkey s (AccountView.dataPtr mkt + mAuthOff) ≠ Pubkey.zero
  authEq : accKey s auth = readPubkey s (AccountView.dataPtr mkt + mAuthOff)
  tokND : s.mem tokProg = ABI.nonDupMarker
  mintND : s.mem mint = ABI.nonDupMarker
  vaultND : s.mem vaultPda = ABI.nonDupMarker
  tokId : accKey s tokProg = splTokenProgId
  dexMint : accKey s mint = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint)
  dexVault : accKey s vaultPda = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda)
  destNeVault : accKey s destTok ≠ accKey s vaultPda
  cashGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr mkt + mCashOff)).toNat
  totGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + dTotOff)).toNat
  vBalGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat
  room : StackRoom s 449
  baseOk : CoreBaselineOk s dex mkt MktOff.size

private theorem core_pool_withdraw_body {s : SvmState} {input : Ptr}
    {dex mkt auth destTok mint vaultPda tokProg : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    {mAuthOff mCashOff dTotOff amount err1 err2 err3 : UInt64}
    (hmCash : 88 ≤ mCashOff.toNat ∧ mCashOff.toNat + 8 ≤ 408)
    (hdTot : 96 ≤ dTotOff.toNat ∧ dTotOff.toNat + 8 ≤ 136)
    (h : CorePoolWithdrawHyps s input dex mkt auth destTok mint vaultPda tokProg ix progId
      mAuthOff mCashOff dTotOff amount) :
    ∃ s',
      (do
        let (dex, mkt, pAuth, destTok, mint, vaultPda, tokProg, ix, progId) ←
          VaultOps.VaultTransferAccs.unpack input
        SolanaM.require (ix.len >= 9) Err.invalidInstructionData
        LeanSVM.AccountView.requireSigner pAuth
        LeanSVM.AccountView.requireWritable dex
        LeanSVM.AccountView.requireWritable mkt
        LeanSVM.AccountView.requireWritable destTok
        LeanSVM.AccountView.requireWritable vaultPda
        LeanSVM.Verify.checkOwnedMagic dex progId Dex.size MAGIC_DEX PErr.invalidMagic
        LeanSVM.Verify.checkOwnedMagic mkt progId Market.size MAGIC_MARKET PErr.invalidMagic
        let dData := AccountView.dataPtr dex
        let mData := AccountView.dataPtr mkt
        LeanSVM.requireKeyEq (AccountView.keyPtr dex) (Market.ptr_dex mData) PErr.dexMismatch
        SolanaM.require (!(← Core.Kernels.pubkeyIsZero (mData + mAuthOff))) PErr.unauthorized
        LeanSVM.requireKeyEq (AccountView.keyPtr pAuth) (mData + mAuthOff) PErr.unauthorized
        Core.Kernels.checkDexVaultAndMint dData mint vaultPda tokProg
        LeanSVM.requireKeyNe (AccountView.keyPtr destTok) (AccountView.keyPtr vaultPda) PErr.aliasedAccounts
        let amt ← loadU64 ix.ptr 1
        SolanaM.require (amt > 0) PErr.invalidParams
        let avail ← loadU64 mData mCashOff
        SolanaM.require (amt <= avail) PErr.insufficientFunds
        let _ ← LeanSVM.subU64At mData mCashOff amt err1
        let _ ← LeanSVM.subU64At dData dTotOff amt err2
        let _ ← LeanSVM.subU64At dData DexOff.vaultBalance amt err3
        let dec ← loadU8 dData DexOff.decimals
        let bump ← loadU8 dData DexOff.vaultBump
        CPI.tokenTransferCheckedSigned tokProg vaultPda mint destTok vaultPda amt dec
          TAG_DEX_VAULT (AccountView.keyPtr dex) bump) s = .ok () s' ∧
      s'.readU64 (AccountView.dataPtr mkt + mCashOff) = s.readU64 (AccountView.dataPtr mkt + mCashOff) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + dTotOff) = s.readU64 (AccountView.dataPtr dex + dTotOff) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) =
        s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount ∧
      splBalance s' vaultPda = splBalance s vaultPda - amount ∧
      splBalance s' destTok = splBalance s destTok + amount ∧
      MemStackOr s s' (fun x => inSpan (AccountView.dataPtr mkt + mCashOff) 8 x ∨
        inSpan (AccountView.dataPtr dex + dTotOff) 8 x ∨
        inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x ∨
        transferBalanceWrites vaultPda destTok x) ∧
      (s.cpiBaselineMem.isSome = true → s'.cpiBaselineMem = some s'.mem) := by
  have hMsz : MktOff.size.toNat = 464 := rfl
  have hMCashNW : (AccountView.dataPtr mkt + mCashOff).toNat + 8 ≤ 2 ^ 64 := by
    have := h.mktSpan.2
    have := dataPtr_add_toNat (a := mkt) (off := mCashOff) (by omega)
    omega
  let s1 := s.writeU64 (AccountView.dataPtr mkt + mCashOff)
    (s.readU64 (AccountView.dataPtr mkt + mCashOff) - amount)
  have hSubM : LeanSVM.subU64At (AccountView.dataPtr mkt) mCashOff amount err1 s =
      .ok (s.readU64 (AccountView.dataPtr mkt + mCashOff) - amount) s1 :=
    (fwd_subU64AtErr (AccountView.dataPtr mkt) mCashOff amount err1 s h.cashGe hMCashNW).run
  obtain ⟨s', hTail, hM', hD', hV', hSpV, hSpD, hFr, hBs⟩ :=
    core_dex_spl_tail h.spl h.mktSpan (by omega) hmCash hdTot
      (spansDisjoint_symm h.disjDM) h.disjMV h.disjMM h.disjMD h.disjMT
      (memStackOr_writeU64 _ hMCashNW) (CoreCfgEq.refl s).of_writeU64 h.baseOk h.totGe h.vBalGe h.room
  refine ⟨s', ?_, hM'.trans (SvmState.readU64_writeU64_same s (AccountView.dataPtr mkt + mCashOff) _),
    hD', hV', hSpV, hSpD, hFr, hBs⟩
  refine bind_step h.unpack ?_
  dsimp only
  refine bind_step (guard (decide_eq_true h.ixLen))
    (bind_step ((requireSigner_ok_iff ..).mpr ⟨h.authSig, rfl⟩)
    (bind_step ((requireWritable_ok_iff ..).mpr ⟨h.dexWr, rfl⟩)
    (bind_step ((requireWritable_ok_iff ..).mpr ⟨h.mktWr, rfl⟩)
    (bind_step ((requireWritable_ok_iff ..).mpr ⟨h.destWr, rfl⟩)
    (bind_step ((requireWritable_ok_iff ..).mpr ⟨h.vaultWr, rfl⟩)
    (bind_step (core_checkOwnedMagic_ok h.dexOwn h.dexLen h.dexMagic)
    (bind_step (core_checkOwnedMagic_ok h.mktOwn h.mktLen h.mktMagic)
    (bind_step ((requireKeyEq_ok_iff ..).mpr ⟨h.mktDex, rfl⟩)
    (bind_step (core_pubkeyIsZero_false h.authNZ)
    (bind_step (guard rfl)
    (bind_step ((requireKeyEq_ok_iff ..).mpr ⟨h.authEq, rfl⟩)
    (bind_step (core_checkDexVaultAndMint_ok h.tokND h.mintND h.vaultND h.tokId h.dexMint h.dexVault
      (h.spl.mintOwn.trans h.tokId.symm) (h.spl.vaultOwn.trans h.tokId.symm))
    (bind_step ((requireKeyNe_ok_iff ..).mpr ⟨h.destNeVault, rfl⟩)
    (bind_step ((fwd_loadU64 ix.ptr 1 s).run) ?_))))))))))))))
  rw [h.amtLoad]
  exact bind_step (guard (decide_eq_true h.amtPos))
    (bind_step ((fwd_loadU64 (AccountView.dataPtr mkt) mCashOff s).run)
    (bind_step (guard (decide_eq_true (UInt64.le_iff_toNat_le.mpr h.cashGe)))
    (bind_step hSubM hTail)))

/-- Constructive existence and exact payment for compiled `Core.VaultOps.handleWithdrawInsurance`. -/
theorem core_handleWithdrawInsurance_exists {s : SvmState} {input : Ptr}
    {dex mkt insAuth destTok mint vaultPda tokProg : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    {amount : UInt64}
    (h : CorePoolWithdrawHyps s input dex mkt insAuth destTok mint vaultPda tokProg ix progId
      MktOff.insuranceAuth MktOff.insurance DexOff.totalInsurance amount) :
    ∃ s', VaultOps.handleWithdrawInsurance input s = .ok () s' ∧
      s'.readU64 (AccountView.dataPtr mkt + MktOff.insurance) =
        s.readU64 (AccountView.dataPtr mkt + MktOff.insurance) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance) =
        s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) =
        s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount ∧
      splBalance s' vaultPda = splBalance s vaultPda - amount ∧
      splBalance s' destTok = splBalance s destTok + amount ∧
      MemStackOr s s' (fun x => inSpan (AccountView.dataPtr mkt + MktOff.insurance) 8 x ∨
        inSpan (AccountView.dataPtr dex + DexOff.totalInsurance) 8 x ∨
        inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x ∨
        transferBalanceWrites vaultPda destTok x) ∧
      (s.cpiBaselineMem.isSome = true → s'.cpiBaselineMem = some s'.mem) := by
  unfold VaultOps.handleWithdrawInsurance Market.ptr_insuranceAuth Market.get_insurance
    Market.sub_insurance Dex.sub_totalInsurance Dex.sub_vaultBalance Dex.get_decimals Dex.get_vaultBump
  exact core_pool_withdraw_body (by decide) (by decide) h

/-- Constructive existence and exact payment for compiled `Core.VaultOps.handleWithdrawBuffer`. -/
theorem core_handleWithdrawBuffer_exists {s : SvmState} {input : Ptr}
    {dex mkt bufAuth destTok mint vaultPda tokProg : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    {amount : UInt64}
    (h : CorePoolWithdrawHyps s input dex mkt bufAuth destTok mint vaultPda tokProg ix progId
      MktOff.bufferAuth MktOff.buffer DexOff.totalBuffer amount) :
    ∃ s', VaultOps.handleWithdrawBuffer input s = .ok () s' ∧
      s'.readU64 (AccountView.dataPtr mkt + MktOff.buffer) =
        s.readU64 (AccountView.dataPtr mkt + MktOff.buffer) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.totalBuffer) =
        s.readU64 (AccountView.dataPtr dex + DexOff.totalBuffer) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) =
        s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount ∧
      splBalance s' vaultPda = splBalance s vaultPda - amount ∧
      splBalance s' destTok = splBalance s destTok + amount ∧
      MemStackOr s s' (fun x => inSpan (AccountView.dataPtr mkt + MktOff.buffer) 8 x ∨
        inSpan (AccountView.dataPtr dex + DexOff.totalBuffer) 8 x ∨
        inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x ∨
        transferBalanceWrites vaultPda destTok x) ∧
      (s.cpiBaselineMem.isSome = true → s'.cpiBaselineMem = some s'.mem) := by
  unfold VaultOps.handleWithdrawBuffer Market.ptr_bufferAuth Market.get_buffer
    Market.sub_buffer Dex.sub_totalBuffer Dex.sub_vaultBalance Dex.get_decimals Dex.get_vaultBump
  exact core_pool_withdraw_body (by decide) (by decide) h

private theorem route_withdrawInsurance (input : Ptr) :
    TypedChainComposition.route IxOp.withdrawInsurance input = VaultOps.handleWithdrawInsurance input := by
  unfold TypedChainComposition.route
  repeat (rw [ite_eq_right (by decide)])
  simp only [beq_self_eq_true, ↓reduceIte]

private theorem route_withdrawBuffer (input : Ptr) :
    TypedChainComposition.route IxOp.withdrawBuffer input = VaultOps.handleWithdrawBuffer input := by
  unfold TypedChainComposition.route
  repeat (rw [ite_eq_right (by decide)])
  simp only [beq_self_eq_true, ↓reduceIte]

private theorem route_withdrawCollateral (input : Ptr) :
    TypedChainComposition.route IxOp.withdrawCollateral input = VaultOps.handleWithdrawCollateral input := by
  unfold TypedChainComposition.route
  repeat (rw [ite_eq_right (by decide)])
  simp only [beq_self_eq_true, ↓reduceIte]

private theorem ixLen_ge1_of_ge9 {ix : LeanSVM.ByteSlice} (h : ix.len ≥ 9) : 1 ≤ ix.len.toNat := by
  have := UInt64.le_iff_toNat_le.mp h
  have : (9 : UInt64).toNat = 9 := rfl
  omega

/-- Compiled `Core.dispatch` existence & exact payment for Op 9 (`WithdrawInsurance`). -/
theorem core_dispatch_withdrawInsurance {s : SvmState} {input : Ptr}
    {n : UInt64} {acc0 dex mkt insAuth destTok mint vaultPda tokProg : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr} {amount : UInt64}
    (hParseIx : Input.parseIxOnly input s = .ok (n, acc0, ix, progId) s)
    (hOp : s.readU8 ix.ptr = IxOp.withdrawInsurance)
    (h : CorePoolWithdrawHyps s input dex mkt insAuth destTok mint vaultPda tokProg ix progId
      MktOff.insuranceAuth MktOff.insurance DexOff.totalInsurance amount) :
    ∃ s', Core.dispatch input s = .ok () s' ∧
      s'.readU64 (AccountView.dataPtr mkt + MktOff.insurance) =
        s.readU64 (AccountView.dataPtr mkt + MktOff.insurance) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance) =
        s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) =
        s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount ∧
      splBalance s' vaultPda = splBalance s vaultPda - amount ∧
      splBalance s' destTok = splBalance s destTok + amount ∧
      MemStackOr s s' (fun x => inSpan (AccountView.dataPtr mkt + MktOff.insurance) 8 x ∨
        inSpan (AccountView.dataPtr dex + DexOff.totalInsurance) 8 x ∨
        inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x ∨
        transferBalanceWrites vaultPda destTok x) ∧
      (s.cpiBaselineMem.isSome = true → s'.cpiBaselineMem = some s'.mem) := by
  rw [TypedChainComposition.dispatch_eq_route hParseIx (ixLen_ge1_of_ge9 h.ixLen), hOp, route_withdrawInsurance]
  exact core_handleWithdrawInsurance_exists h

/-- Compiled `Core.dispatch` existence & exact payment for Op 25 (`WithdrawBuffer`). -/
theorem core_dispatch_withdrawBuffer {s : SvmState} {input : Ptr}
    {n : UInt64} {acc0 dex mkt bufAuth destTok mint vaultPda tokProg : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr} {amount : UInt64}
    (hParseIx : Input.parseIxOnly input s = .ok (n, acc0, ix, progId) s)
    (hOp : s.readU8 ix.ptr = IxOp.withdrawBuffer)
    (h : CorePoolWithdrawHyps s input dex mkt bufAuth destTok mint vaultPda tokProg ix progId
      MktOff.bufferAuth MktOff.buffer DexOff.totalBuffer amount) :
    ∃ s', Core.dispatch input s = .ok () s' ∧
      s'.readU64 (AccountView.dataPtr mkt + MktOff.buffer) =
        s.readU64 (AccountView.dataPtr mkt + MktOff.buffer) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.totalBuffer) =
        s.readU64 (AccountView.dataPtr dex + DexOff.totalBuffer) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) =
        s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount ∧
      splBalance s' vaultPda = splBalance s vaultPda - amount ∧
      splBalance s' destTok = splBalance s destTok + amount ∧
      MemStackOr s s' (fun x => inSpan (AccountView.dataPtr mkt + MktOff.buffer) 8 x ∨
        inSpan (AccountView.dataPtr dex + DexOff.totalBuffer) 8 x ∨
        inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x ∨
        transferBalanceWrites vaultPda destTok x) ∧
      (s.cpiBaselineMem.isSome = true → s'.cpiBaselineMem = some s'.mem) := by
  rw [TypedChainComposition.dispatch_eq_route hParseIx (ixLen_ge1_of_ge9 h.ixLen), hOp, route_withdrawBuffer]
  exact core_handleWithdrawBuffer_exists h

/-! ### Section 3: Compiled Core `handleWithdrawCollateral` & `Core.dispatch` -/

private theorem core_getClockSlot_ok (s : SvmState) (hSpLo : 48 ≤ s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hAlign : s.stackSp.toNat % 8 = 0) :
    ∃ s', Core.Kernels.getClockSlot s = .ok s.slot s' ∧ s'.stackSp = s.stackSp - 40 ∧
      CoreCfgEq s s' ∧ s'.slot = s.slot ∧ MemStackOr s s' (fun _ => False) := by
  obtain ⟨r, t, clock, rfl, sp⟩ := fwd_getClockSlot s ⟨by omega, hSpHi⟩ hAlign
  have hLim : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have iff (e : UInt64) :=
    getClockSlotWithErr_ok_iff e s.slot s t (by omega) (Nat.lt_of_le_of_lt hSpHi hLim) hAlign
  have same := (iff Err.unsupportedSysvar).mp clock.run
  have hCore : Core.Kernels.getClockSlot s = .ok s.slot t := by
    simpa only [Core.Kernels.getClockSlot, getClockSlotWithErr, getClock, loadU64, u64_add_0] using
      (iff Err.invalidAccountData).mpr same
  refine ⟨t, hCore, sp, ⟨same.2 ▸ rfl, same.2 ▸ rfl, same.2 ▸ rfl, same.2 ▸ rfl, same.2 ▸ rfl,
    same.2 ▸ rfl, same.2 ▸ rfl⟩, same.2 ▸ rfl, fun x hx => ?_⟩
  exact clock.mem x (by simp [stackOrRegion, (not_or.mp hx).1])

private theorem core_freshCtx_ok (s : SvmState) (progId trailStart trailCnt : UInt64)
    (hSpLo : 40 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    ∃ t,
      (do
        let freshCtx ← stackAlloc Core.Kernels.FreshCtx.size
        Core.Kernels.FreshCtx.set_progId freshCtx progId
        Core.Kernels.FreshCtx.set_mktArr freshCtx 0
        Core.Kernels.FreshCtx.set_nArr freshCtx 0
        Core.Kernels.FreshCtx.set_trailStart freshCtx (if trailCnt > 0 then trailStart else 0)
        Core.Kernels.FreshCtx.set_trailCnt freshCtx trailCnt
        pure freshCtx) s = .ok (s.stackSp - 40) t ∧
      t.stackSp = s.stackSp - 40 ∧ CoreCfgEq s t ∧ t.slot = s.slot ∧ MemStackOr s t (fun _ => False) ∧
      t.readU64 (t.stackSp + 0) = progId ∧ t.readU64 (t.stackSp + 8) = 0 ∧
      t.readU64 (t.stackSp + 16) = 0 ∧
      t.readU64 (t.stackSp + 24) = (if trailCnt > 0 then trailStart else 0) ∧
      t.readU64 (t.stackSp + 32) = trailCnt := by
  have hLim : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  let p := s.stackSp - 40
  have hpNat : p.toNat = s.stackSp.toNat - 40 := u64_sub_toNat_noWrap (by uomega)
  let tc := if trailCnt > 0 then trailStart else 0
  let s1 := { s with stackSp := p }.writeU64 (p + 0) progId
  let s2 := s1.writeU64 (p + 8) 0
  let s3 := s2.writeU64 (p + 16) 0
  let s4 := s3.writeU64 (p + 24) tc
  let s5 := s4.writeU64 (p + 32) trailCnt
  have hWr : ∀ (st : SvmState) (off v : UInt64), off.toNat + 8 ≤ 40 →
      MemStackOr st (st.writeU64 (p + off) v) (fun _ => False) := fun st off v ho x hx => by
    have hOff : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by uomega)
    exact mem_writeU64_outside_span _ (p + off) x v (by uomega) fun hs => by
      unfold inSpan at hs
      have hxLo := (not_or.mp hx).1
      uomega
  have h0 : MemStackOr s { s with stackSp := p } (fun _ => False) := fun _ _ => rfl
  have hFr : MemStackOr s s5 (fun _ => False) :=
    ((((h0.trans_same (hWr _ 0 progId (by decide))).trans_same (hWr s1 8 0 (by decide))).trans_same
      (hWr s2 16 0 (by decide))).trans_same (hWr s3 24 tc (by decide))).trans_same
      (hWr s4 32 trailCnt (by decide))
  have rdOth : ∀ (st : SvmState) (k j v : UInt64), k.toNat + 8 ≤ 40 → j.toNat + 8 ≤ 40 →
      (k.toNat + 8 ≤ j.toNat ∨ j.toNat + 8 ≤ k.toNat) →
      (st.writeU64 (p + k) v).readU64 (p + j) = st.readU64 (p + j) := fun st k j v hk hj hdj => by
    have e1 := u64_add_toNat_noWrap (a := p) (b := k) (by uomega)
    have e2 := u64_add_toNat_noWrap (a := p) (b := j) (by uomega)
    exact readU64_writeU64_disjoint_span _ _ _ _ (by uomega) (by uomega) (by
      unfold spansDisjoint
      uomega)
  have hRun : (do
        let freshCtx ← stackAlloc Core.Kernels.FreshCtx.size
        Core.Kernels.FreshCtx.set_progId freshCtx progId
        Core.Kernels.FreshCtx.set_mktArr freshCtx 0
        Core.Kernels.FreshCtx.set_nArr freshCtx 0
        Core.Kernels.FreshCtx.set_trailStart freshCtx tc
        Core.Kernels.FreshCtx.set_trailCnt freshCtx trailCnt
        pure freshCtx) s = .ok p s5 := by
    unfold Core.Kernels.FreshCtx.set_progId Core.Kernels.FreshCtx.set_mktArr
      Core.Kernels.FreshCtx.set_nArr Core.Kernels.FreshCtx.set_trailStart
      Core.Kernels.FreshCtx.set_trailCnt
    exact bind_step ((stackAlloc_ok_iff ..).mpr ⟨rfl, rfl⟩)
      (bind_step ((storeU64_ok_iff p 0 progId () _ _).mpr rfl)
      (bind_step ((storeU64_ok_iff p 8 0 () _ _).mpr rfl)
      (bind_step ((storeU64_ok_iff p 16 0 () _ _).mpr rfl)
      (bind_step ((storeU64_ok_iff p 24 tc () _ _).mpr rfl)
      (bind_step ((storeU64_ok_iff p 32 trailCnt () _ _).mpr rfl) rfl)))))
  refine ⟨s5, hRun, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, hFr,
    ?_, ?_, ?_, ?_, SvmState.readU64_writeU64_same _ _ _⟩
  all_goals
    change s5.readU64 (p + _) = _
    simp (disch := decide) only [s5, s4, s3, s2, s1, rdOth, SvmState.readU64_writeU64_same]
    try rfl

/-- Every all-flat portfolio passes `Core.Kernels.checkAllLegsFreshLoop` without altering state. -/
theorem flatFreshLoop_ok {p ctx slot : UInt64} {t : SvmState}
    (_hpw : p.toNat + 976 ≤ 2 ^ 64)
    (flat : ∀ j : UInt64, j.toNat < 8 → t.mem (Core.Kernels.legPtrAt p j + LegOff.active) = 0 ∨
      t.mem (Core.Kernels.legPtrAt p j + LegOff.side) = SIDE_FLAT) :
    ∀ (k : Nat) (idx : UInt64), idx.toNat + k = 8 →
      Core.Kernels.checkAllLegsFreshLoop p ctx slot idx true t = .ok () t := by
  intro k
  induction k with
  | zero =>
    intro idx hk
    rw [Core.Kernels.checkAllLegsFreshLoop,
      dite_eq_left (c := idx ≥ MAX_LEGS) (UInt64.le_iff_toNat_le.mpr (Nat.le_of_eq hk.symm))]
    rfl
  | succ k ih =>
    intro idx hk
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hMax : MAX_LEGS.toNat = 8 := rfl
    have step : (idx + 1).toNat = idx.toNat + 1 :=
      u64_add_toNat_noWrap (Nat.lt_of_lt_of_le (by omega) (by decide : 9 < 2 ^ 64))
    have next := ih (idx + 1) (by omega)
    rw [Core.Kernels.checkAllLegsFreshLoop, dite_eq_right (c := idx ≥ MAX_LEGS) fun h =>
      absurd (UInt64.le_iff_toNat_le.mp h) (Nat.not_le.mpr (by omega))]
    refine bind_step ((loadU8_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
    dsimp only [SvmState.readU8]
    rcases flat idx (by omega) with hAct | hSide
    · have hFalse : (t.mem (Core.Kernels.legPtrAt p idx + Leg.activeOff) != 0) = false := by
        change (t.mem (Core.Kernels.legPtrAt p idx + LegOff.active) != 0) = false
        rw [hAct]
        decide
      rw [hFalse]
      exact next
    · by_cases hAct : (t.mem (Core.Kernels.legPtrAt p idx + Leg.activeOff) != 0) = true
      · rw [hAct]
        refine bind_step ((loadU8_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
        dsimp only [SvmState.readU8]
        have hFalse : (t.mem (Core.Kernels.legPtrAt p idx + Leg.sideOff) != SIDE_FLAT) = false := by
          change (t.mem (Core.Kernels.legPtrAt p idx + LegOff.side) != SIDE_FLAT) = false
          simp [hSide]
        rw [hFalse]
        exact next
      · rw [Bool.eq_false_iff.mpr hAct]
        exact next

/-- Core-side premises for `VaultOps.handleWithdrawCollateral` (general solvent or flat portfolio). -/
structure CoreCollateralHyps (s : SvmState) (input : Ptr)
    (dex pfl owner destTok mint vaultPda tokProg : AccountView)
    (trailStart trailCnt : UInt64) (ix : LeanSVM.ByteSlice) (progId : Ptr) (amount : UInt64) : Prop where
  spl : CoreSplFacts s dex tokProg vaultPda mint destTok amount
  parse : parseStrict7Trail input PErr.aliasedAccounts s =
    .ok (dex, pfl, owner, destTok, mint, vaultPda, tokProg, trailStart, trailCnt, ix, progId) s
  pflSpan : inAccMem pfl (88 + PflOff.size.toNat)
  disjDP : spansDisjoint dex 224 pfl (88 + PflOff.size)
  disjPV : spansDisjoint pfl (88 + PflOff.size) vaultPda 253
  disjPM : spansDisjoint pfl (88 + PflOff.size) mint 170
  disjPD : spansDisjoint pfl (88 + PflOff.size) destTok 253
  disjPT : spansDisjoint pfl (88 + PflOff.size) tokProg 88
  ixLen : ix.len ≥ 9
  amtLoad : s.readU64 (ix.ptr + 1) = amount
  amtPos : amount > 0
  ownerSig : s.mem (owner + ABI.accIsSignerOffset) ≠ 0
  dexWr : s.mem (dex + ABI.accIsWritableOffset) ≠ 0
  pflWr : s.mem (pfl + ABI.accIsWritableOffset) ≠ 0
  dexOwn : accOwner s dex = readPubkey s progId
  dexLen : s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size
  dexMagic : s.readU32 (AccountView.dataPtr dex + DexOff.magic) = MAGIC_DEX
  pflOwn : accOwner s pfl = readPubkey s progId
  pflLen : s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size
  pflMagic : s.readU32 (AccountView.dataPtr pfl + PflOff.magic) = MAGIC_PORTFOLIO
  pflDex : accKey s dex = readPubkey s (AccountView.dataPtr pfl + PflOff.dex)
  pflOwner : accKey s owner = readPubkey s (AccountView.dataPtr pfl + PflOff.owner)
  tokND : s.mem tokProg = ABI.nonDupMarker
  mintND : s.mem mint = ABI.nonDupMarker
  vaultND : s.mem vaultPda = ABI.nonDupMarker
  tokId : accKey s tokProg = splTokenProgId
  dexMint : accKey s mint = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint)
  dexVault : accKey s vaultPda = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda)
  destNeVault : accKey s destTok ≠ accKey s vaultPda
  capGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat
  noOvTot : ((s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat - amount.toNat) +
    (s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat < 2 ^ 64
  imOk : (s.readU64 (AccountView.dataPtr pfl + PflOff.totalIm)).toNat ≤
    ((s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat - amount.toNat) +
    (s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat
  totCapGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat
  vBalGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat
  room : StackRoom s 529
  align : s.stackSp.toNat % 8 = 0
  baseOk : CoreBaselineOk s dex pfl PflOff.size

/-- General solvent-portfolio existence & exact payment for compiled `Core.VaultOps.handleWithdrawCollateral`. -/
theorem core_handleWithdrawCollateral_exists {s : SvmState} {input : Ptr}
    {dex pfl owner destTok mint vaultPda tokProg : AccountView}
    {trailStart trailCnt : UInt64} {ix : LeanSVM.ByteSlice} {progId : Ptr} {amount : UInt64}
    (h : CoreCollateralHyps s input dex pfl owner destTok mint vaultPda tokProg trailStart trailCnt ix progId amount)
    (hLoop : ∀ (t : SvmState), MemStackOr s t (fun _ => False) → t.slot = s.slot →
      t.stackSp = s.stackSp - 80 →
      t.readU64 (t.stackSp + 0) = progId →
      t.readU64 (t.stackSp + 8) = 0 → t.readU64 (t.stackSp + 16) = 0 →
      t.readU64 (t.stackSp + 24) = (if trailCnt > 0 then trailStart else 0) →
      t.readU64 (t.stackSp + 32) = trailCnt →
      ∃ t', Core.Kernels.checkAllLegsFreshLoop (AccountView.dataPtr pfl) t.stackSp s.slot 0 true t = .ok () t' ∧
        MemStackOr t t' (fun _ => False) ∧ t'.cpiHandler = t.cpiHandler ∧
        t'.txDataAllocated = t.txDataAllocated ∧ t'.callerProgramId = t.callerProgramId ∧
        t'.callerSlotPrivileges = t.callerSlotPrivileges ∧ t'.cpiBaselineMem = t.cpiBaselineMem ∧
        t'.cpiBaselineSlots = t.cpiBaselineSlots ∧ t'.linkedCalleeProgs = t.linkedCalleeProgs ∧
        StackRoom t' 449) :
    ∃ s', VaultOps.handleWithdrawCollateral input s = .ok () s' ∧
      s'.readU64 (AccountView.dataPtr pfl + PflOff.capital) =
        s.readU64 (AccountView.dataPtr pfl + PflOff.capital) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) =
        s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) =
        s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount ∧
      splBalance s' vaultPda = splBalance s vaultPda - amount ∧
      splBalance s' destTok = splBalance s destTok + amount ∧
      MemStackOr s s' (fun x => inSpan (AccountView.dataPtr pfl + PflOff.capital) 8 x ∨
        inSpan (AccountView.dataPtr dex + DexOff.totalCapital) 8 x ∨
        inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x ∨
        transferBalanceWrites vaultPda destTok x) ∧
      (s.cpiBaselineMem.isSome = true → s'.cpiBaselineMem = some s'.mem) := by
  have hS1 := h.room.1
  have hS2 := h.room.2
  obtain ⟨sClk, hClkOk, hClkSp, hClkCfg, hClkSlot, hClkFr⟩ := core_getClockSlot_ok s (by uomega) hS2 h.align
  have hClkN : sClk.stackSp.toNat = s.stackSp.toNat - 40 := by
    rw [hClkSp, u64_sub_toNat_noWrap (by uomega)]
    rfl
  obtain ⟨sF, hFRun, hFSp, hFCfg, hFSlot, hFFr, hF0, hF8, hF16, hF24, hF32⟩ :=
    core_freshCtx_ok sClk progId trailStart trailCnt (by uomega) (by uomega)
  have hFrF : MemStackOr s sF (fun _ => False) :=
    (hClkFr.trans hFFr).weaken fun _ h => h.elim id id
  have hSp80 : sF.stackSp = s.stackSp - 80 := by
    rw [hFSp, hClkSp]
    exact UInt64.toNat_inj.mp (by
      have hSub40 : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := u64_sub_toNat_noWrap (by uomega)
      rw [u64_sub_toNat_noWrap (by uomega), hSub40, u64_sub_toNat_noWrap (by uomega)]
      uomega)
  obtain ⟨sL, hLRun, hLFr, hLCpi, hLAl, hLCid, hLPriv, hLBase, hLSlots, hLLinked, hLRoom⟩ :=
    hLoop sF hFrF (hFSlot.trans hClkSlot) hSp80 hF0 hF8 hF16 hF24 hF32
  have hFrL : MemStackOr s sL (fun _ => False) := (hFrF.trans hLFr).weaken fun _ h => h.elim id id
  have hPS1 := h.pflSpan.1
  have hPS2 := h.pflSpan.2
  have hPD := dataPtr_toNat_of_lt (a := pfl) (by uomega)
  have hPDataMem : inAccMem (AccountView.dataPtr pfl) 976 := ⟨by uomega, by uomega⟩
  have hCapM : inAccMem (AccountView.dataPtr pfl + PflOff.capital) 8 := inAccMem_sub hPDataMem (by decide)
  have hCapEq : sL.readU64 (AccountView.dataPtr pfl + PflOff.capital) =
      s.readU64 (AccountView.dataPtr pfl + PflOff.capital) :=
    readU64_outside_writes hFrL hCapM fun _ _ h => h
  have hLmmEq : sL.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm) =
      s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm) :=
    readU64_outside_writes hFrL (inAccMem_sub hPDataMem (by decide)) fun _ _ h => h
  have hImEq : sL.readU64 (AccountView.dataPtr pfl + PflOff.totalIm) =
      s.readU64 (AccountView.dataPtr pfl + PflOff.totalIm) :=
    readU64_outside_writes hFrL (inAccMem_sub hPDataMem (by decide)) fun _ _ h => h
  let remFree := s.readU64 (AccountView.dataPtr pfl + PflOff.capital) - amount
  have hRemNat : remFree.toNat = (s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat - amount.toNat :=
    u64_sub_toNat_noWrap h.capGe
  let s1 := sL.writeU64 (AccountView.dataPtr pfl + PflOff.capital) remFree
  have hFrS1 : MemStackOr s s1 (inSpan (AccountView.dataPtr pfl + PflOff.capital) 8) :=
    (hFrL.trans (memStackOr_writeU64 _ (Nat.le_of_lt hCapM.2))).weaken fun _ hx => hx.elim False.elim id
  have hLCfg : CoreCfgEq s s1 :=
    (hClkCfg.trans hFCfg).trans ⟨hLCpi, hLAl, hLCid, hLPriv, hLBase, hLSlots, hLLinked⟩
  obtain ⟨s', hTail, hCap', hTot', hVBal', hSpV, hSpD, hFr, hBs⟩ :=
    core_dex_spl_tail h.spl h.pflSpan (by uomega) (by decide) (by decide)
      (spansDisjoint_symm h.disjDP) h.disjPV h.disjPM h.disjPD h.disjPT hFrS1
      hLCfg h.baseOk h.totCapGe h.vBalGe hLRoom
  refine ⟨s', ?_, hCap'.trans (SvmState.readU64_writeU64_same sL (AccountView.dataPtr pfl + PflOff.capital) remFree),
    hTot', hVBal', hSpV, hSpD, hFr, hBs⟩
  unfold VaultOps.handleWithdrawCollateral
  refine bind_step h.parse ?_
  dsimp only
  refine bind_step (guard (decide_eq_true h.ixLen))
    (bind_step ((requireSigner_ok_iff ..).mpr ⟨h.ownerSig, rfl⟩)
    (bind_step ((requireWritable_ok_iff ..).mpr ⟨h.dexWr, rfl⟩)
    (bind_step ((requireWritable_ok_iff ..).mpr ⟨h.pflWr, rfl⟩)
    (bind_step (core_checkOwnedMagic_ok h.dexOwn h.dexLen h.dexMagic)
    (bind_step (core_checkOwnedMagic_ok h.pflOwn h.pflLen h.pflMagic)
    (bind_step ((requireKeyEq_ok_iff ..).mpr ⟨h.pflDex, rfl⟩)
    (bind_step ((requireKeyEq_ok_iff ..).mpr ⟨h.pflOwner, rfl⟩)
    (bind_step (core_checkDexVaultAndMint_ok h.tokND h.mintND h.vaultND h.tokId h.dexMint h.dexVault
      (h.spl.mintOwn.trans h.tokId.symm) (h.spl.vaultOwn.trans h.tokId.symm))
    (bind_step ((requireKeyNe_ok_iff ..).mpr ⟨h.destNeVault, rfl⟩)
    (bind_step ((fwd_loadU64 ix.ptr 1 s).run) ?_))))))))))
  rw [h.amtLoad]
  refine bind_step (guard (decide_eq_true h.amtPos)) (bind_step hClkOk ?_)
  have hSetCtx : (do
        let freshCtx ← stackAlloc Core.Kernels.FreshCtx.size
        Core.Kernels.FreshCtx.set_progId freshCtx progId
        Core.Kernels.FreshCtx.set_mktArr freshCtx 0
        Core.Kernels.FreshCtx.set_nArr freshCtx 0
        Core.Kernels.FreshCtx.set_trailStart freshCtx (if trailCnt > 0 then trailStart else 0)
        Core.Kernels.FreshCtx.set_trailCnt freshCtx trailCnt
        Core.Kernels.checkAllLegsFreshLoop (AccountView.dataPtr pfl) freshCtx s.slot 0 true) sClk =
      .ok () sL := by
    simpa only [bind_assoc, pure_bind] using bind_step hFRun (hFSp ▸ hLRun)
  have hNoOv : remFree.toNat + (s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat < 2 ^ 64 := by
    have := h.noOvTot
    omega
  have hImB : remFree + s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm) ≥
      s.readU64 (AccountView.dataPtr pfl + PflOff.totalIm) := by
    refine UInt64.le_iff_toNat_le.mpr ?_
    rw [u64_add_toNat_noWrap hNoOv, hRemNat]
    exact h.imOk
  have hTailAll : (do
      let freeCap ← PortfolioHeader.get_capital (AccountView.dataPtr pfl)
      let remFree ← checkedSub64 freeCap amount PErr.insufficientFunds
      let totCap ← checkedAdd64 remFree (← PortfolioHeader.get_totalLockedMm (AccountView.dataPtr pfl))
      SolanaM.require (totCap >= (← PortfolioHeader.get_totalIm (AccountView.dataPtr pfl))) PErr.insufficientMargin
      PortfolioHeader.set_capital (AccountView.dataPtr pfl) remFree
      let _ ← Dex.sub_totalCapital (AccountView.dataPtr dex) amount
      let _ ← Dex.sub_vaultBalance (AccountView.dataPtr dex) amount
      let dec ← Dex.get_decimals (AccountView.dataPtr dex)
      let bump ← Dex.get_vaultBump (AccountView.dataPtr dex)
      CPI.tokenTransferCheckedSigned tokProg vaultPda mint destTok vaultPda amount dec
        TAG_DEX_VAULT (AccountView.keyPtr dex) bump) sL = .ok () s' := by
    unfold PortfolioHeader.get_capital PortfolioHeader.get_totalLockedMm PortfolioHeader.get_totalIm
      PortfolioHeader.set_capital Dex.sub_totalCapital Dex.sub_vaultBalance Dex.get_decimals Dex.get_vaultBump
    refine bind_step ((loadU64_ok_iff ..).mpr ⟨hCapEq.symm, rfl⟩)
      (bind_step (fwd_checkedSub64 _ amount PErr.insufficientFunds sL h.capGe).run
      (bind_step ((loadU64_ok_iff ..).mpr ⟨hLmmEq.symm, rfl⟩)
      (bind_step (fwd_checkedAdd64 remFree _ sL hNoOv).run
      (bind_step ((loadU64_ok_iff ..).mpr ⟨hImEq.symm, rfl⟩)
      (bind_step (guard (decide_eq_true hImB))
      (bind_step ((storeU64_ok_iff _ _ _ () _ _).mpr rfl) hTail))))))
  simpa only [bind_assoc, pure_bind] using bind_step hSetCtx hTailAll

/-- Flat-portfolio specialization of `core_handleWithdrawCollateral_exists` (no `hLoop` assumption). -/
theorem core_handleWithdrawCollateral_flat_exists {s : SvmState} {input : Ptr}
    {dex pfl owner destTok mint vaultPda tokProg : AccountView}
    {trailStart trailCnt : UInt64} {ix : LeanSVM.ByteSlice} {progId : Ptr} {amount : UInt64}
    (h : CoreCollateralHyps s input dex pfl owner destTok mint vaultPda tokProg trailStart trailCnt ix progId amount)
    (hFlat : ∀ j : UInt64, j.toNat < 8 →
      s.mem (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) j + LegOff.active) = 0 ∨
      s.mem (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) j + LegOff.side) = SIDE_FLAT) :
    ∃ s', VaultOps.handleWithdrawCollateral input s = .ok () s' ∧
      s'.readU64 (AccountView.dataPtr pfl + PflOff.capital) =
        s.readU64 (AccountView.dataPtr pfl + PflOff.capital) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) =
        s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) =
        s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount ∧
      splBalance s' vaultPda = splBalance s vaultPda - amount ∧
      splBalance s' destTok = splBalance s destTok + amount ∧
      MemStackOr s s' (fun x => inSpan (AccountView.dataPtr pfl + PflOff.capital) 8 x ∨
        inSpan (AccountView.dataPtr dex + DexOff.totalCapital) 8 x ∨
        inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x ∨
        transferBalanceWrites vaultPda destTok x) ∧
      (s.cpiBaselineMem.isSome = true → s'.cpiBaselineMem = some s'.mem) := by
  refine core_handleWithdrawCollateral_exists h fun t hFr _ hSp _ _ _ _ _ => ?_
  have h80 : (80 : UInt64).toNat = 80 := rfl
  have hPsz : PflOff.size.toNat = 976 := rfl
  have hP1 := h.pflSpan.1
  have hP2 := h.pflSpan.2
  have hPD := dataPtr_toNat_of_lt (a := pfl) (by omega)
  have hS1 := h.room.1
  have hS2 := h.room.2
  have hSpNat : t.stackSp.toNat = s.stackSp.toNat - 80 := by
    rw [hSp, u64_sub_toNat_noWrap (by omega), h80]
  have hFlatT : ∀ j : UInt64, j.toNat < 8 →
      t.mem (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) j + LegOff.active) = 0 ∨
      t.mem (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) j + LegOff.side) = SIDE_FLAT := fun j hj => by
    have hLeg : (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) j).toNat =
        (AccountView.dataPtr pfl).toNat + 144 + j.toNat * 104 := by
      change (AccountView.dataPtr pfl + 144 + j * 104).toNat = _
      simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat]
      omega
    have hUn : ∀ (off : UInt64), off.toNat ≤ 1 →
        t.mem (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) j + off) =
          s.mem (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) j + off) := fun off ho =>
      hFr _ (by
        have := u64_add_toNat_noWrap (a := Core.Kernels.legPtrAt (AccountView.dataPtr pfl) j) (b := off) (by omega)
        unfold stackOrRegion
        exact not_or.mpr ⟨by omega, False.elim⟩)
    rcases hFlat j hj with h0 | h1
    · exact Or.inl ((hUn LegOff.active (by decide)).trans h0)
    · exact Or.inr ((hUn LegOff.side (by decide)).trans h1)
  exact ⟨t, flatFreshLoop_ok (by omega) hFlatT 8 0 rfl, MemStackOr.refl t _,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨by omega, by omega⟩⟩

/-- Compiled `Core.dispatch` existence & exact payment for Op 7 (`WithdrawCollateral`, flat portfolio). -/
theorem core_dispatch_withdrawCollateral_flat {s : SvmState} {input : Ptr}
    {n : UInt64} {acc0 dex pfl owner destTok mint vaultPda tokProg : AccountView}
    {trailStart trailCnt : UInt64} {ix : LeanSVM.ByteSlice} {progId : Ptr} {amount : UInt64}
    (hParseIx : Input.parseIxOnly input s = .ok (n, acc0, ix, progId) s)
    (hOp : s.readU8 ix.ptr = IxOp.withdrawCollateral)
    (h : CoreCollateralHyps s input dex pfl owner destTok mint vaultPda tokProg trailStart trailCnt ix progId amount)
    (hFlat : ∀ j : UInt64, j.toNat < 8 →
      s.mem (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) j + LegOff.active) = 0 ∨
      s.mem (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) j + LegOff.side) = SIDE_FLAT) :
    ∃ s', Core.dispatch input s = .ok () s' ∧
      s'.readU64 (AccountView.dataPtr pfl + PflOff.capital) =
        s.readU64 (AccountView.dataPtr pfl + PflOff.capital) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) =
        s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) =
        s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount ∧
      splBalance s' vaultPda = splBalance s vaultPda - amount ∧
      splBalance s' destTok = splBalance s destTok + amount ∧
      MemStackOr s s' (fun x => inSpan (AccountView.dataPtr pfl + PflOff.capital) 8 x ∨
        inSpan (AccountView.dataPtr dex + DexOff.totalCapital) 8 x ∨
        inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x ∨
        transferBalanceWrites vaultPda destTok x) ∧
      (s.cpiBaselineMem.isSome = true → s'.cpiBaselineMem = some s'.mem) := by
  rw [TypedChainComposition.dispatch_eq_route hParseIx (ixLen_ge1_of_ge9 h.ixLen), hOp, route_withdrawCollateral]
  exact core_handleWithdrawCollateral_flat_exists h hFlat

/-- Compiled `Core.dispatch` existence & exact payment for Op 7 (`WithdrawCollateral`, general solvent portfolio). -/
theorem core_dispatch_withdrawCollateral {s : SvmState} {input : Ptr}
    {n : UInt64} {acc0 dex pfl owner destTok mint vaultPda tokProg : AccountView}
    {trailStart trailCnt : UInt64} {ix : LeanSVM.ByteSlice} {progId : Ptr} {amount : UInt64}
    (hParseIx : Input.parseIxOnly input s = .ok (n, acc0, ix, progId) s)
    (hOp : s.readU8 ix.ptr = IxOp.withdrawCollateral)
    (h : CoreCollateralHyps s input dex pfl owner destTok mint vaultPda tokProg trailStart trailCnt ix progId amount)
    (hLoop : ∀ (t : SvmState), MemStackOr s t (fun _ => False) → t.slot = s.slot →
      t.stackSp = s.stackSp - 80 →
      t.readU64 (t.stackSp + 0) = progId →
      t.readU64 (t.stackSp + 8) = 0 → t.readU64 (t.stackSp + 16) = 0 →
      t.readU64 (t.stackSp + 24) = (if trailCnt > 0 then trailStart else 0) →
      t.readU64 (t.stackSp + 32) = trailCnt →
      ∃ t', Core.Kernels.checkAllLegsFreshLoop (AccountView.dataPtr pfl) t.stackSp s.slot 0 true t = .ok () t' ∧
        MemStackOr t t' (fun _ => False) ∧ t'.cpiHandler = t.cpiHandler ∧
        t'.txDataAllocated = t.txDataAllocated ∧ t'.callerProgramId = t.callerProgramId ∧
        t'.callerSlotPrivileges = t.callerSlotPrivileges ∧ t'.cpiBaselineMem = t.cpiBaselineMem ∧
        t'.cpiBaselineSlots = t.cpiBaselineSlots ∧ t'.linkedCalleeProgs = t.linkedCalleeProgs ∧
        StackRoom t' 449) :
    ∃ s', Core.dispatch input s = .ok () s' ∧
      s'.readU64 (AccountView.dataPtr pfl + PflOff.capital) =
        s.readU64 (AccountView.dataPtr pfl + PflOff.capital) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) =
        s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) =
        s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount ∧
      splBalance s' vaultPda = splBalance s vaultPda - amount ∧
      splBalance s' destTok = splBalance s destTok + amount ∧
      MemStackOr s s' (fun x => inSpan (AccountView.dataPtr pfl + PflOff.capital) 8 x ∨
        inSpan (AccountView.dataPtr dex + DexOff.totalCapital) 8 x ∨
        inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x ∨
        transferBalanceWrites vaultPda destTok x) ∧
      (s.cpiBaselineMem.isSome = true → s'.cpiBaselineMem = some s'.mem) := by
  rw [TypedChainComposition.dispatch_eq_route hParseIx (ixLen_ge1_of_ge9 h.ixLen), hOp, route_withdrawCollateral]
  exact core_handleWithdrawCollateral_exists h hLoop

/-! ### Section 4: Part 1 #82-A Insurance/Buffer CPI Discharge (Ref #101): `CalleeOk` and `PayContract`

Part 2 (`TypedVaultCpiDischarge`) discharges #82-B (`CoreVaultWithdrawPaymentContract`)
and adds concrete positive-payout insurance, buffer, and vault regression witnesses. -/

private theorem expectedCpiInfosList_getElem_dataLen (s : SvmState) (p : Ptr) (views : List AccountView)
    (k : Nat) (hk : k < (expectedCpiInfosList s p views).length) :
    ((expectedCpiInfosList s p views)[k]'hk).dataLen =
      s.readU64 ((views[k]'(by
        rw [← CpiCommitAuto.expectedCpiInfosList_length s p views]
        exact hk)) + ABI.accDataLenOffset) := by
  induction views generalizing p k with
  | nil => simp [expectedCpiInfosList] at hk
  | cons a rest ih =>
    cases k with
    | zero => rfl
    | succ k' => exact ih (p + 56) k' (by simpa [expectedCpiInfosList] using hk)

private theorem expectedCpiInfosList_mem_dataLen {s : SvmState} {p : Ptr} {views : List AccountView}
    {info : CpiAccountInfo} (h : info ∈ expectedCpiInfosList s p views) :
    ∃ a ∈ views, info.dataLen = s.readU64 (a + ABI.accDataLenOffset) := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp h
  have hkV : k < views.length := by
    rw [← CpiCommitAuto.expectedCpiInfosList_length s p views]
    exact hk
  exact ⟨views[k]'hkV, List.getElem_mem hkV, expectedCpiInfosList_getElem_dataLen s p views k hk⟩

private theorem cpi7_above_pubkey {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) {p : Ptr}
    (hp : STACK_MEM_HI.toNat ≤ p.toNat) (hnw : p.toNat + 32 ≤ 2 ^ 64) :
    readPubkey u p = readPubkey s p :=
  readPubkey_eq_of_memEqRange hnw fun x hx => by
    unfold inSpan at hx
    exact wire.above x (by omega)

private theorem cpi7_above_u64 {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) {p : Ptr}
    (hp : STACK_MEM_HI.toNat ≤ p.toNat) (hnw : p.toNat + 8 ≤ 2 ^ 64) :
    u.readU64 p = s.readU64 p :=
  readU64_eq_of_memEqRange hnw fun x hx => by
    unfold inSpan at hx
    exact wire.above x (by omega)

private theorem cpi7_above_accKey {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) {a : AccountView} (wa : AccWindow a) :
    accKey u a = accKey s a := by
  have hw := wa.1
  have hnw := wa.2
  have h8 : ABI.accKeyOffset.toNat = 8 := rfl
  have hk : (AccountView.keyPtr a).toNat = a.toNat + 8 := u64_add_toNat_noWrap (by omega)
  exact cpi7_above_pubkey wire hi (by omega) (by omega)

private theorem cpi7_above_accOwner {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) {a : AccountView} (wa : AccWindow a) :
    accOwner u a = accOwner s a := by
  have hw := wa.1
  have hnw := wa.2
  have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have ho : (AccountView.ownerPtr a).toNat = a.toNat + 40 := u64_add_toNat_noWrap (by omega)
  exact cpi7_above_pubkey wire hi (by omega) (by omega)

private theorem cpi7_isProgInv {s u : SvmState} {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    {percProg : AccountView} {entries : List MetaEntry} {views : List AccountView}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hProgMem : inAccMem percProg 88)
    (wire : CpiInvokeSpec s u call percProg ix entries views) :
    isProgInv (accKey s percProg) u.mem (call.inv u) := by
  rw [isProgInv_iff_readPubkey (accKey s percProg) u (call.inv u), wire.programPtr]
  exact cpi7_above_accKey wire hHi (AccWindow.of_inAccMem88 hProgMem)

private theorem getElem_eq_of_eq {α : Type} {l1 l2 : List α} (h : l1 = l2) {k : Nat} (hk : k < l1.length) :
    l1[k]'hk = l2[k]'(h ▸ hk) := by
  subst h
  rfl

private theorem exists_unit {P : Unit → Prop} : (∃ x : Unit, P x) ↔ P () :=
  ⟨fun ⟨(), h⟩ => h, fun h => ⟨(), h⟩⟩

private theorem expectedCpiInfosList_map_key {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {allViews : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries allViews)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    ∀ (p : Ptr) (vs : List AccountView), (∀ a ∈ vs, AccWindow a) →
      (expectedCpiInfosList s p vs).map (cpiInfoKey u.mem) = vs.map (accKey s)
  | _, [], _ => rfl
  | p, a :: rest, wins => by
    simp only [expectedCpiInfosList, List.map_cons]
    congr 1
    · unfold cpiInfoKey expectedCpiInfo
      dsimp only
      rw [memReadPubkey_eq_readPubkey u]
      exact cpi7_above_accKey wire hi (wins a List.mem_cons_self)
    · exact expectedCpiInfosList_map_key wire hi (p + 56) rest (fun b hb => wins b (List.mem_cons_of_mem _ hb))

private theorem expectedCpiMetasList_map_key {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {allEntries : List MetaEntry} {allViews : List AccountView}
    (wire : CpiInvokeSpec s u call program ix allEntries allViews)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    ∀ (es : List MetaEntry), (∀ e ∈ es, AccWindow e.1) →
      (expectedCpiMetasList es).map (cpiMetaKey u.mem) = es.map (fun e => accKey s e.1)
  | [], _ => rfl
  | (a, w, sg) :: rest, wins => by
    simp only [expectedCpiMetasList, List.map_cons]
    congr 1
    · unfold cpiMetaKey expectedCpiMeta
      dsimp only
      rw [memReadPubkey_eq_readPubkey u]
      exact cpi7_above_accKey wire hi (wins (a, w, sg) List.mem_cons_self)
    · exact expectedCpiMetasList_map_key wire hi rest (fun b hb => wins b (List.mem_cons_of_mem _ hb))

theorem cpi7_resolve_positional {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {dex subj auth destTok mint vaultPda tokProg : AccountView}
    (wire : CpiInvokeSpec s u call program ix
      [(dex, 1, 0), (subj, 1, 0), (auth, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vaultPda, 1, 0), (tokProg, 0, 0)]
      [dex, subj, auth, destTok, mint, vaultPda, tokProg])
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (wins : ∀ a ∈ [dex, subj, auth, destTok, mint, vaultPda, tokProg], AccWindow a)
    (nodup : ([dex, subj, auth, destTok, mint, vaultPda, tokProg].map (accKey s)).Nodup) :
    let inv := call.inv u
    resolveCpiInfos u.mem inv = some inv.infos ∧
    inv.infos.length = 7 ∧
    cpiCalleeAccSpecs u.mem inv = inv.infos.map (cpiCalleeAccSpec u.mem inv) ∧
    (inv.infos.map (cpiInfoKey u.mem)).Nodup ∧
    inv.infos = expectedCpiInfosList s call.infosPtr [dex, subj, auth, destTok, mint, vaultPda, tokProg] := by
  intro inv
  have hInfos := wire.infos
  have hLenI : inv.infos.length = 7 := by
    rw [hInfos]
    rfl
  have hMapI : inv.infos.map (cpiInfoKey u.mem) =
      [dex, subj, auth, destTok, mint, vaultPda, tokProg].map (accKey s) := by
    rw [hInfos]
    exact expectedCpiInfosList_map_key wire hi call.infosPtr _ wins
  have hNdI : (inv.infos.map (cpiInfoKey u.mem)).Nodup := hMapI ▸ nodup
  have hMapM : (decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat).map (cpiMetaKey u.mem) =
      inv.infos.map (cpiInfoKey u.mem) := by
    rw [wire.metas, hMapI]
    exact expectedCpiMetasList_map_key wire hi _ (fun e he => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals exact wins _ (by simp))
  have hRes : resolveCpiInfos u.mem inv = some inv.infos := by
    unfold resolveCpiInfos
    rw [hMapM]
    exact cpi_resolveKeys_positional_of_nodup (cpiInfoKey u.mem) inv.infos hNdI
  have hSpecs : cpiCalleeAccSpecs u.mem inv = inv.infos.map (cpiCalleeAccSpec u.mem inv) := by
    unfold cpiCalleeAccSpecs
    rw [hRes]
    exact cpiCalleeAccSpecsOf_eq_map_of_nodup u.mem inv inv.infos hNdI
  exact ⟨hRes, hLenI, hSpecs, hNdI, hInfos⟩

private theorem totalAccsBytes_map_le {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (infos : List CpiAccountInfo)
    (hLenMax : ∀ info ∈ infos, info.dataLen ≤ MAX_ACCOUNT_DATA_LEN) :
    totalAccsBytes (infos.map (cpiCalleeAccSpec mem inv)) ≤ infos.length * 10_496_104 ∧
    ∀ info ∈ infos, info.dataLen.toNat + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
  induction infos with
  | nil => exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | cons a rest ih =>
    have ha : a.dataLen ≤ MAX_ACCOUNT_DATA_LEN := hLenMax a List.mem_cons_self
    have hMax : MAX_ACCOUNT_DATA_LEN.toNat = 10_485_760 := rfl
    have hRound : ABI.accStrideRoundAdd.toNat = 10343 := by decide
    have hDsz : a.dataLen.toNat + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
      have := UInt64.le_iff_toNat_le.mp ha
      omega
    have hStr := accStride_bounds a.dataLen hDsz
    have hRec := ih fun x hx => hLenMax x (List.mem_cons_of_mem a hx)
    refine ⟨?_, fun x hx => ?_⟩
    · simp only [List.map_cons, List.length_cons, Nat.succ_mul]
      change ((a.dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat +
        totalAccsBytes (rest.map (cpiCalleeAccSpec mem inv)) ≤ _
      have := UInt64.le_iff_toNat_le.mp ha
      omega
    · rcases List.mem_cons.mp hx with rfl | htl
      · exact hDsz
      · exact hRec.2 x htl

theorem cpi7_marshal_some {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {dex subj auth destTok mint vaultPda tokProg : AccountView}
    (wire : CpiInvokeSpec s u call program ix
      [(dex, 1, 0), (subj, 1, 0), (auth, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vaultPda, 1, 0), (tokProg, 0, 0)]
      [dex, subj, auth, destTok, mint, vaultPda, tokProg])
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (wins : ∀ a ∈ [dex, subj, auth, destTok, mint, vaultPda, tokProg], AccWindow a)
    (nodup : ([dex, subj, auth, destTok, mint, vaultPda, tokProg].map (accKey s)).Nodup)
    (hLenMax : ∀ a ∈ [dex, subj, auth, destTok, mint, vaultPda, tokProg],
      s.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN)
    (hIx9 : ix.len = 9) (calleeId : Pubkey) :
    ∃ cs, marshalCpiCalleeState calleeId u.mem (call.inv u) = some cs := by
  obtain ⟨hRes, hLenI, hSpecs, -, hInfos⟩ := cpi7_resolve_positional wire hi wins nodup
  have hInfoMax : ∀ info ∈ (call.inv u).infos, info.dataLen ≤ MAX_ACCOUNT_DATA_LEN := fun info hMem => by
    obtain ⟨a, ha, hEq⟩ := expectedCpiInfosList_mem_dataLen (hInfos ▸ hMem)
    exact hEq ▸ hLenMax a ha
  obtain ⟨hTotLe, hDataSmall⟩ := totalAccsBytes_map_le (mem := u.mem) (inv := call.inv u) (call.inv u).infos hInfoMax
  have hBnd : CpiCalleeMarshalBounds u.mem (call.inv u) := by
    unfold CpiCalleeMarshalBounds
    rw [hRes]
    dsimp only
    rw [hLenI, hSpecs]
    refine ⟨by omega, hDataSmall, ?_⟩
    have hAccLo : ACC_MEM_LO.toNat = 0x4_0000_0000 := rfl
    have hDl : (call.inv u).dataLen.toNat = 9 := by
      rw [wire.dataLen, hIx9]
      rfl
    omega
  unfold marshalCpiCalleeState marshalCpiCalleeStateWith
  rw [(cpiCalleeMarshalBoundsBool_eq_true_iff u.mem (call.inv u)).mpr hBnd]
  exact ⟨_, rfl⟩

theorem expectedInfos_get {s : SvmState} {p : Ptr}
    {dex subj auth destTok mint vaultPda tokProg : AccountView} :
    let infos := expectedCpiInfosList s p [dex, subj, auth, destTok, mint, vaultPda, tokProg]
    infos[0]? = some (expectedCpiInfo s p dex) ∧
    infos[1]? = some (expectedCpiInfo s (p + 56) subj) ∧
    infos[2]? = some (expectedCpiInfo s (p + 56 + 56) auth) ∧
    infos[3]? = some (expectedCpiInfo s (p + 56 + 56 + 56) destTok) ∧
    infos[4]? = some (expectedCpiInfo s (p + 56 + 56 + 56 + 56) mint) ∧
    infos[5]? = some (expectedCpiInfo s (p + 56 + 56 + 56 + 56 + 56) vaultPda) ∧
    infos[6]? = some (expectedCpiInfo s (p + 56 + 56 + 56 + 56 + 56 + 56) tokProg) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem u64ToLeBytes_word_of_memReadBytes {mem : UInt64 → UInt8} {p : Ptr} {op : UInt8} {amt : UInt64}
    (h : memReadBytes mem p 9 = [op] ++ u64ToLeBytes amt) :
    mem p = op ∧ (∀ i : Nat, i < 8 → mem (p + 1 + UInt64.ofNat i) = u64Byte amt i) := by
  have h1 := memReadBytes_add mem p 1 8
  rw [show (1 + 8 : Nat) = 9 from rfl, h] at h1
  simp only [memReadBytes, List.singleton_append] at h1
  have hTail : memReadBytes mem (p + 1) 8 = u64ToLeBytes amt := (List.cons.inj h1).2.symm
  rw [memReadBytes_8_eq_u64ToLeBytes] at hTail
  have hAmt : memReadU64 mem (p + 1) = amt := u64ToLeBytes_injective hTail
  refine ⟨(List.cons.inj h1).1.symm, fun i hi => ?_⟩
  rw [← hAmt]
  have hIdx := congrArg (·[i]?) (memReadBytes_8_eq_u64ToLeBytes mem (p + 1))
  have hByteAt : (memReadBytes mem (p + 1) 8)[i]? = some (mem (p + 1 + UInt64.ofNat i)) := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [memReadBytes, u64_add_assoc]
  have hU64At : (u64ToLeBytes (memReadU64 mem (p + 1)))[i]? = some (u64Byte (memReadU64 mem (p + 1)) i) := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rfl
  rw [hByteAt, hU64At] at hIdx
  exact Option.some.inj hIdx

private theorem cpi7_readU64_of_u64Byte (cs : SvmState) (p v : UInt64)
    (hb : ∀ i : Nat, i < 8 → cs.mem (p + UInt64.ofNat i) = u64Byte v i) :
    cs.readU64 p = v := by
  rw [← memReadU64_eq_readU64 cs]
  apply u64ToLeBytes_injective
  rw [← memReadBytes_8_eq_u64ToLeBytes]
  have h0 : cs.mem p = u64Byte v 0 := by simpa [u64_add_0] using hb 0 (by decide)
  have hB : ∀ k : UInt64, k.toNat < 8 → cs.mem (p + k) = u64Byte v k.toNat := fun k hk => by
    simpa [UInt64.ofNat_toNat] using hb k.toNat hk
  simp [memReadBytes, u64ToLeBytes, u64_add_assoc, u64Byte, h0, hB 1 (by decide), hB 2 (by decide),
    hB 3 (by decide), hB 4 (by decide), hB 5 (by decide), hB 6 (by decide), hB 7 (by decide)]

private theorem cpi7_slot_info_basics {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {dex subj auth destTok mint vaultPda tokProg : AccountView}
    (wire : CpiInvokeSpec s u call program ix
      [(dex, 1, 0), (subj, 1, 0), (auth, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vaultPda, 1, 0), (tokProg, 0, 0)]
      [dex, subj, auth, destTok, mint, vaultPda, tokProg])
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (mems : ∀ a ∈ [dex, subj, auth, destTok, mint, vaultPda, tokProg], inAccMem a 88)
    (nodup : ([dex, subj, auth, destTok, mint, vaultPda, tokProg].map (accKey s)).Nodup)
    (k : Nat) (hk : k < 7) {v : AccountView} {pInfo : Ptr}
    (hVk : [dex, subj, auth, destTok, mint, vaultPda, tokProg][k]? = some v)
    (hIk : (call.inv u).infos[k]? = some (expectedCpiInfo s pInfo v)) :
    ∃ (hRes : resolveCpiInfos u.mem (call.inv u) = some (call.inv u).infos)
      (hkLen : k < (call.inv u).infos.length),
      ((cpiCalleeAccSpecs u.mem (call.inv u))[k]'(by
        rw [cpiCalleeAccSpecs_length hRes]
        exact hkLen)).isDup = false ∧
      ((call.inv u).infos[k]'hkLen).dataLen = s.readU64 (v + ABI.accDataLenOffset) ∧
      ((call.inv u).infos[k]'hkLen).dataPtr = v.dataPtr ∧
      STACK_MEM_HI.toNat ≤ v.dataPtr.toNat := by
  obtain ⟨hRes, hLenI, hSpecs, _, _⟩ := cpi7_resolve_positional wire hi
    (fun a ha => AccWindow.of_inAccMem88 (mems a ha)) nodup
  obtain ⟨_, hInfoK⟩ := List.getElem_of_getElem? hIk
  have hkLen : k < (call.inv u).infos.length := hLenI.symm ▸ hk
  have hW := mems v (List.mem_of_getElem? hVk)
  have hVData := dataPtr_toNat_of_lt (a := v) hW.2
  refine ⟨hRes, hkLen, ?_, ?_, ?_, by
    have := hW.1
    omega⟩
  · simp only [hSpecs, List.getElem_map]
    rfl
  · rw [hInfoK]
    rfl
  · rw [hInfoK]
    rfl

theorem cpi7_readU64_data {calleeId : Pubkey} {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {dex subj auth destTok mint vaultPda tokProg : AccountView}
    {cs : SvmState}
    (wire : CpiInvokeSpec s u call program ix
      [(dex, 1, 0), (subj, 1, 0), (auth, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vaultPda, 1, 0), (tokProg, 0, 0)]
      [dex, subj, auth, destTok, mint, vaultPda, tokProg])
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (mems : ∀ a ∈ [dex, subj, auth, destTok, mint, vaultPda, tokProg], inAccMem a 88)
    (nodup : ([dex, subj, auth, destTok, mint, vaultPda, tokProg].map (accKey s)).Nodup)
    (hM : marshalCpiCalleeState calleeId u.mem (call.inv u) = some cs)
    (k : Nat) (hk : k < 7) {v : AccountView} {pInfo : Ptr}
    (hVk : [dex, subj, auth, destTok, mint, vaultPda, tokProg][k]? = some v)
    (hIk : (call.inv u).infos[k]? = some (expectedCpiInfo s pInfo v))
    {off : UInt64} (hFit : off.toNat + 8 ≤ (s.readU64 (v + ABI.accDataLenOffset)).toNat)
    (hSrcNW : v.dataPtr.toNat + off.toNat + 8 ≤ 2 ^ 64) :
    cs.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k) + off) =
      s.readU64 (v.dataPtr + off) := by
  obtain ⟨hRes, hkLen, hNonDup, hDataLen, hDataPtr, hVAbv⟩ :=
    cpi7_slot_info_basics wire hi mems nodup k hk hVk hIk
  have h1 := marshalCpiCalleeState_data_u64 hM hRes hkLen hNonDup
    (hoff := hDataLen.symm ▸ hFit) (hSrcNW := hDataPtr.symm ▸ hSrcNW)
  rw [UInt64.ofNat_toNat, hDataPtr, memReadU64_eq_readU64 u] at h1
  have hOffNW : (v.dataPtr + off).toNat = v.dataPtr.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  exact h1.trans (cpi7_above_u64 wire hi (by omega) (by omega))

theorem cpi7_data_byte {calleeId : Pubkey} {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {dex subj auth destTok mint vaultPda tokProg : AccountView}
    {cs : SvmState}
    (wire : CpiInvokeSpec s u call program ix
      [(dex, 1, 0), (subj, 1, 0), (auth, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vaultPda, 1, 0), (tokProg, 0, 0)]
      [dex, subj, auth, destTok, mint, vaultPda, tokProg])
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (mems : ∀ a ∈ [dex, subj, auth, destTok, mint, vaultPda, tokProg], inAccMem a 88)
    (nodup : ([dex, subj, auth, destTok, mint, vaultPda, tokProg].map (accKey s)).Nodup)
    (hM : marshalCpiCalleeState calleeId u.mem (call.inv u) = some cs)
    (k : Nat) (hk : k < 7) {v : AccountView} {pInfo : Ptr}
    (hVk : [dex, subj, auth, destTok, mint, vaultPda, tokProg][k]? = some v)
    (hIk : (call.inv u).infos[k]? = some (expectedCpiInfo s pInfo v))
    {off : UInt64} (hFit : off.toNat < (s.readU64 (v + ABI.accDataLenOffset)).toNat)
    (hSrcNW : v.dataPtr.toNat + off.toNat < 2 ^ 64) :
    cs.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k) + off) =
      s.mem (v.dataPtr + off) := by
  obtain ⟨hRes, hkLen, hNonDup, hDataLen, hDataPtr, hVAbv⟩ :=
    cpi7_slot_info_basics wire hi mems nodup k hk hVk hIk
  have h1 := marshalCpiCalleeState_data_byte hM hRes hkLen hNonDup (hoff := hDataLen.symm ▸ hFit)
  rw [UInt64.ofNat_toNat, hDataPtr] at h1
  have hOffNW : (v.dataPtr + off).toNat = v.dataPtr.toNat + off.toNat := u64_add_toNat_noWrap hSrcNW
  exact h1.trans (wire.above (v.dataPtr + off) (by omega))

theorem cpi7_readPubkey_data {calleeId : Pubkey} {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {dex subj auth destTok mint vaultPda tokProg : AccountView}
    {cs : SvmState}
    (wire : CpiInvokeSpec s u call program ix
      [(dex, 1, 0), (subj, 1, 0), (auth, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vaultPda, 1, 0), (tokProg, 0, 0)]
      [dex, subj, auth, destTok, mint, vaultPda, tokProg])
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (mems : ∀ a ∈ [dex, subj, auth, destTok, mint, vaultPda, tokProg], inAccMem a 88)
    (nodup : ([dex, subj, auth, destTok, mint, vaultPda, tokProg].map (accKey s)).Nodup)
    (hM : marshalCpiCalleeState calleeId u.mem (call.inv u) = some cs)
    (k : Nat) (hk : k < 7) {v : AccountView} {pInfo : Ptr}
    (hVk : [dex, subj, auth, destTok, mint, vaultPda, tokProg][k]? = some v)
    (hIk : (call.inv u).infos[k]? = some (expectedCpiInfo s pInfo v))
    {off : UInt64} (hFit : off.toNat + 32 ≤ (s.readU64 (v + ABI.accDataLenOffset)).toNat)
    (hSrcNW : v.dataPtr.toNat + off.toNat + 32 ≤ 2 ^ 64) :
    readPubkey cs (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k) + off) =
      readPubkey s (v.dataPtr + off) := by
  have hw : ∀ (d : UInt64), d.toNat ≤ 24 →
      cs.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k) + off + d) =
        s.readU64 (v.dataPtr + off + d) := fun d hd => by
    have hD : (off + d).toNat = off.toNat + d.toNat := u64_add_toNat_noWrap (by omega)
    have h := cpi7_readU64_data wire hi mems nodup hM k hk hVk hIk (off := off + d) (by omega) (by omega)
    simpa only [u64_add_assoc] using h
  unfold readPubkey
  rw [cpi7_readU64_data wire hi mems nodup hM k hk hVk hIk (off := off) (by omega) (by omega),
    hw 8 (by decide), hw 16 (by decide), hw 24 (by decide)]

theorem cpi7_readU32_data {calleeId : Pubkey} {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {dex subj auth destTok mint vaultPda tokProg : AccountView}
    {cs : SvmState}
    (wire : CpiInvokeSpec s u call program ix
      [(dex, 1, 0), (subj, 1, 0), (auth, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vaultPda, 1, 0), (tokProg, 0, 0)]
      [dex, subj, auth, destTok, mint, vaultPda, tokProg])
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (mems : ∀ a ∈ [dex, subj, auth, destTok, mint, vaultPda, tokProg], inAccMem a 88)
    (nodup : ([dex, subj, auth, destTok, mint, vaultPda, tokProg].map (accKey s)).Nodup)
    (hM : marshalCpiCalleeState calleeId u.mem (call.inv u) = some cs)
    (k : Nat) (hk : k < 7) {v : AccountView} {pInfo : Ptr}
    (hVk : [dex, subj, auth, destTok, mint, vaultPda, tokProg][k]? = some v)
    (hIk : (call.inv u).infos[k]? = some (expectedCpiInfo s pInfo v))
    {off : UInt64} (hFit : off.toNat + 4 ≤ (s.readU64 (v + ABI.accDataLenOffset)).toNat)
    (hSrcNW : v.dataPtr.toNat + off.toNat + 4 ≤ 2 ^ 64) :
    cs.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k) + off) =
      s.readU32 (v.dataPtr + off) := by
  have hb : ∀ (d : UInt64), d.toNat ≤ 3 →
      cs.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k) + off + d) =
        s.mem (v.dataPtr + off + d) := fun d hd => by
    have hD : (off + d).toNat = off.toNat + d.toNat := u64_add_toNat_noWrap (by omega)
    have h := cpi7_data_byte wire hi mems nodup hM k hk hVk hIk (off := off + d) (by omega) (by omega)
    simpa only [u64_add_assoc] using h
  unfold SvmState.readU32
  rw [cpi7_data_byte wire hi mems nodup hM k hk hVk hIk (off := off) (by omega) (by omega),
    hb 1 (by decide), hb 2 (by decide), hb 3 (by decide)]

private theorem cpi7_slot_valid {cs : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) {k : Nat} (hkS : k < specs.length)
    (hNd : (specs[k]'hkS).isDup = false) :
    let sp := specs[k]'hkS
    let p := accPtr ACC_MEM_LO specs k
    cs.mem p = ABI.nonDupMarker ∧
    cs.readU8 (p + ABI.accIsSignerOffset) = sp.isSigner ∧
    cs.readU8 (p + ABI.accIsWritableOffset) = sp.isWritable ∧
    accKey cs p = sp.key ∧ accOwner cs p = sp.owner ∧
    cs.readU64 (p + ABI.accLamportsOffset) = sp.lamports ∧
    cs.readU64 (p + ABI.accDataLenOffset) = sp.dataLen := by
  have hsp := hv.slotsValid k hkS
  unfold ValidAccSlot at hsp
  simp only [hNd, Bool.false_eq_true, ↓reduceIte] at hsp
  exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2.1,
    hsp.2.2.2.2.2.2.2.1⟩

private theorem cpi7_slot_bnd {cs : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) {k : Nat} (hkS : k < specs.length)
    (h88 : 88 ≤ (specs[k]'hkS).stride.toNat) :
    ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs k).toNat ∧
    (accPtr ACC_MEM_LO specs k).toNat + (specs[k]'hkS).stride.toNat < 2 ^ 64 ∧
    88 ≤ (specs[k]'hkS).stride.toNat := by
  have hP := hv.accPtr_toNat (Nat.le_of_lt hkS)
  have hT := accOffsetNat_add_stride_le_total hkS
  have hNW := hv.noWrap
  exact ⟨by omega, by omega, h88⟩

private theorem cpi7_baseline_slot_mem {calleeId : Pubkey} {u : SvmState} {inv : CpiInvocation}
    {cs : SvmState} (hM : marshalCpiCalleeState calleeId u.mem inv = some cs)
    (hSLen : (cpiCalleeAccSpecs u.mem inv).length = 7)
    (hND : ∀ k : Fin 7, ((cpiCalleeAccSpecs u.mem inv)[k.1]'(hSLen.symm ▸ k.2)).isDup = false)
    {sl : UInt64 × Bool} (hsl : sl ∈ cs.cpiBaselineSlots) :
    ∃ (k : Nat) (hk : k < 7),
      sl = (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) k,
            ((cpiCalleeAccSpecs u.mem inv)[k]'(hSLen.symm ▸ hk)).isWritable != 0) := by
  rw [(marshalCpiCalleeStateWith_baseline hM).2] at hsl
  unfold cpiBaselineSlotsOf at hsl
  rw [List.mem_filterMap] at hsl
  obtain ⟨⟨sp, k⟩, hkIn, hEqSl⟩ := hsl
  have hkLen : k < (cpiCalleeAccSpecs u.mem inv).length := by
    have := List.mem_zipIdx hkIn
    omega
  have hSpEq : sp = (cpiCalleeAccSpecs u.mem inv)[k]'hkLen := by simpa using (List.mem_zipIdx hkIn).2.2
  have hK7 : k < 7 := by omega
  have hNotDup : sp.isDup = false := hSpEq ▸ hND ⟨k, hK7⟩
  simp only [hNotDup, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hEqSl
  exact ⟨k, hK7, hEqSl.symm.trans (by rw [hSpEq])⟩

private theorem cpi7_metas_check {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {dex subj auth destTok mint vaultPda tokProg : AccountView}
    (wire : CpiInvokeSpec s u call program ix
      [(dex, 1, 0), (subj, 1, 0), (auth, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vaultPda, 1, 0), (tokProg, 0, 0)]
      [dex, subj, auth, destTok, mint, vaultPda, tokProg])
    (hRes : resolveCpiInfos u.mem (call.inv u) = some (call.inv u).infos)
    (hPriv : cpiPrivilegesValid u.mem (call.inv u) = true) :
    (call.inv u).metasLen ≠ 0 ∧ (call.inv u).metasPtr ≠ 0 ∧
    (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat).length = 7 ∧
    ∀ (k : Nat) (hkM : k < (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat).length)
      (hkI : k < (call.inv u).infos.length),
      let m := (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat)[k]'hkM
      let info := (call.inv u).infos[k]'hkI
      (!m.isWritable || (cpiCallerPrivileges (call.inv u).callerSlotPrivileges u.mem info).2) = true ∧
      (!m.isSigner || (cpiCallerPrivileges (call.inv u).callerSlotPrivileges u.mem info).1 ||
        cpiSignedBySeeds u.mem (call.inv u).callerProgramId info.keyPtr
          (call.inv u).seedsPtr (call.inv u).seedsLen) = true := by
  obtain ⟨_, _, _, hMLZ, resP, hResP, hCheck⟩ := (cpiMetasResolveOk_eq_true_iff u.mem (call.inv u)).mp hPriv
  cases Option.some.inj (hResP.symm.trans hRes)
  have hMetasLen : (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat).length = 7 := by
    rw [wire.metas]
    rfl
  have hMLne : (call.inv u).metasLen ≠ 0 := fun h0 => by
    have : (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat).length = 0 := by
      rw [h0]
      rfl
    omega
  exact ⟨hMLne, hMLZ hMLne, hMetasLen, hCheck⟩

theorem cpi7_slot_allows_write {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {dex subj auth destTok mint vaultPda tokProg : AccountView}
    (wire : CpiInvokeSpec s u call program ix
      [(dex, 1, 0), (subj, 1, 0), (auth, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vaultPda, 1, 0), (tokProg, 0, 0)]
      [dex, subj, auth, destTok, mint, vaultPda, tokProg])
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (wins : ∀ a ∈ [dex, subj, auth, destTok, mint, vaultPda, tokProg], AccWindow a)
    (nodup : ([dex, subj, auth, destTok, mint, vaultPda, tokProg].map (accKey s)).Nodup)
    (hPriv : cpiPrivilegesValid u.mem (call.inv u) = true)
    {k : Nat} (hk : k < 7) {v : AccountView} {pInfo : Ptr} {sg : UInt8}
    (hMk : (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat)[k]? = some (expectedCpiMeta v 1 sg))
    (hIk : (call.inv u).infos[k]? = some (expectedCpiInfo s pInfo v)) :
    ∀ (hkI : k < (call.inv u).infos.length),
      cpiMetaAllowsWrite u.mem (call.inv u) ((call.inv u).infos[k]'hkI) = true := by
  intro hkI
  obtain ⟨hRes, _, _, _, _⟩ := cpi7_resolve_positional wire hi wins nodup
  obtain ⟨hMLne, hMPne, hMLen, hCheck⟩ := cpi7_metas_check wire hRes hPriv
  obtain ⟨_, hmEl⟩ := List.getElem_of_getElem? hMk
  obtain ⟨_, hiEl⟩ := List.getElem_of_getElem? hIk
  have hc := (hCheck k (hMLen.symm ▸ hk) hkI).1
  rw [hmEl] at hc
  have hCw : (cpiCallerPrivileges (call.inv u).callerSlotPrivileges u.mem ((call.inv u).infos[k]'hkI)).2 = true := by
    simp only [expectedCpiMeta, Bool.or_eq_true, Bool.not_eq_true'] at hc
    exact hc.resolve_left (by decide)
  refine cpiMetaAllowsWrite_of_calleeWritable u.mem (call.inv u) k ((call.inv u).infos[k]'hkI) ?_
  unfold cpiCalleeIsWritable
  have hEq32 : memEq32 u.mem ((call.inv u).infos[k]'hkI).keyPtr (expectedCpiMeta v 1 sg).pubkeyPtr = true := by
    rw [hiEl]
    exact (memEq32_iff_memReadPubkey u.mem _ _).mpr rfl
  have hNeg : (!(cpiCallerPrivileges (call.inv u).callerSlotPrivileges u.mem ((call.inv u).infos[k]'hkI)).2 ||
      (call.inv u).metasLen == 0 || (call.inv u).metasPtr == 0) = false := by
    simp [hCw, hMLne, hMPne]
  have hWrtTrue : (expectedCpiMeta v 1 sg).isWritable = true := rfl
  simp only [hNeg, Bool.false_eq_true, ↓reduceIte, hMk, hWrtTrue, hEq32]
  rfl

private theorem cpi7_stride_ge88 {calleeId : Pubkey} {u : SvmState} {inv : CpiInvocation} {cs : SvmState}
    (hM : marshalCpiCalleeState calleeId u.mem inv = some cs)
    (hRes : resolveCpiInfos u.mem inv = some inv.infos)
    (hSpecs : cpiCalleeAccSpecs u.mem inv = inv.infos.map (cpiCalleeAccSpec u.mem inv))
    {k : Nat} (hkS : k < (cpiCalleeAccSpecs u.mem inv).length) :
    88 + (inv.infos[k]'(by
      rw [← cpiCalleeAccSpecs_length hRes]
      exact hkS)).dataLen.toNat + ABI.maxPermittedDataIncrease.toNat ≤
      ((cpiCalleeAccSpecs u.mem inv)[k]'hkS).stride.toNat := by
  have hkI : k < inv.infos.length := by
    rw [← cpiCalleeAccSpecs_length hRes]
    exact hkS
  have hBnd := (marshalCpiCalleeState_fields hM).1
  simp only [CpiCalleeMarshalBounds, hRes] at hBnd
  have hSb := accStride_bounds (inv.infos[k]'hkI).dataLen (hBnd.2.1 _ (List.getElem_mem hkI))
  have hStrEq : ((cpiCalleeAccSpecs u.mem inv)[k]'hkS).stride =
      ((inv.infos[k]'hkI).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    simp only [hSpecs, List.getElem_map]
    rfl
  rw [hStrEq]
  have := hSb.1
  omega

private theorem cpi7_callerSlotPriv_at {calleeId : Pubkey} {u : SvmState} {inv : CpiInvocation} {cs : SvmState}
    (hM : marshalCpiCalleeState calleeId u.mem inv = some cs)
    (hRes : resolveCpiInfos u.mem inv = some inv.infos)
    (hLenI : inv.infos.length = 7)
    (hSpecs : cpiCalleeAccSpecs u.mem inv = inv.infos.map (cpiCalleeAccSpec u.mem inv))
    (k : Nat) (hk : k < 7) :
    let specs := cpiCalleeAccSpecs u.mem inv
    let hk' : k < specs.length := by
      rw [cpiCalleeAccSpecs_length hRes, hLenI]
      exact hk
    ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs k).toNat ∧
    (accPtr ACC_MEM_LO specs k).toNat + 88 ≤ 2 ^ 64 ∧
    cs.callerSlotPrivileges (accPtr ACC_MEM_LO specs k + ABI.accLamportsOffset) =
      some ((specs[k]'hk').isSigner != 0, (specs[k]'hk').isWritable != 0) := by
  intro specs hk'
  have hv := marshalCpiCalleeState_valid_input hM
  have hSLen : specs.length = 7 := by
    change (cpiCalleeAccSpecs u.mem inv).length = 7
    rw [cpiCalleeAccSpecs_length hRes, hLenI]
  have hNoW := hv.noWrap
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have hNonDup : (specs[k]'hk').isDup = false := by
    change ((cpiCalleeAccSpecs u.mem inv)[k]'hk').isDup = false
    simp only [hSpecs, List.getElem_map]
    rfl
  have hCsp : cs.callerSlotPrivileges = pinCpiCallerSlots fun p =>
      let idxs := List.range specs.length
      (idxs.find? fun i => p == accPtr ACC_MEM_LO specs i + ABI.accLamportsOffset).bind fun i =>
        match specs[i]? with
        | some spec => if spec.isDup then none else some (spec.isSigner != 0, spec.isWritable != 0)
        | none => none := by
    unfold marshalCpiCalleeState marshalCpiCalleeStateWith at hM
    split at hM
    · cases hM
      rfl
    · cases hM
  have hSlot72 : ∀ j (hj : j < specs.length),
      ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs j).toNat ∧
      (accPtr ACC_MEM_LO specs j).toNat + (specs[j]'hj).stride.toNat < 2 ^ 64 ∧
      88 ≤ (specs[j]'hj).stride.toNat ∧
      (accPtr ACC_MEM_LO specs j + ABI.accLamportsOffset).toNat = (accPtr ACC_MEM_LO specs j).toNat + 72 := by
    intro j hj
    obtain ⟨h1, h2, h3⟩ := cpi7_slot_bnd hv hj (by
      have := cpi7_stride_ge88 hM hRes hSpecs hj
      omega)
    dsimp only [specs] at h1 h2 h3 ⊢
    exact ⟨h1, h2, h3, u64_add_toNat_noWrap (by uomega)⟩
  obtain ⟨hLoK, hNWK, hSk, hK72⟩ := hSlot72 k hk'
  have hNz : accPtr ACC_MEM_LO specs k + ABI.accLamportsOffset ≠ 0 := fun hz => by
    have h0 := congrArg UInt64.toNat hz
    have hLo : 0 < ACC_MEM_LO.toNat := by decide
    rw [hK72] at h0
    uomega
  have hEqIdxs : ∀ i : Nat, i < 7 →
      (accPtr ACC_MEM_LO specs k + ABI.accLamportsOffset ==
        accPtr ACC_MEM_LO specs i + ABI.accLamportsOffset) = decide (i = k) := fun i hi7 => by
    have hi' : i < specs.length := hSLen.symm ▸ hi7
    obtain ⟨_, _, hSi, hI72⟩ := hSlot72 i hi'
    by_cases hik : i = k
    · subst hik
      simp
    · have hDj := hv.slots_disjoint hi' hk' hik
      have hNe : accPtr ACC_MEM_LO specs k + ABI.accLamportsOffset ≠
          accPtr ACC_MEM_LO specs i + ABI.accLamportsOffset := fun he => by
        have hNat := congrArg UInt64.toNat he
        dsimp only [specs] at hDj hSk hSi hK72 hI72 hNat
        rw [hK72, hI72] at hNat
        rcases hDj with hl | hr
        all_goals omega
      rw [beq_false_of_ne hNe, decide_eq_false hik]
  have hFind : (List.range specs.length).find?
      (fun i => accPtr ACC_MEM_LO specs k + ABI.accLamportsOffset ==
        accPtr ACC_MEM_LO specs i + ABI.accLamportsOffset) = some k := by
    rw [hSLen]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.find?]
    all_goals rw [hEqIdxs 0 (by decide), hEqIdxs 1 (by decide), hEqIdxs 2 (by decide),
      hEqIdxs 3 (by decide), hEqIdxs 4 (by decide), hEqIdxs 5 (by decide), hEqIdxs 6 (by decide)]
    all_goals decide
  refine ⟨hLoK, by omega, ?_⟩
  rw [hCsp]
  unfold pinCpiCallerSlots
  rw [beq_false_of_ne hNz]
  dsimp only
  rw [hFind]
  simp only [Option.bind_some, List.getElem?_eq_getElem hk', hNonDup, Bool.false_eq_true, ↓reduceIte]

theorem cpi7_valid_slot_meta {calleeId : Pubkey} {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {dex subj auth destTok mint vaultPda tokProg : AccountView}
    {cs : SvmState}
    (wire : CpiInvokeSpec s u call program ix
      [(dex, 1, 0), (subj, 1, 0), (auth, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vaultPda, 1, 0), (tokProg, 0, 0)]
      [dex, subj, auth, destTok, mint, vaultPda, tokProg])
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (wins : ∀ a ∈ [dex, subj, auth, destTok, mint, vaultPda, tokProg], AccWindow a)
    (nodup : ([dex, subj, auth, destTok, mint, vaultPda, tokProg].map (accKey s)).Nodup)
    (hPriv : cpiPrivilegesValid u.mem (call.inv u) = true)
    (hM : marshalCpiCalleeState calleeId u.mem (call.inv u) = some cs) :
    let specs := cpiCalleeAccSpecs u.mem (call.inv u)
    let c0 := accPtr ACC_MEM_LO specs 0
    let c1 := accPtr ACC_MEM_LO specs 1
    let c2 := accPtr ACC_MEM_LO specs 2
    let c3 := accPtr ACC_MEM_LO specs 3
    let c4 := accPtr ACC_MEM_LO specs 4
    let c5 := accPtr ACC_MEM_LO specs 5
    let c6 := accPtr ACC_MEM_LO specs 6
    (∀ k : Fin 7, cs.mem (accPtr ACC_MEM_LO specs k.1) = ABI.nonDupMarker ∧
      (specs[k.1]'(by
        rw [cpiCalleeAccSpecs_length (cpi7_resolve_positional wire hi wins nodup).1,
          (cpi7_resolve_positional wire hi wins nodup).2.1]
        exact k.2)).isDup = false) ∧
    (accKey cs c0 = accKey s dex ∧ accKey cs c1 = accKey s subj ∧ accKey cs c2 = accKey s auth ∧
     accKey cs c3 = accKey s destTok ∧ accKey cs c4 = accKey s mint ∧ accKey cs c5 = accKey s vaultPda ∧
     accKey cs c6 = accKey s tokProg) ∧
    (accOwner cs c0 = accOwner s dex ∧ accOwner cs c1 = accOwner s subj ∧
     accOwner cs c3 = accOwner s destTok ∧ accOwner cs c4 = accOwner s mint ∧
     accOwner cs c5 = accOwner s vaultPda) ∧
    (cs.readU64 (c0 + ABI.accDataLenOffset) = s.readU64 (dex + ABI.accDataLenOffset) ∧
     cs.readU64 (c1 + ABI.accDataLenOffset) = s.readU64 (subj + ABI.accDataLenOffset) ∧
     cs.readU64 (c3 + ABI.accDataLenOffset) = s.readU64 (destTok + ABI.accDataLenOffset) ∧
     cs.readU64 (c4 + ABI.accDataLenOffset) = s.readU64 (mint + ABI.accDataLenOffset) ∧
     cs.readU64 (c5 + ABI.accDataLenOffset) = s.readU64 (vaultPda + ABI.accDataLenOffset)) ∧
    cs.mem (c0 + ABI.accIsWritableOffset) ≠ 0 ∧ cs.mem (c1 + ABI.accIsWritableOffset) ≠ 0 ∧
    cs.mem (c3 + ABI.accIsWritableOffset) ≠ 0 ∧ cs.mem (c5 + ABI.accIsWritableOffset) ≠ 0 ∧
    cs.mem (c2 + ABI.accIsSignerOffset) ≠ 0 ∧
    SplTokenSpecs.accCallerWritable cs c3 = true ∧ SplTokenSpecs.accCallerWritable cs c5 = true ∧
    (∀ k : Fin 7, CallerAccount cs (accPtr ACC_MEM_LO specs k.1)) := by
  intro specs c0 c1 c2 c3 c4 c5 c6
  have hv := marshalCpiCalleeState_valid_input hM
  obtain ⟨hRes, hLenI, hSpecs, _, hInfos⟩ := cpi7_resolve_positional wire hi wins nodup
  have hSLen : specs.length = 7 := by
    change (cpiCalleeAccSpecs u.mem (call.inv u)).length = 7
    rw [cpiCalleeAccSpecs_length hRes, hLenI]
  have hNonDup : ∀ k : Fin 7, (specs[k.1]'(hSLen.symm ▸ k.2)).isDup = false := fun k => by
    change ((cpiCalleeAccSpecs u.mem (call.inv u))[k.1]'(hSLen.symm ▸ k.2)).isDup = false
    simp only [hSpecs, List.getElem_map]
    rfl
  have hSpecAt : ∀ (k : Nat) (hk : k < 7),
      specs[k]'(hSLen.symm ▸ hk) = cpiCalleeAccSpec u.mem (call.inv u) ((call.inv u).infos[k]'(hLenI.symm ▸ hk)) :=
    fun k hk => by
      change (cpiCalleeAccSpecs u.mem (call.inv u))[k]'(hSLen.symm ▸ hk) = _
      simp only [hSpecs, List.getElem_map]
  have hSlotOk : ∀ (k : Nat) (hk : k < 7),
      let sp := specs[k]'(hSLen.symm ▸ hk)
      let p := accPtr ACC_MEM_LO specs k
      cs.mem p = ABI.nonDupMarker ∧
      cs.readU8 (p + ABI.accIsSignerOffset) = sp.isSigner ∧
      cs.readU8 (p + ABI.accIsWritableOffset) = sp.isWritable ∧
      accKey cs p = sp.key ∧ accOwner cs p = sp.owner ∧
      cs.readU64 (p + ABI.accDataLenOffset) = sp.dataLen := fun k hk =>
    let h := cpi7_slot_valid hv (hSLen.symm ▸ hk) (hNonDup ⟨k, hk⟩)
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2⟩
  have hSpecFields : ∀ (k : Nat) (hk : k < 7) (v : AccountView) (pInfo : Ptr),
      (call.inv u).infos[k]? = some (expectedCpiInfo s pInfo v) → AccWindow v →
      accKey cs (accPtr ACC_MEM_LO specs k) = accKey s v ∧
      accOwner cs (accPtr ACC_MEM_LO specs k) = accOwner s v ∧
      cs.readU64 (accPtr ACC_MEM_LO specs k + ABI.accDataLenOffset) = s.readU64 (v + ABI.accDataLenOffset) := by
    intro k hk v pInfo hIk wv
    obtain ⟨_, hInfo⟩ := List.getElem_of_getElem? hIk
    obtain ⟨_, _, _, hK, hO, hL⟩ := hSlotOk k hk
    rw [hSpecAt k hk, hInfo] at hK hO hL
    refine ⟨hK.trans ?_, hO.trans ?_, hL⟩
    · change memReadPubkey u.mem (v + ABI.accKeyOffset) = accKey s v
      rw [memReadPubkey_eq_readPubkey u]
      exact cpi7_above_accKey wire hi wv
    · change memReadPubkey u.mem (v + ABI.accOwnerOffset) = accOwner s v
      rw [memReadPubkey_eq_readPubkey u]
      exact cpi7_above_accOwner wire hi wv
  have hWrAllow : ∀ (k : Nat) (hk : k < 7) (v : AccountView) (pInfo : Ptr) (sg : UInt8),
      (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat)[k]? = some (expectedCpiMeta v 1 sg) →
      (call.inv u).infos[k]? = some (expectedCpiInfo s pInfo v) →
      cs.mem (accPtr ACC_MEM_LO specs k + ABI.accIsWritableOffset) ≠ 0 ∧
      SplTokenSpecs.accCallerWritable cs (accPtr ACC_MEM_LO specs k) = true := by
    intro k hk v pInfo sg hMk hIk
    have hAllow := cpi7_slot_allows_write wire hi wins nodup hPriv hk hMk hIk (hLenI.symm ▸ hk)
    have hW1 : (specs[k]'(hSLen.symm ▸ hk)).isWritable = 1 := by
      rw [hSpecAt k hk]
      simp [cpiCalleeAccSpec, hAllow]
    obtain ⟨_, _, hPrivK⟩ := cpi7_callerSlotPriv_at hM hRes hLenI hSpecs k hk
    refine ⟨by
      change cs.readU8 (accPtr ACC_MEM_LO specs k + ABI.accIsWritableOffset) ≠ 0
      rw [(hSlotOk k hk).2.2.1, hW1]
      decide, ?_⟩
    unfold SplTokenSpecs.accCallerWritable
    rw [hPrivK, hW1]
    simp
  have hSg2 : cs.mem (c2 + ABI.accIsSignerOffset) ≠ 0 := by
    obtain ⟨hMLne, hMPne, hMetasLen, hCheck⟩ := cpi7_metas_check wire hRes hPriv
    have hkI : 2 < (call.inv u).infos.length := hLenI.symm ▸ (by decide)
    have hM2 : (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat)[2]? =
        some (expectedCpiMeta auth 0 1) := by
      rw [wire.metas]
      rfl
    have hI2 : (call.inv u).infos[2]? = some (expectedCpiInfo s (call.infosPtr + 56 + 56) auth) := by
      rw [hInfos]
      rfl
    obtain ⟨_, hmEl⟩ := List.getElem_of_getElem? hM2
    obtain ⟨_, hiEl⟩ := List.getElem_of_getElem? hI2
    have hc := (hCheck 2 (hMetasLen.symm ▸ (by decide)) hkI).2
    rw [hmEl] at hc
    have hAuthSg : ((cpiCallerPrivileges (call.inv u).callerSlotPrivileges u.mem ((call.inv u).infos[2]'hkI)).1 ||
        cpiSignedBySeeds u.mem (call.inv u).callerProgramId ((call.inv u).infos[2]'hkI).keyPtr
          (call.inv u).seedsPtr (call.inv u).seedsLen) = true := by
      simp only [expectedCpiMeta, Bool.or_eq_true, Bool.not_eq_true'] at hc
      rcases hc with (hF | hFst) | hT
      · exact absurd hF (by decide)
      · exact (Bool.or_eq_true _ _).mpr (Or.inl hFst)
      · exact (Bool.or_eq_true _ _).mpr (Or.inr hT)
    have hEq32 : memEq32 u.mem ((call.inv u).infos[2]'hkI).keyPtr (expectedCpiMeta auth 0 1).pubkeyPtr = true := by
      rw [hiEl]
      exact (memEq32_iff_memReadPubkey u.mem _ _).mpr rfl
    have hCalSg : cpiCalleeIsSigner u.mem (call.inv u) 2 ((call.inv u).infos[2]'hkI) = true := by
      unfold cpiCalleeIsSigner
      have hNeg : ((call.inv u).metasLen == 0 || (call.inv u).metasPtr == 0) = false := by
        simp [hMLne, hMPne]
      have hSgTrue : (expectedCpiMeta auth 0 1).isSigner = true := rfl
      simp only [hNeg, Bool.false_eq_true, ↓reduceIte, hM2, hSgTrue, hEq32, hAuthSg]
      rfl
    have hAllow := cpiCalleeIsSigner_implies_cpiMetaAllowsSign u.mem (call.inv u) 2 ((call.inv u).infos[2]'hkI) hCalSg
    have hS1 : (specs[2]'(hSLen.symm ▸ (by decide))).isSigner = 1 := by
      rw [hSpecAt 2 (by decide)]
      simp [cpiCalleeAccSpec, hAllow]
    change cs.readU8 (c2 + ABI.accIsSignerOffset) ≠ 0
    rw [(hSlotOk 2 (by decide)).2.1, hS1]
    decide
  have hSlotCaller : ∀ k : Fin 7, CallerAccount cs (accPtr ACC_MEM_LO specs k.1) := fun ⟨k, hk⟩ => by
    obtain ⟨hLo, hNW, hPrivK⟩ := cpi7_callerSlotPriv_at hM hRes hLenI hSpecs k hk
    refine ⟨hLo, hNW, ?_⟩
    dsimp only [specs]
    simp [hPrivK]
  have hIAll : (call.inv u).infos[0]? = some (expectedCpiInfo s call.infosPtr dex) ∧
      (call.inv u).infos[1]? = some (expectedCpiInfo s (call.infosPtr + 56) subj) ∧
      (call.inv u).infos[2]? = some (expectedCpiInfo s (call.infosPtr + 56 + 56) auth) ∧
      (call.inv u).infos[3]? = some (expectedCpiInfo s (call.infosPtr + 56 + 56 + 56) destTok) ∧
      (call.inv u).infos[4]? = some (expectedCpiInfo s (call.infosPtr + 56 + 56 + 56 + 56) mint) ∧
      (call.inv u).infos[5]? = some (expectedCpiInfo s (call.infosPtr + 56 + 56 + 56 + 56 + 56) vaultPda) ∧
      (call.inv u).infos[6]? = some (expectedCpiInfo s (call.infosPtr + 56 + 56 + 56 + 56 + 56 + 56) tokProg) :=
    hInfos ▸ expectedInfos_get
  have hMAll :
      (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat)[0]? = some (expectedCpiMeta dex 1 0) ∧
      (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat)[1]? = some (expectedCpiMeta subj 1 0) ∧
      (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat)[3]? =
        some (expectedCpiMeta destTok 1 0) ∧
      (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat)[5]? =
        some (expectedCpiMeta vaultPda 1 0) := by
    rw [wire.metas]
    exact ⟨rfl, rfl, rfl, rfl⟩
  have f0 := hSpecFields 0 (by decide) dex _ hIAll.1 (wins dex (by simp))
  have f1 := hSpecFields 1 (by decide) subj _ hIAll.2.1 (wins subj (by simp))
  have f2 := hSpecFields 2 (by decide) auth _ hIAll.2.2.1 (wins auth (by simp))
  have f3 := hSpecFields 3 (by decide) destTok _ hIAll.2.2.2.1 (wins destTok (by simp))
  have f4 := hSpecFields 4 (by decide) mint _ hIAll.2.2.2.2.1 (wins mint (by simp))
  have f5 := hSpecFields 5 (by decide) vaultPda _ hIAll.2.2.2.2.2.1 (wins vaultPda (by simp))
  have f6 := hSpecFields 6 (by decide) tokProg _ hIAll.2.2.2.2.2.2 (wins tokProg (by simp))
  have w0 := hWrAllow 0 (by decide) dex _ 0 hMAll.1 hIAll.1
  have w1 := hWrAllow 1 (by decide) subj _ 0 hMAll.2.1 hIAll.2.1
  have w3 := hWrAllow 3 (by decide) destTok _ 0 hMAll.2.2.1 hIAll.2.2.2.1
  have w5 := hWrAllow 5 (by decide) vaultPda _ 0 hMAll.2.2.2 hIAll.2.2.2.2.2.1
  exact ⟨fun k => ⟨(hSlotOk k.1 k.2).1, hNonDup k⟩, ⟨f0.1, f1.1, f2.1, f3.1, f4.1, f5.1, f6.1⟩,
    ⟨f0.2.1, f1.2.1, f3.2.1, f4.2.1, f5.2.1⟩, ⟨f0.2.2, f1.2.2, f3.2.2, f4.2.2, f5.2.2⟩,
    w0.1, w1.1, w3.1, w5.1, hSg2, w3.2, w5.2, hSlotCaller⟩

theorem valid7_parse_and_unpack {cs : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) (hLen : specs.length = 7)
    (hNonDup : ∀ k : Fin 7, (specs[k.1]'(by omega)).isDup = false) :
    let c0 := accPtr ACC_MEM_LO specs 0
    let c1 := accPtr ACC_MEM_LO specs 1
    let c2 := accPtr ACC_MEM_LO specs 2
    let c3 := accPtr ACC_MEM_LO specs 3
    let c4 := accPtr ACC_MEM_LO specs 4
    let c5 := accPtr ACC_MEM_LO specs 5
    let c6 := accPtr ACC_MEM_LO specs 6
    let ix : LeanSVM.ByteSlice := ⟨afterAccsPtr ACC_MEM_LO specs + 8, ixLen⟩
    let pid : Ptr := afterAccsPtr ACC_MEM_LO specs + 8 + ixLen
    Input.parseIxOnly ACC_MEM_LO cs = .ok (7, c0, ix, pid) cs ∧
    VaultOps.VaultTransferAccs.unpack ACC_MEM_LO cs = .ok (c0, c1, c2, c3, c4, c5, c6, ix, pid) cs ∧
    parseStrict7Trail ACC_MEM_LO PErr.aliasedAccounts cs =
      .ok (c0, c1, c2, c3, c4, c5, c6, accPtr ACC_MEM_LO specs 7, 0, ix, pid) cs := by
  have hP7 := hv.parse7_valid (by omega)
  have hPix := hv.parseIxOnly_valid
  rw [hLen] at hPix
  have hNdNat : ∀ (k : Nat) (hk : k < 7),
      AccountView.requireNonDup (accPtr ACC_MEM_LO specs k) PErr.aliasedAccounts cs = .ok () cs := fun k hk => by
    have hsl := hv.slotsValid k (by omega)
    unfold ValidAccSlot at hsl
    rw [show (specs[k]'(by omega)).isDup = false from hNonDup ⟨k, hk⟩] at hsl
    exact (AccountView.requireNonDup_ok_iff ..).mpr ⟨hsl.1, rfl⟩
  have hUnp : VaultOps.VaultTransferAccs.unpack ACC_MEM_LO cs = .ok
      (accPtr ACC_MEM_LO specs 0, accPtr ACC_MEM_LO specs 1, accPtr ACC_MEM_LO specs 2,
       accPtr ACC_MEM_LO specs 3, accPtr ACC_MEM_LO specs 4, accPtr ACC_MEM_LO specs 5,
       accPtr ACC_MEM_LO specs 6, ⟨afterAccsPtr ACC_MEM_LO specs + 8, ixLen⟩,
       afterAccsPtr ACC_MEM_LO specs + 8 + ixLen) cs := by
    unfold VaultOps.VaultTransferAccs.unpack unpack7 Input.parseStrict7
    rw [bind_ok_iff]
    exact ⟨_, cs, bind_step hP7 (bind_step (hNdNat 0 (by decide)) (bind_step (hNdNat 1 (by decide))
      (bind_step (hNdNat 2 (by decide)) (bind_step (hNdNat 3 (by decide))
      (bind_step (hNdNat 4 (by decide)) (bind_step (hNdNat 5 (by decide))
      (bind_step (hNdNat 6 (by decide)) rfl))))))), rfl⟩
  have hTrl : parseStrict7Trail ACC_MEM_LO PErr.aliasedAccounts cs = .ok
      (accPtr ACC_MEM_LO specs 0, accPtr ACC_MEM_LO specs 1, accPtr ACC_MEM_LO specs 2,
       accPtr ACC_MEM_LO specs 3, accPtr ACC_MEM_LO specs 4, accPtr ACC_MEM_LO specs 5,
       accPtr ACC_MEM_LO specs 6, accPtr ACC_MEM_LO specs 7, 0,
       ⟨afterAccsPtr ACC_MEM_LO specs + 8, ixLen⟩,
       afterAccsPtr ACC_MEM_LO specs + 8 + ixLen) cs := by
    unfold parseStrict7Trail Input.numAccounts
    have hGe : decide (UInt64.ofNat specs.length ≥ 7) = true := by
      rw [hLen]
      decide
    have h0 : Input.firstAccount ACC_MEM_LO = accPtr ACC_MEM_LO specs 0 := by
      have hP0 := hv.accPtr_toNat (k := 0) (by omega)
      have hZ0 : accOffsetNat specs 0 = 0 := by
        cases specs
        all_goals rfl
      unfold Input.firstAccount accPtr at hP0 ⊢
      rw [hZ0] at hP0 ⊢
      refine UInt64.toNat_inj.mp ?_
      rw [u64_add_toNat_noWrap (by decide), show (8 : UInt64).toNat = 8 from rfl, hP0]
    have hSub : UInt64.ofNat specs.length - 7 = 0 := by
      rw [hLen]
      rfl
    have hAfter : accPtr ACC_MEM_LO specs 7 = afterAccsPtr ACC_MEM_LO specs := by
      unfold afterAccsPtr
      rw [hLen]
    refine bind_step ((rawLoadU64_ok_iff ..).mpr ⟨hv.numAccsEq.symm, rfl⟩)
      (bind_step (TypedInsWithdrawExists.guard hGe) ?_)
    rw [h0]
    refine bind_step (hv.nextCursor_at (by omega)) (bind_step (hv.nextCursor_at (by omega))
      (bind_step (hv.nextCursor_at (by omega)) (bind_step (hv.nextCursor_at (by omega))
      (bind_step (hv.nextCursor_at (by omega)) (bind_step (hv.nextCursor_at (by omega))
      (bind_step (hv.nextCursor_at (by omega)) ?_))))))
    rw [hSub, hAfter]
    refine bind_step (by
        unfold Input.skipAccounts
        rfl :
      Input.skipAccounts (afterAccsPtr ACC_MEM_LO specs) 0 cs = .ok (afterAccsPtr ACC_MEM_LO specs) cs)
      (bind_step ((rawLoadU64_ok_iff ..).mpr ⟨hv.ixLenEq.symm, rfl⟩)
      (bind_step (hNdNat 0 (by decide)) (bind_step (hNdNat 1 (by decide))
      (bind_step (hNdNat 2 (by decide)) (bind_step (hNdNat 3 (by decide))
      (bind_step (hNdNat 4 (by decide)) (bind_step (hNdNat 5 (by decide))
      (bind_step (hNdNat 6 (by decide)) ?_))))))))
    rw [← hAfter]
    rfl
  exact ⟨hPix, hUnp, hTrl⟩

theorem cpi7_ix_read {calleeId : Pubkey} {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {dex subj auth destTok mint vaultPda tokProg : AccountView}
    {cs : SvmState} {op : UInt8} {amount : UInt64}
    (_wire : CpiInvokeSpec s u call program ix
      [(dex, 1, 0), (subj, 1, 0), (auth, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vaultPda, 1, 0), (tokProg, 0, 0)]
      [dex, subj, auth, destTok, mint, vaultPda, tokProg])
    (hIx9 : (call.inv u).dataLen = 9)
    (hBytes : memReadBytes u.mem (call.inv u).dataPtr 9 = [op] ++ u64ToLeBytes amount)
    (hM : marshalCpiCalleeState calleeId u.mem (call.inv u) = some cs) :
    let cIxPtr := afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) + 8
    cs.readU8 cIxPtr = op ∧ cs.readU64 (cIxPtr + 1) = amount := by
  intro cIxPtr
  obtain ⟨hOp, hAmtB⟩ := u64ToLeBytes_word_of_memReadBytes hBytes
  have hB0 : cs.mem cIxPtr = op := by
    have h := marshalCpiCalleeState_ix_byte hM (off := 0) (by
      rw [hIx9]
      decide)
    have h0 : cs.mem cIxPtr = u.mem (call.inv u).dataPtr := by simpa [u64_add_0] using h
    exact h0.trans hOp
  have hHv := marshalCpiCalleeState_valid_input hM
  have hAfter := hHv.accPtr_toNat (Nat.le_refl _)
  have hTotLe := accOffsetNat_le_total (accs := cpiCalleeAccSpecs u.mem (call.inv u)) (Nat.le_refl _)
  have hNoW := hHv.noWrap
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have h9 : (9 : UInt64).toNat = 9 := rfl
  rw [hIx9, h9] at hNoW
  have hCIxNW : cIxPtr.toNat + 9 < 2 ^ 64 := by
    change (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) + 8).toNat + 9 < 2 ^ 64
    unfold afterAccsPtr
    rw [u64_add_toNat_noWrap (by
      rw [hAfter, h8]
      omega), hAfter, h8]
    omega
  refine ⟨hB0, cpi7_readU64_of_u64Byte cs (cIxPtr + 1) amount fun i hi => ?_⟩
  rw [ptr_add_ofNat_eq (by omega)]
  have hB := marshalCpiCalleeState_ix_byte hM (off := 1 + i) (by
    rw [hIx9]
    omega)
  have hS : (call.inv u).dataPtr + UInt64.ofNat (1 + i) = (call.inv u).dataPtr + 1 + UInt64.ofNat i := by
    have hU0 : (1 : UInt64) + UInt64.ofNat i = UInt64.ofNat (1 + i) := UInt64.toNat_inj.mp (by
      simp [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : 1 + i < 2 ^ 64)])
    rw [← hU0, u64_add_assoc]
  rw [hS] at hB
  exact hB.trans (hAmtB i hi)

theorem cpi7_slot_str_disj {s u : SvmState} {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView} {cs : SvmState} {calleeId : Pubkey}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hWins : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], AccWindow a)
    (hNodup : ([dex, mkt, pool, destTok, mint, vault, tokProg].map (accKey s)).Nodup)
    (hM : marshalCpiCalleeState calleeId u.mem (call.inv u) = some cs)
    (wire : CpiInvokeSpec s u call percProg ix
      [(dex, 1, 0), (mkt, 1, 0), (pool, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vault, 1, 0), (tokProg, 0, 0)]
      [dex, mkt, pool, destTok, mint, vault, tokProg]) :
    let inv := call.inv u
    let specs := cpiCalleeAccSpecs u.mem inv
    ∃ (hSLen : specs.length = 7),
      (inv.infos[0]? = some (expectedCpiInfo s call.infosPtr dex) ∧
       inv.infos[1]? = some (expectedCpiInfo s (call.infosPtr + 56) mkt) ∧
       inv.infos[2]? = some (expectedCpiInfo s (call.infosPtr + 56 + 56) pool) ∧
       inv.infos[3]? = some (expectedCpiInfo s (call.infosPtr + 56 + 56 + 56) destTok) ∧
       inv.infos[4]? = some (expectedCpiInfo s (call.infosPtr + 56 + 56 + 56 + 56) mint) ∧
       inv.infos[5]? = some (expectedCpiInfo s (call.infosPtr + 56 + 56 + 56 + 56 + 56) vault) ∧
       inv.infos[6]? = some (expectedCpiInfo s (call.infosPtr + 56 + 56 + 56 + 56 + 56 + 56) tokProg)) ∧
      (∀ (k : Nat) (hk : k < 7) (len : UInt64),
        88 + len.toNat ≤ (specs[k]'(by
            rw [hSLen]
            exact hk)).stride.toNat →
        inAccMem (accPtr ACC_MEM_LO specs k) (88 + len.toNat)) ∧
      (∀ (k : Nat) (hk : k < 7) (v : AccountView) (len : UInt64),
        [dex, mkt, pool, destTok, mint, vault, tokProg][k]? = some v →
        s.readU64 (v + ABI.accDataLenOffset) = len →
        88 + len.toNat ≤ (specs[k]'(by
            rw [hSLen]
            exact hk)).stride.toNat) ∧
      (∀ {i j : Nat} (hi : i < 7) (hj : j < 7), i ≠ j → ∀ {lenI lenJ : UInt64},
        88 + lenI.toNat ≤ (specs[i]'(by
            rw [hSLen]
            exact hi)).stride.toNat →
        88 + lenJ.toNat ≤ (specs[j]'(by
            rw [hSLen]
            exact hj)).stride.toNat →
        spansDisjoint (accPtr ACC_MEM_LO specs i) (88 + lenI) (accPtr ACC_MEM_LO specs j) (88 + lenJ)) ∧
      (∀ k (hk : k < 7), 88 ≤ (specs[k]'(by
          rw [hSLen]
          exact hk)).stride.toNat) := by
  intro inv specs
  have hv := marshalCpiCalleeState_valid_input hM
  obtain ⟨hRes, hLenI, hSpecs, _, hInfos⟩ := cpi7_resolve_positional wire hHi hWins hNodup
  have hSLen : specs.length = 7 := by
    change (cpiCalleeAccSpecs u.mem inv).length = 7
    rw [cpiCalleeAccSpecs_length hRes, hLenI]
  have hNoW := hv.noWrap
  have hLim : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  refine ⟨hSLen, hInfos ▸ expectedInfos_get, ?_, ?_, ?_, ?_⟩
  · intro k hk len hLe
    have hkS : k < specs.length := hSLen.symm ▸ hk
    have hP := hv.accPtr_toNat (Nat.le_of_lt hkS)
    have hTot := accOffsetNat_add_stride_le_total hkS
    dsimp only [specs, inv] at hP hTot hLe ⊢
    exact ⟨by omega, by omega⟩
  · intro k hk v len hVk hLenV
    have hkS : k < specs.length := hSLen.symm ▸ hk
    have hkI : k < inv.infos.length := hLenI.symm ▸ hk
    have hGe := cpi7_stride_ge88 hM hRes hSpecs hkS
    have hDl := expectedCpiInfosList_getElem_dataLen s call.infosPtr
      [dex, mkt, pool, destTok, mint, vault, tokProg] k (hInfos ▸ hkI)
    obtain ⟨_, hvEq⟩ := List.getElem_of_getElem? hVk
    have hInfEq : (inv.infos[k]'hkI).dataLen = len := by
      have h1 : (inv.infos[k]'hkI).dataLen =
          ((expectedCpiInfosList s call.infosPtr
            [dex, mkt, pool, destTok, mint, vault, tokProg])[k]'(hInfos ▸ hkI)).dataLen :=
        congrArg CpiAccountInfo.dataLen (getElem_eq_of_eq hInfos hkI)
      rw [h1, hDl, hvEq, hLenV]
    rw [hInfEq] at hGe
    dsimp only [specs, inv] at hGe ⊢
    omega
  · intro i j hi hj hne lenI lenJ hLI hLJ
    have hiS : i < specs.length := hSLen.symm ▸ hi
    have hjS : j < specs.length := hSLen.symm ▸ hj
    have hDj := hv.slots_disjoint hiS hjS hne
    have hPi := hv.accPtr_toNat (Nat.le_of_lt hiS)
    have hPj := hv.accPtr_toNat (Nat.le_of_lt hjS)
    have hTi := accOffsetNat_add_stride_le_total hiS
    have hTj := accOffsetNat_add_stride_le_total hjS
    have h88 : (88 : UInt64).toNat = 88 := rfl
    dsimp only [specs, inv] at hPi hPj hTi hTj hLI hLJ hDj ⊢
    have hE1 : (88 + lenI).toNat = 88 + lenI.toNat := u64_add_toNat_noWrap (by omega)
    have hE2 : (88 + lenJ).toNat = 88 + lenJ.toNat := u64_add_toNat_noWrap (by omega)
    unfold spansDisjoint at hDj ⊢
    rw [hE1, hE2]
    rcases hDj with hl | hr
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · intro k hk
    have := cpi7_stride_ge88 hM hRes hSpecs (hSLen.symm ▸ hk)
    dsimp only [specs, inv] at this ⊢
    omega

theorem cpi7_baseline_ok {calleeId : Pubkey} {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {dex subj auth destTok mint vaultPda tokProg : AccountView}
    {cs : SvmState} {subjLen : UInt64}
    (wire : CpiInvokeSpec s u call program ix
      [(dex, 1, 0), (subj, 1, 0), (auth, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vaultPda, 1, 0), (tokProg, 0, 0)]
      [dex, subj, auth, destTok, mint, vaultPda, tokProg])
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (wins : ∀ a ∈ [dex, subj, auth, destTok, mint, vaultPda, tokProg], AccWindow a)
    (nodup : ([dex, subj, auth, destTok, mint, vaultPda, tokProg].map (accKey s)).Nodup)
    (hPriv : cpiPrivilegesValid u.mem (call.inv u) = true)
    (hM : marshalCpiCalleeState calleeId u.mem (call.inv u) = some cs)
    (hDexOwn : accOwner s dex = calleeId) (hSubjOwn : accOwner s subj = calleeId)
    (hDexLen : s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size)
    (hSubjLen : s.readU64 (subj + ABI.accDataLenOffset) = subjLen)
    (hSubjGe : 408 ≤ subjLen.toNat) :
    CoreBaselineOk cs (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 0)
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1) subjLen := by
  have hv := marshalCpiCalleeState_valid_input hM
  obtain ⟨hRes, hLenI, hSpecs, _, _⟩ := cpi7_resolve_positional wire hi wins nodup
  have hBase := marshalCpiCalleeStateWith_baseline hM
  have hFields := marshalCpiCalleeState_fields hM
  obtain ⟨hND, _, hOwns, hLens, hW0, hW1, _, _, _, _, _, _⟩ := cpi7_valid_slot_meta wire hi wins nodup hPriv hM
  have hSLen : (cpiCalleeAccSpecs u.mem (call.inv u)).length = 7 := by
    rw [cpiCalleeAccSpecs_length hRes, hLenI]
  have hNoW := hv.noWrap
  have hSlotData : ∀ k (hk : k < 7),
      STACK_MEM_HI.toNat ≤ (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k).toNat ∧
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k).toNat + 88 +
        (memReadU64 cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k + 80)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k).toNat + 88 +
        (memReadU64 cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k + 80)).toNat ≤
        (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k).toNat +
          ((cpiCalleeAccSpecs u.mem (call.inv u))[k]'(hSLen.symm ▸ hk)).stride.toNat := by
    intro k hk
    have hkS : k < (cpiCalleeAccSpecs u.mem (call.inv u)).length := hSLen.symm ▸ hk
    have hP := hv.accPtr_toNat (Nat.le_of_lt hkS)
    have hTot := accOffsetNat_add_stride_le_total hkS
    have hV := cpi7_slot_valid hv hkS (hND ⟨k, hk⟩).2
    have hRd80 : memReadU64 cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k + 80) =
        ((call.inv u).infos[k]'(hLenI.symm ▸ hk)).dataLen := by
      rw [memReadU64_eq_readU64 cs]
      have h1 := hV.2.2.2.2.2.2
      have hRhs : ((cpiCalleeAccSpecs u.mem (call.inv u))[k]'hkS).dataLen =
          ((call.inv u).infos[k]'(hLenI.symm ▸ hk)).dataLen := by
        simp only [hSpecs, List.getElem_map]
        rfl
      rw [hRhs] at h1
      exact h1
    have hGe := cpi7_stride_ge88 hM hRes hSpecs hkS
    have hLimLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hMPeq : MAX_PERMITTED_DATA_INCREASE.toNat = ABI.maxPermittedDataIncrease.toNat := rfl
    rw [hRd80]
    exact ⟨by omega, by omega, by omega⟩
  have hSlMem (sl : UInt64 × Bool) (hsl : sl ∈ cs.cpiBaselineSlots) :=
    cpi7_baseline_slot_mem hM hSLen (fun k => (hND k).2) hsl
  intro _
  refine ⟨cs.mem, hBase.1, ?_, ?_⟩
  · rw [hFields.2.2.2.1]
    refine cpiDirectDiffValid_refl cs.mem (pubkeyToBytes calleeId) cs.cpiBaselineSlots fun sl hsl => by
      obtain ⟨k, hK7, rfl⟩ := hSlMem sl hsl
      have := (hSlotData k hK7).2.1
      dsimp only
      omega
  · intro sl hsl
    obtain ⟨k, hK7, rfl⟩ := hSlMem sl hsl
    obtain ⟨hLo, hNW, hLeStr⟩ := hSlotData k hK7
    dsimp only
    refine ⟨hLo, by omega, ?_⟩
    have h0D : 224 ≤ ((cpiCalleeAccSpecs u.mem (call.inv u))[0]'(hSLen.symm ▸ (by decide))).stride.toNat := by
      have h0L : memReadU64 cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 0 + 80) = DexOff.size := by
        rw [memReadU64_eq_readU64 cs]
        exact hLens.1.trans hDexLen
      have h0Data := (hSlotData 0 (by decide)).2.2
      rw [h0L] at h0Data
      have : DexOff.size.toNat = 136 := rfl
      omega
    have h1S : 88 + subjLen.toNat ≤
        ((cpiCalleeAccSpecs u.mem (call.inv u))[1]'(hSLen.symm ▸ (by decide))).stride.toNat := by
      have h1L : memReadU64 cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1 + 80) = subjLen := by
        rw [memReadU64_eq_readU64 cs]
        exact hLens.2.1.trans hSubjLen
      have h1Data := (hSlotData 1 (by decide)).2.2
      rw [h1L] at h1Data
      omega
    have hWrOwn : ∀ (j : Nat) (hj : j < 7), (j = 0 ∨ j = 1) →
        cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) j + ABI.accIsWritableOffset) ≠ 0 →
        accOwner cs (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) j) = calleeId →
        (((cpiCalleeAccSpecs u.mem (call.inv u))[j]'(hSLen.symm ▸ hj)).isWritable != 0) = true ∧
        (memReadBytes cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) j + 40) 32 ==
          cs.callerProgramId) = true ∧
        Avoids (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) j + 80) 8
          (coreWriteFoot (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 0)
            (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1)) := fun j hj h01 hWj hOwj => by
      have hV := cpi7_slot_valid hv (hSLen.symm ▸ hj) (hND ⟨j, hj⟩).2
      have hIsWr : (((cpiCalleeAccSpecs u.mem (call.inv u))[j]'(hSLen.symm ▸ hj)).isWritable != 0) = true := by
        change cs.readU8 _ ≠ 0 at hWj
        rw [hV.2.2.1] at hWj
        exact bne_iff_ne.mpr hWj
      have hOwnB : (memReadBytes cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) j + 40) 32 ==
          cs.callerProgramId) = true := by
        rw [hFields.2.2.2.1, memReadBytes_32_eq_pubkeyToBytes]
        change (pubkeyToBytes (accOwner cs _) == _) = true
        rw [hOwj]
        exact beq_self_eq_true _
      have hAv80 : Avoids (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) j + 80) 8
          (coreWriteFoot (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 0)
            (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1)) := by
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have h48 : (48 : UInt64).toNat = 48 := rfl
        have h80 : (80 : UInt64).toNat = 80 := rfl
        have h88 : (88 : UInt64).toNat = 88 := rfl
        have h320 : (320 : UInt64).toNat = 320 := rfl
        have hMpi : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
        have h0NW := (hSlotData 0 (by decide)).2.1
        have h1NW := (hSlotData 1 (by decide)).2.1
        have hJNW := (hSlotData j hj).2.1
        have hD088 := dataPtr_add_toNat (a := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 0)
          (off := 88) (by omega)
        have hD188 := dataPtr_add_toNat (a := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1)
          (off := 88) (by omega)
        have hP80 : (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) j + 80).toNat =
            (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) j).toNat + 80 := u64_add_toNat_noWrap (by omega)
        have hDj01 := hv.slots_disjoint (hSLen.symm ▸ (by decide : 0 < 7))
          (hSLen.symm ▸ (by decide : 1 < 7)) (by decide)
        unfold spansDisjoint at hDj01
        intro x hx hw
        unfold inSpan at hx
        unfold coreWriteFoot inSpan at hw
        rcases h01 with rfl | rfl
        · rcases hw with hw | hw
          · omega
          · rcases hDj01 with hdl | hdr
            all_goals omega
        · rcases hw with hw | hw
          · rcases hDj01 with hdl | hdr
            all_goals omega
          · omega
      exact ⟨hIsWr, hOwnB, hAv80⟩
    rcases (show k = 0 ∨ k = 1 ∨ (k ≠ 0 ∧ k ≠ 1) by omega) with rfl | rfl | ⟨hk0, hk1⟩
    · exact Or.inl (hWrOwn 0 (by decide) (Or.inl rfl) hW0 (hOwns.1.trans hDexOwn))
    · exact Or.inl (hWrOwn 1 (by decide) (Or.inr rfl) hW1 (hOwns.2.1.trans hSubjOwn))
    · right
      have h88 : (88 : UInt64).toNat = 88 := rfl
      have h224 : (224 : UInt64).toNat = 224 := rfl
      have hP1 := hv.accPtr_toNat (k := 1) (by omega)
      have hTot1 := accOffsetNat_add_stride_le_total (by omega : 1 < (cpiCalleeAccSpecs u.mem (call.inv u)).length)
      have hEqS : (88 + subjLen).toNat = 88 + subjLen.toNat := u64_add_toNat_noWrap (by omega)
      have hEqK : (88 + memReadU64 cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k + 80)).toNat =
          88 + (memReadU64 cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k + 80)).toNat :=
        u64_add_toNat_noWrap (by omega)
      have hDj0 := hv.slots_disjoint (hSLen.symm ▸ hK7) (hSLen.symm ▸ (by decide : 0 < 7)) hk0
      have hDj1 := hv.slots_disjoint (hSLen.symm ▸ hK7) (hSLen.symm ▸ (by decide : 1 < 7)) hk1
      unfold spansDisjoint at hDj0 hDj1 ⊢
      rw [hEqS, hEqK]
      refine ⟨?_, ?_⟩
      · rcases hDj0 with hl | hr
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      · rcases hDj1 with hl | hr
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)

private theorem pairwise_ne_of_symm {α : Type} {R : α → α → Prop} (hSymm : ∀ a b, R a b → R b a)
    {l : List α} (hP : l.Pairwise R) :
    ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length), i ≠ j → R (l[i]'hi) (l[j]'hj) := by
  intro i j hi hj hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact (List.pairwise_iff_getElem.mp hP) i j hi hj hlt
  · exact hSymm _ _ ((List.pairwise_iff_getElem.mp hP) j i hj hi hgt)

/-- Core/SPL invariants at caller state `s` required to discharge `CalleeOk` (#82-A Insurance/Buffer). -/
structure CorePoolCpiPremises (kind : UInt8) (s : SvmState)
    (percProg dex mkt pool destTok mint vault tokProg : AccountView) (amount : UInt64) : Prop where
  txAlloc : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC
  mems : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], inAccMem a 88
  nodup : ([dex, mkt, pool, destTok, mint, vault, tokProg].map (accKey s)).Nodup
  lens : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg],
    a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
    s.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN
  slotsDisj : ([dex, mkt, pool, destTok, mint, vault, tokProg]).Pairwise fun a b =>
    a.toNat + 88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat ≤ b.toNat ∨
    b.toNat + 88 + (s.readU64 (b + ABI.accDataLenOffset)).toNat ≤ a.toNat
  dexOwn : accOwner s dex = accKey s percProg
  dexLen : s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size
  dexMagic : s.readU32 (AccountView.dataPtr dex + DexOff.magic) = MAGIC_DEX
  dexMint : accKey s mint = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint)
  dexVault : accKey s vault = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda)
  mktOwn : accOwner s mkt = accKey s percProg
  mktLen : s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size
  mktMagic : s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET
  mktDex : accKey s dex = readPubkey s (AccountView.dataPtr mkt + MktOff.dex)
  authNZ : readPubkey s (AccountView.dataPtr mkt + poolAuthOff kind) ≠ Pubkey.zero
  authEq : accKey s pool = readPubkey s (AccountView.dataPtr mkt + poolAuthOff kind)
  amtPos : amount > 0
  cashGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr mkt + poolCashOff kind)).toNat
  totGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex +
    (if kind == 0 then DexOff.totalInsurance else DexOff.totalBuffer))).toNat
  vBalGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat
  tokId : accKey s tokProg = splTokenProgId
  vaultSz : s.readU64 (vault + ABI.accDataLenOffset) = 165
  mintSz : s.readU64 (mint + ABI.accDataLenOffset) = 82
  destSz : s.readU64 (destTok + ABI.accDataLenOffset) = 165
  vaultOwn : accOwner s vault = splTokenProgId
  mintOwn : accOwner s mint = splTokenProgId
  destOwn : accOwner s destTok = splTokenProgId
  mintInit : s.mem (AccountView.dataPtr mint + 45) = 1
  mintDec : s.mem (AccountView.dataPtr mint + 44) = s.mem (AccountView.dataPtr dex + DexOff.decimals)
  vaultInit : s.mem (AccountView.dataPtr vault + 108) = 1
  destInit : s.mem (AccountView.dataPtr destTok + 108) = 1
  vaultMint : readPubkey s (AccountView.dataPtr vault) = accKey s mint
  destMint : readPubkey s (AccountView.dataPtr destTok) = accKey s mint
  vaultNN : s.readU32 (AccountView.dataPtr vault + 109) = 0
  destNN : s.readU32 (AccountView.dataPtr destTok + 109) = 0
  vaultAuth : readPubkey s (AccountView.dataPtr vault + 32) = accKey s vault
  noDel : s.readU32 (AccountView.dataPtr vault + 72) ≠ 1 ∨
    readPubkey s (AccountView.dataPtr vault + 76) ≠ accKey s vault
  debit : amount.toNat ≤ (splBalance s vault).toNat
  credit : (splBalance s destTok).toNat + amount.toNat < 2 ^ 64
  pda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey s dex) (s.mem (AccountView.dataPtr dex + DexOff.vaultBump)))
    (pubkeyToBytes (accKey s percProg)) = pubkeyToBytes (accKey s vault)
  offCurve : ConcreteIsOffCurvePda (accKey s vault)

private theorem cpi7_pool_hdr_keep {calleeId : Pubkey} {u : SvmState} {inv : CpiInvocation}
    {cs cs' : SvmState} {mCashOff dTotOff : UInt64}
    (hM : marshalCpiCalleeState calleeId u.mem inv = some cs)
    (hSLen : (cpiCalleeAccSpecs u.mem inv).length = 7)
    (hND : ∀ k : Fin 7, ((cpiCalleeAccSpecs u.mem inv)[k.1]'(hSLen.symm ▸ k.2)).isDup = false)
    (hStr88 : ∀ k (hk : k < 7),
      88 ≤ ((cpiCalleeAccSpecs u.mem inv)[k]'(hSLen.symm ▸ hk)).stride.toNat)
    (hL0 : DexOff.size.toNat ≤ ((cpiCalleeAccSpecs u.mem inv)[0]'(hSLen.symm ▸ (by decide))).dataLen.toNat)
    (hL1 : MktOff.size.toNat ≤ ((cpiCalleeAccSpecs u.mem inv)[1]'(hSLen.symm ▸ (by decide))).dataLen.toNat)
    (hL3 : 165 ≤ ((cpiCalleeAccSpecs u.mem inv)[3]'(hSLen.symm ▸ (by decide))).dataLen.toNat)
    (hL5 : 165 ≤ ((cpiCalleeAccSpecs u.mem inv)[5]'(hSLen.symm ▸ (by decide))).dataLen.toNat)
    (hm2 : mCashOff.toNat + 8 ≤ MktOff.size.toNat) (hd2 : dTotOff.toNat + 8 ≤ DexOff.size.toNat)
    (hFr : MemStackOr cs cs' (fun x =>
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 1) + mCashOff) 8 x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 0) + dTotOff) 8 x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 0) + DexOff.vaultBalance) 8 x ∨
      transferBalanceWrites (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 5)
        (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 3) x)) :
    ∀ k, k < 7 →
      let slot := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) k
      cs'.readU64 (slot + ABI.accLamportsOffset) = cs.readU64 (slot + ABI.accLamportsOffset) ∧
      cs'.readU64 (slot + ABI.accDataLenOffset) = cs.readU64 (slot + ABI.accDataLenOffset) ∧
      (∀ m : Nat, m < 32 → cs'.mem (slot + ABI.accOwnerOffset + UInt64.ofNat m) =
        cs.mem (slot + ABI.accOwnerOffset + UInt64.ofNat m)) := by
  let specs := cpiCalleeAccSpecs u.mem inv
  have hv := marshalCpiCalleeState_valid_input hM
  have hNoW := hv.noWrap
  have mkIn : ∀ (a : Nat) (ha : a < 7) {off : UInt64} {x : Ptr},
      off.toNat + 8 ≤ (specs[a]'(hSLen.symm ▸ ha)).dataLen.toNat →
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs a) + off) 8 x →
      LinkedCpiAuto.InNonDupDataSlots ACC_MEM_LO specs x := fun a ha {off x} hFit hx => by
    have haS : a < specs.length := hSLen.symm ▸ ha
    have hP := hv.accPtr_toNat (Nat.le_of_lt haS)
    have hTot := accOffsetNat_add_stride_le_total haS
    have hSl := hv.slotsValid a haS
    unfold ValidAccSlot at hSl
    simp only [hND ⟨a, ha⟩, Bool.false_eq_true, ↓reduceIte] at hSl
    have hStr := LinkedCpiAuto.spec_stride_ge_data (hND ⟨a, ha⟩) hSl.2.2.2.2.2.2.2.2
    have hD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs a) (by
      dsimp only [specs] at hP hTot hStr ⊢
      omega)
    have hOff := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO specs a)) (b := off) (by
      dsimp only [specs] at hP hTot hStr hD hFit ⊢
      omega)
    unfold inSpan at hx
    dsimp only [specs] at hP hTot hStr hD hOff hFit hx ⊢
    exact ⟨a, haS, hND ⟨a, ha⟩, by uomega, by uomega⟩
  obtain ⟨hHdr, -, -, -, -⟩ := LinkedCpiAuto.wallFrame_preserves_serialized_skeleton hv hFr (fun x hw => by
    rcases hw with hw | hw | hw | hw | hw
    · exact mkIn 1 (by decide) (by dsimp only [specs]
                                   omega) hw
    · exact mkIn 0 (by decide) (by dsimp only [specs]
                                   omega) hw
    · exact mkIn 0 (by decide) (by dsimp only [specs]
                                   uomega) hw
    · exact mkIn 5 (by decide) (by dsimp only [specs]
                                   uomega) hw
    · exact mkIn 3 (by decide) (by dsimp only [specs]
                                   uomega) hw)
  intro k hk slot
  have hkS : k < specs.length := hSLen.symm ▸ hk
  have hP := hv.accPtr_toNat (Nat.le_of_lt hkS)
  have hTot := accOffsetNat_add_stride_le_total hkS
  have hSk := hStr88 k hk
  have hByte (base : UInt64) (m : Nat) (hFit : base.toNat + m < 88) :
      cs'.mem (slot + base + UInt64.ofNat m) = cs.mem (slot + base + UInt64.ofNat m) := by
    have hSlotEq : slot.toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat specs k := hP
    rw [ptr_add_ofNat_eq (by
      dsimp only [specs] at hSlotEq hTot ⊢
      omega)]
    exact hHdr k hkS (base.toNat + m) hFit (by omega)
  exact ⟨readU64_eq_of_mem_eq fun m hm => hByte ABI.accLamportsOffset m (by uomega),
    readU64_eq_of_mem_eq fun m hm => hByte ABI.accDataLenOffset m (by uomega),
    fun m hm => hByte ABI.accOwnerOffset m (by
      have : ABI.accOwnerOffset.toNat = 40 := rfl
      omega)⟩

private theorem cpi7_byte_at : ∀ (n : Nat) (_hn : n ≤ 32) {m : Nat} {m1 m2 : UInt64 → UInt8} {p1 p2 : UInt64},
    m < n → memReadBytes m1 p1 n = memReadBytes m2 p2 n →
    m1 (p1 + UInt64.ofNat m) = m2 (p2 + UInt64.ofNat m)
  | 0, _, _, _, _, _, _, hm, _ => absurd hm (Nat.not_lt_zero _)
  | n + 1, _, 0, _, _, p1, p2, _, hEq => by
    simp only [memReadBytes, List.cons.injEq] at hEq
    simpa [UInt64.add_zero] using hEq.1
  | n + 1, hn, m + 1, m1, m2, p1, p2, hm, hEq => by
    simp only [memReadBytes, List.cons.injEq] at hEq
    have ih := cpi7_byte_at n (by omega) (m := m) (p1 := p1 + 1) (p2 := p2 + 1) (by omega) hEq.2
    have hStep : ∀ p : UInt64, p + 1 + UInt64.ofNat m = p + UInt64.ofNat (m + 1) := fun p => by
      rw [UInt64.add_assoc]
      congr 1
      exact UInt64.toNat_inj.mp (by
        simp [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : m < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : m + 1 < 2 ^ 64)]
        omega)
    rw [← hStep p1, ← hStep p2]
    exact ih

theorem cpi7_diff_ok {calleeId : Pubkey} {u : SvmState} {inv : CpiInvocation} {cs cs' : SvmState}
    (hM : marshalCpiCalleeState calleeId u.mem inv = some cs)
    (hRes : resolveCpiInfos u.mem inv = some inv.infos)
    (hLenI : inv.infos.length = 7)
    (hSpecs : cpiCalleeAccSpecs u.mem inv = List.map (cpiCalleeAccSpec u.mem inv) inv.infos)
    (hND : ∀ k : Fin 7, ((cpiCalleeAccSpecs u.mem inv)[k.1]'(by
      rw [cpiCalleeAccSpecs_length hRes, hLenI]
      exact k.2)).isDup = false)
    (hInfoMax : ∀ info ∈ inv.infos, info.dataLen ≤ MAX_ACCOUNT_DATA_LEN)
    (hBs : cs.cpiBaselineMem.isSome = true → cs'.cpiBaselineMem = some cs'.mem)
    (hUnch : ∀ k, k < 7 →
      cs'.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) k + ABI.accDataLenOffset) =
        cs.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) k + ABI.accDataLenOffset)) :
    cpiDirectDiffValid (cs'.cpiBaselineMem.getD cs.mem) cs'.mem
      (pubkeyToBytes calleeId) cs.cpiBaselineSlots = true := by
  have hv := marshalCpiCalleeState_valid_input hM
  have hBase := marshalCpiCalleeStateWith_baseline hM
  have hSLen : (cpiCalleeAccSpecs u.mem inv).length = 7 := by rw [cpiCalleeAccSpecs_length hRes, hLenI]
  rw [hBs (by
    rw [hBase.1]
    rfl)]
  refine cpiDirectDiffValid_refl cs'.mem (pubkeyToBytes calleeId) cs.cpiBaselineSlots fun sl hsl => by
    obtain ⟨k, hK7, rfl⟩ := cpi7_baseline_slot_mem hM hSLen (fun k => hND k) hsl
    dsimp only
    have hkI : k < inv.infos.length := hLenI.symm ▸ hK7
    have hVSp := cpi7_slot_valid hv (hSLen.symm ▸ hK7) (hND ⟨k, hK7⟩)
    have hDL : cs.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) k + ABI.accDataLenOffset) =
        (inv.infos[k]'hkI).dataLen := by
      have h := hVSp.2.2.2.2.2.2
      have hR : ((cpiCalleeAccSpecs u.mem inv)[k]'(hSLen.symm ▸ hK7)).dataLen = (inv.infos[k]'hkI).dataLen := by
        simp only [hSpecs, List.getElem_map]
        rfl
      rw [hR] at h
      exact h
    have hMaxLe := UInt64.le_iff_toNat_le.mp (hInfoMax _ (List.getElem_mem hkI))
    have hMaxNat : MAX_ACCOUNT_DATA_LEN.toNat = 10_485_760 := rfl
    have hMpiNat : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
    rw [memReadU64_eq_readU64 cs', show (80 : UInt64) = ABI.accDataLenOffset from rfl,
      hUnch k hK7, hDL]
    omega

theorem cpi7_unch_adapt {calleeId : Pubkey} {u : SvmState} {inv : CpiInvocation} {cs cs' : SvmState}
    (hM : marshalCpiCalleeState calleeId u.mem inv = some cs)
    (hRes : resolveCpiInfos u.mem inv = some inv.infos)
    (hLenI : inv.infos.length = 7)
    (hSpecs : cpiCalleeAccSpecs u.mem inv = List.map (cpiCalleeAccSpec u.mem inv) inv.infos)
    (hND : ∀ k : Fin 7, ((cpiCalleeAccSpecs u.mem inv)[k.1]'(by
      rw [cpiCalleeAccSpecs_length hRes, hLenI]
      exact k.2)).isDup = false)
    (hUnch : ∀ k, k < 7 →
      let slot := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) k
      cs'.readU64 (slot + ABI.accLamportsOffset) = cs.readU64 (slot + ABI.accLamportsOffset) ∧
      cs'.readU64 (slot + ABI.accDataLenOffset) = cs.readU64 (slot + ABI.accDataLenOffset) ∧
      (∀ m : Nat, m < 32 → cs'.mem (slot + ABI.accOwnerOffset + UInt64.ofNat m) =
        cs.mem (slot + ABI.accOwnerOffset + UInt64.ofNat m))) :
    ∀ i (hi : i < inv.infos.length), cpiMetaAllowsWrite u.mem inv (inv.infos[i]'hi) = true →
      let slot := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) i
      cs'.readU64 (slot + ABI.accLamportsOffset) = memReadU64 u.mem (inv.infos[i]'hi).lamportsPtr ∧
      cs'.readU64 (slot + ABI.accDataLenOffset) = (inv.infos[i]'hi).dataLen ∧
      (∀ m : Nat, m < 32 → cs'.mem (slot + ABI.accOwnerOffset + UInt64.ofNat m) =
        u.mem ((inv.infos[i]'hi).ownerPtr + UInt64.ofNat m)) := by
  intro i hi _
  have hv := marshalCpiCalleeState_valid_input hM
  have hiS : i < (cpiCalleeAccSpecs u.mem inv).length := by
    rw [cpiCalleeAccSpecs_length hRes]
    exact hi
  obtain ⟨u1, u2, u3⟩ := hUnch i (hLenI ▸ hi)
  have hVSp := cpi7_slot_valid hv hiS (hND ⟨i, hLenI ▸ hi⟩)
  have hSpecAt : (cpiCalleeAccSpecs u.mem inv)[i]'hiS = cpiCalleeAccSpec u.mem inv (inv.infos[i]'hi) := by
    simp only [hSpecs, List.getElem_map]
  have hLam : cs.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) i + ABI.accLamportsOffset) =
      memReadU64 u.mem (inv.infos[i]'hi).lamportsPtr := by
    have h := hVSp.2.2.2.2.2.1
    rw [hSpecAt] at h
    exact h
  have hDL : cs.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) i + ABI.accDataLenOffset) =
      (inv.infos[i]'hi).dataLen := by
    have h := hVSp.2.2.2.2.2.2
    rw [hSpecAt] at h
    exact h
  have hOwn : readPubkey cs (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) i + ABI.accOwnerOffset) =
      memReadPubkey u.mem (inv.infos[i]'hi).ownerPtr := by
    have h := hVSp.2.2.2.2.1
    rw [hSpecAt] at h
    exact h
  refine ⟨u1.trans hLam, u2.trans hDL, fun m hm => (u3 m hm).trans ?_⟩
  have hOwBytes : memReadBytes u.mem (inv.infos[i]'hi).ownerPtr 32 =
      memReadBytes cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) i + ABI.accOwnerOffset) 32 := by
    rw [memReadBytes_32_eq_pubkeyToBytes_mem, memReadBytes_32_eq_pubkeyToBytes_mem,
      memReadPubkey_eq_readPubkey cs]
    exact congrArg pubkeyToBytes hOwn.symm
  exact (cpi7_byte_at 32 (by decide) hm hOwBytes).symm

theorem cpi7_callee_succeeds {s u : SvmState} {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView} {fallback : VerifyCpiHandler}
    {cs cs' : SvmState}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hProgMem : inAccMem percProg 88)
    (hHandler : s.cpiHandler = calleeLinkedProgramCpiHandler (accKey s percProg) Core.dispatch fallback)
    (wire : CpiInvokeSpec s u call percProg ix
      [(dex, 1, 0), (mkt, 1, 0), (pool, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vault, 1, 0), (tokProg, 0, 0)]
      [dex, mkt, pool, destTok, mint, vault, tokProg])
    (hPriv : cpiPrivilegesValid u.mem (call.inv u) = true)
    (hM : marshalCpiCalleeState (accKey s percProg) u.mem (call.inv u) = some cs)
    (hDisp : Core.dispatch ACC_MEM_LO cs = .ok () cs')
    (hDiff : cpiDirectDiffValid (cs'.cpiBaselineMem.getD cs.mem) cs'.mem
      (pubkeyToBytes (accKey s percProg)) cs.cpiBaselineSlots = true) :
    s.cpiHandler u.mem (call.inv u) = (0, commitCpiCalleeWritable u.mem (call.inv u) cs') := by
  rw [hHandler]
  exact calleeLinkedCpiHandler_callee_succeeds (accKey s percProg)
    (calleeEntryOfProgram Core.dispatch) fallback u.mem (call.inv u) cs cs'
    (cpi7_isProgInv hHi hProgMem wire) hPriv hM
    ((calleeEntryOfProgram_ok0_iff Core.dispatch cs cs').mpr hDisp) hDiff

theorem cpi7_views_geom {s u : SvmState} {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hMems : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], inAccMem a 88)
    (hLens : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg],
      a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
      s.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN)
    (hSlotsDisj : ([dex, mkt, pool, destTok, mint, vault, tokProg]).Pairwise fun a b =>
      a.toNat + 88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat ≤ b.toNat ∨
      b.toNat + 88 + (s.readU64 (b + ABI.accDataLenOffset)).toNat ≤ a.toNat)
    (wire : CpiInvokeSpec s u call percProg ix
      [(dex, 1, 0), (mkt, 1, 0), (pool, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vault, 1, 0), (tokProg, 0, 0)]
      [dex, mkt, pool, destTok, mint, vault, tokProg])
    (hLenI : (call.inv u).infos.length = 7)
    (hInfos : (call.inv u).infos = expectedCpiInfosList s call.infosPtr
      [dex, mkt, pool, destTok, mint, vault, tokProg]) :
    let views := [dex, mkt, pool, destTok, mint, vault, tokProg]
    (∀ (j : Nat) (hj : j < (call.inv u).infos.length),
      InfoSlotShape ((call.inv u).infos[j]'hj) (views[j]'(by
          change j < 7
          rw [← hLenI]
          exact hj))) ∧
    (∀ (j1 j2 : Nat) (h1 : j1 < (call.inv u).infos.length) (h2 : j2 < (call.inv u).infos.length),
      j1 ≠ j2 →
      ((views[j1]'(by
          change j1 < 7
          rw [← hLenI]
          exact h1)).toNat + 88 + ((call.inv u).infos[j1]'h1).dataLen.toNat ≤
        (views[j2]'(by
            change j2 < 7
            rw [← hLenI]
            exact h2)).toNat ∨
       (views[j2]'(by
           change j2 < 7
           rw [← hLenI]
           exact h2)).toNat + 88 + ((call.inv u).infos[j2]'h2).dataLen.toNat ≤
        (views[j1]'(by
            change j1 < 7
            rw [← hLenI]
            exact h1)).toNat) ∧
      (((call.inv u).infos[j1]'h1).infoPtr.toNat + 24 ≤ ((call.inv u).infos[j2]'h2).infoPtr.toNat ∨
       ((call.inv u).infos[j2]'h2).infoPtr.toNat + 24 ≤ ((call.inv u).infos[j1]'h1).infoPtr.toNat)) ∧
    (∀ i (hi : i < (call.inv u).infos.length),
      ((call.inv u).infos[i]'hi).dataLen = memReadU64 u.mem (((call.inv u).infos[i]'hi).lamportsPtr + 8) ∧
      ((call.inv u).infos[i]'hi).dataLen ≤ MAX_ACCOUNT_DATA_LEN) := by
  intro views
  have hGeom := CpiCommitAuto.CpiSlotsGeom.of_expected (s := s) (p := call.infosPtr) (views := views)
    wire.infosEnd hMems (fun a ha => Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hLens a ha).1)
    (fun j1 j2 h1 h2 hne => pairwise_ne_of_symm (fun _ _ h => h.symm) hSlotsDisj h1 h2 hne)
  have hLt7 : ∀ {k : Nat}, k < (call.inv u).infos.length → k < views.length := fun {k} hk =>
    show k < 7 from hLenI ▸ hk
  have hDlEq : ∀ (k : Nat) (hk : k < (call.inv u).infos.length),
      ((call.inv u).infos[k]'hk).dataLen =
        s.readU64 ((views[k]'(hLt7 hk)) + ABI.accDataLenOffset) := fun k hk => by
    rw [getElem_eq_of_eq hInfos hk]
    exact expectedCpiInfosList_getElem_dataLen s call.infosPtr views k (hInfos ▸ hk)
  have hSh : ∀ (j : Nat) (hj : j < (call.inv u).infos.length),
      InfoSlotShape ((call.inv u).infos[j]'hj) (views[j]'(hLt7 hj)) := fun j hj => by
    rw [getElem_eq_of_eq hInfos hj]
    exact InfoSlotShape.ofAuto (hGeom.shape j (hInfos ▸ hj))
  refine ⟨hSh, fun j1 j2 h1 h2 hne => ?_, fun i hi => ?_⟩
  · have hD := hGeom.disjoint j1 j2 (hInfos ▸ h1) (hInfos ▸ h2) hne
    rw [getElem_eq_of_eq hInfos h1, getElem_eq_of_eq hInfos h2]
    exact hD
  · have hIn : views[i]'(hLt7 hi) ∈ views := List.getElem_mem _
    have hVi := hMems _ hIn
    have hV1 := hVi.1
    have hV2 := hVi.2
    obtain ⟨_, _, hPtr80, _, _⟩ := (hSh i hi).toAuto.ptrs
    have hEq80 : ((call.inv u).infos[i]'hi).lamportsPtr + 8 =
        (views[i]'(hLt7 hi)) + ABI.accDataLenOffset := UInt64.toNat_inj.mp (by
      have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
      rw [hPtr80, u64_add_toNat_noWrap (by omega), h80])
    have hMem80 : memReadU64 u.mem (((call.inv u).infos[i]'hi).lamportsPtr + 8) =
        s.readU64 ((views[i]'(hLt7 hi)) + ABI.accDataLenOffset) := by
      rw [hEq80, memReadU64_eq_readU64 u]
      have h80NW := u64_add_toNat_noWrap (a := views[i]'(hLt7 hi)) (b := ABI.accDataLenOffset) (by uomega)
      exact cpi7_above_u64 wire hHi (by uomega) (by uomega)
    rw [hDlEq i hi, hMem80]
    exact ⟨rfl, (hLens _ hIn).2⟩

private theorem cpi7_agave_commit_tail {s u : SvmState} {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView}
    {fallback : VerifyCpiHandler}
    {cs cs' : SvmState}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hProgMem : inAccMem percProg 88)
    (hHandler : s.cpiHandler = calleeLinkedProgramCpiHandler (accKey s percProg) Core.dispatch fallback)
    (hTxAlloc : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (hMems : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], inAccMem a 88)
    (hNodup : ([dex, mkt, pool, destTok, mint, vault, tokProg].map (accKey s)).Nodup)
    (hLens : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg],
      a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
      s.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN)
    (hSlotsDisj : ([dex, mkt, pool, destTok, mint, vault, tokProg]).Pairwise fun a b =>
      a.toNat + 88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat ≤ b.toNat ∨
      b.toNat + 88 + (s.readU64 (b + ABI.accDataLenOffset)).toNat ≤ a.toNat)
    (wire : CpiInvokeSpec s u call percProg ix
      [(dex, 1, 0), (mkt, 1, 0), (pool, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vault, 1, 0), (tokProg, 0, 0)]
      [dex, mkt, pool, destTok, mint, vault, tokProg])
    (hPriv : cpiPrivilegesValid u.mem (call.inv u) = true)
    (hM : marshalCpiCalleeState (accKey s percProg) u.mem (call.inv u) = some cs)
    (hDisp : Core.dispatch ACC_MEM_LO cs = .ok () cs')
    (hBs : cs.cpiBaselineMem.isSome = true → cs'.cpiBaselineMem = some cs'.mem)
    (hUnch : ∀ k, k < 7 →
      let slot := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k
      cs'.readU64 (slot + ABI.accLamportsOffset) = cs.readU64 (slot + ABI.accLamportsOffset) ∧
      cs'.readU64 (slot + ABI.accDataLenOffset) = cs.readU64 (slot + ABI.accDataLenOffset) ∧
      (∀ m : Nat, m < 32 → cs'.mem (slot + ABI.accOwnerOffset + UInt64.ofNat m) =
        cs.mem (slot + ABI.accOwnerOffset + UInt64.ofNat m))) :
    ∃ prop, cpiDataLensValid u.mem prop (call.inv u) (call.inv u).infos = true ∧
      s.cpiHandler u.mem (call.inv u) = (0, prop) ∧
      (cpiModeOf u (call.inv u) == .committed → cpiCommittedWritebackOk u.mem prop (call.inv u) = true) ∧
      s.txDataAllocated ≤ s.txDataAllocated + cpiTotalDataIncrease u.mem prop (call.inv u) (call.inv u).infos ∧
      s.txDataAllocated + cpiTotalDataIncrease u.mem prop (call.inv u) (call.inv u).infos ≤ MAX_TX_DATA_ALLOC := by
  have hWins : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], AccWindow a := fun a ha =>
    AccWindow.of_inAccMem88 (hMems a ha)
  obtain ⟨hRes, hLenI, hSpecs, hNdI, hInfos⟩ := cpi7_resolve_positional wire hHi hWins hNodup
  obtain ⟨hND, _, _, _, _, _, _, _, _, _, _, _⟩ := cpi7_valid_slot_meta wire hHi hWins hNodup hPriv hM
  have hInfoMax : ∀ info ∈ (call.inv u).infos, info.dataLen ≤ MAX_ACCOUNT_DATA_LEN := fun info hMem => by
    obtain ⟨a, ha, hEq⟩ := expectedCpiInfosList_mem_dataLen (hInfos ▸ hMem)
    exact hEq ▸ (hLens a ha).2
  have hDiff := cpi7_diff_ok hM hRes hLenI hSpecs (fun k => (hND k).2) hInfoMax hBs fun k hk => (hUnch k hk).2.1
  have hCalOk := cpi7_callee_succeeds hHi hProgMem hHandler wire hPriv hM hDisp hDiff
  obtain ⟨hSh, hDisjViews, hOrigLen⟩ := cpi7_views_geom hHi hMems hLens hSlotsDisj wire hLenI hInfos
  obtain ⟨hDataLens, hWbOk, hZeroInc⟩ := agave_commit_checks_ok
    (views := [dex, mkt, pool, destTok, mint, vault, tokProg]) hM hRes rfl hLenI hNdI hSh hDisjViews hOrigLen
    (cpi7_unch_adapt hM hRes hLenI hSpecs (fun k => (hND k).2) hUnch)
  refine ⟨commitCpiCalleeWritable u.mem (call.inv u) cs', hDataLens, hCalOk, fun _ => hWbOk, ?_, ?_⟩
  · rw [hZeroInc, UInt64.add_zero]
    exact UInt64.le_refl _
  · rw [hZeroInc, UInt64.add_zero]
    exact hTxAlloc

private theorem cpi7_pool_slot_reads {kind : UInt8} {s u : SvmState}
    {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView} {amount : UInt64} {cs : SvmState}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (P : CorePoolCpiPremises kind s percProg dex mkt pool destTok mint vault tokProg amount)
    (wire : CpiInvokeSpec s u call percProg ix
      [(dex, 1, 0), (mkt, 1, 0), (pool, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vault, 1, 0), (tokProg, 0, 0)]
      [dex, mkt, pool, destTok, mint, vault, tokProg])
    (hM : marshalCpiCalleeState (accKey s percProg) u.mem (call.inv u) = some cs)
    (k : Nat) (hk : k < 7) {v : AccountView} {pInfo len : Ptr}
    (hVk : [dex, mkt, pool, destTok, mint, vault, tokProg][k]? = some v)
    (hIk : (call.inv u).infos[k]? = some (expectedCpiInfo s pInfo v))
    (hLen : s.readU64 (v + ABI.accDataLenOffset) = len) :
    let ck := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k
    (∀ (off : UInt64), off.toNat + 1 ≤ len.toNat →
      cs.mem (AccountView.dataPtr ck + off) = s.mem (AccountView.dataPtr v + off)) ∧
    (∀ (off : UInt64), off.toNat + 4 ≤ len.toNat →
      cs.readU32 (AccountView.dataPtr ck + off) = s.readU32 (AccountView.dataPtr v + off)) ∧
    (∀ (off : UInt64), off.toNat + 8 ≤ len.toNat →
      cs.readU64 (AccountView.dataPtr ck + off) = s.readU64 (AccountView.dataPtr v + off)) ∧
    (∀ (off : UInt64), off.toNat + 32 ≤ len.toNat →
      readPubkey cs (AccountView.dataPtr ck + off) = readPubkey s (AccountView.dataPtr v + off)) := by
  have hNW := (P.lens v (List.mem_of_getElem? hVk)).1
  rw [hLen] at hNW
  exact ⟨
    fun off hF => cpi7_data_byte wire hHi P.mems P.nodup hM k hk hVk hIk (hLen.symm ▸ hF) (by omega),
    fun off hF => cpi7_readU32_data wire hHi P.mems P.nodup hM k hk hVk hIk (hLen.symm ▸ hF) (by omega),
    fun off hF => cpi7_readU64_data wire hHi P.mems P.nodup hM k hk hVk hIk (hLen.symm ▸ hF) (by omega),
    fun off hF => cpi7_readPubkey_data wire hHi P.mems P.nodup hM k hk hVk hIk (hLen.symm ▸ hF) (by omega)⟩

private theorem cpi7_pool_spl_facts {kind : UInt8} {s u : SvmState}
    {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView} {amount : UInt64} {cs : SvmState}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (P : CorePoolCpiPremises kind s percProg dex mkt pool destTok mint vault tokProg amount)
    (hInvTx : (call.inv u).txDataAllocated = s.txDataAllocated)
    (wire : CpiInvokeSpec s u call percProg ix
      [(dex, 1, 0), (mkt, 1, 0), (pool, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vault, 1, 0), (tokProg, 0, 0)]
      [dex, mkt, pool, destTok, mint, vault, tokProg])
    (hPriv : cpiPrivilegesValid u.mem (call.inv u) = true)
    (hM : marshalCpiCalleeState (accKey s percProg) u.mem (call.inv u) = some cs) :
    let specs := cpiCalleeAccSpecs u.mem (call.inv u)
    CoreSplFacts cs (accPtr ACC_MEM_LO specs 0) (accPtr ACC_MEM_LO specs 6)
      (accPtr ACC_MEM_LO specs 5) (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 3) amount := by
  intro specs
  have hWins : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], AccWindow a := fun a ha =>
    AccWindow.of_inAccMem88 (P.mems a ha)
  obtain ⟨hSLen, hIAll, hSlotSpan, hSlotStr, hDisjSlot, hStr88⟩ :=
    cpi7_slot_str_disj hHi hWins P.nodup hM wire
  obtain ⟨hND, hKeys, hOwns, hLens, _, _, _, _, _, hCW3, hCW5, hSlotCaller⟩ :=
    cpi7_valid_slot_meta wire hHi hWins P.nodup hPriv hM
  have hFields := marshalCpiCalleeState_fields hM
  let c3 := accPtr ACC_MEM_LO specs 3
  let c5 := accPtr ACC_MEM_LO specs 5
  have hS0 := hSlotStr 0 (by decide) dex DexOff.size rfl P.dexLen
  have hS3 := hSlotStr 3 (by decide) destTok 165 rfl P.destSz
  have hS4 := hSlotStr 4 (by decide) mint 82 rfl P.mintSz
  have hS5 := hSlotStr 5 (by decide) vault 165 rfl P.vaultSz
  have hSp3 : inAccMem c3 253 := hSlotSpan 3 (by decide) 165 hS3
  have hSp5 : inAccMem c5 253 := hSlotSpan 5 (by decide) 165 hS5
  have hDjBal : spansDisjoint (AccountView.dataPtr c5 + 64) 8 (AccountView.dataPtr c3 + 64) 8 := by
    have h64 : (64 : UInt64).toNat = 64 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hV64 := dataPtr_add_toNat (a := c5) (off := 64) (by
      have := hSp5.2
      omega)
    have hD64 := dataPtr_add_toNat (a := c3) (off := 64) (by
      have := hSp3.2
      omega)
    have hDj53 := hDisjSlot (by decide : 5 < 7) (by decide : 3 < 7) (by decide) hS5 hS3
    unfold spansDisjoint at hDj53 ⊢
    have h253 : (88 + (165 : UInt64)).toNat = 253 := rfl
    rw [h253] at hDj53
    dsimp only [c5, c3, specs] at hV64 hD64 ⊢
    rw [hV64, hD64, h8]
    rcases hDj53 with hl | hr
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hNodupS := P.nodup
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hNodupS
  obtain ⟨dx8, _, _, dxPk⟩ := cpi7_pool_slot_reads hHi P wire hM 0 (by decide) rfl hIAll.1 P.dexLen
  obtain ⟨dt8, dt32, dt64, dtPk⟩ := cpi7_pool_slot_reads hHi P wire hM 3 (by decide) rfl hIAll.2.2.2.1 P.destSz
  obtain ⟨mt8, _, _, _⟩ := cpi7_pool_slot_reads hHi P wire hM 4 (by decide) rfl hIAll.2.2.2.2.1 P.mintSz
  obtain ⟨vl8, vl32, vl64, vlPk⟩ := cpi7_pool_slot_reads hHi P wire hM 5 (by decide) rfl hIAll.2.2.2.2.2.1 P.vaultSz
  have hVM := vlPk 0 (by decide)
  have hDMt := dtPk 0 (by decide)
  rw [UInt64.add_zero, UInt64.add_zero] at hVM hDMt
  exact
    { handler := hFields.2.2.2.2.2
      budget := by
        rw [hFields.2.2.2.2.1, hInvTx]
        exact P.txAlloc
      directMode := by
        have : cs.linkedCalleeProgs = [] := by
          unfold marshalCpiCalleeState marshalCpiCalleeStateWith at hM
          split at hM
          · cases hM
            rfl
          · cases hM
        rw [this]
        decide
      callerLen := by
        rw [hFields.2.2.2.1]
        simp [pubkeyToBytes, u64ToLeBytes]
      dexSpan := hSlotSpan 0 (by decide) DexOff.size hS0
      tokSpan := hSlotSpan 6 (by decide) 0 (hStr88 6 (by decide))
      vaultSpan := hSp5, mintSpan := hSlotSpan 4 (by decide) 82 hS4, destSpan := hSp3
      disjDV := hDisjSlot (by decide) (by decide) (by decide) hS0 hS5
      disjDM := hDisjSlot (by decide) (by decide) (by decide) hS0 hS4
      disjDD := hDisjSlot (by decide) (by decide) (by decide) hS0 hS3
      disjDT := hDisjSlot (by decide) (by decide) (by decide) hS0
        (show 88 + (0 : UInt64).toNat ≤ _ from hStr88 6 (by decide))
      disjVD := hDisjSlot (by decide) (by decide) (by decide) hS5 hS3
      disjVM := hDisjSlot (by decide) (by decide) (by decide) hS5 hS4
      disjDMt := hDisjSlot (by decide) (by decide) (by decide) hS3 hS4
      disjBal := hDjBal
      tokNonDup := (hND 6).1, mintNonDup := (hND 4).1, vaultNonDup := (hND 5).1
      tokKey := hKeys.2.2.2.2.2.2.trans P.tokId
      dexMint := (hKeys.2.2.2.2.1.trans P.dexMint).trans (dxPk DexOff.quoteMint (by decide)).symm
      dexVault := (hKeys.2.2.2.2.2.1.trans P.dexVault).trans (dxPk DexOff.vaultPda (by decide)).symm
      destNeVault := fun he => hNodupS.2.2.2.1.2.1 ((hKeys.2.2.2.1.symm.trans he).trans hKeys.2.2.2.2.2.1)
      mintNeDest := fun he => hNodupS.2.2.2.1.1 ((hKeys.2.2.2.2.1.symm.trans he).trans hKeys.2.2.2.1).symm
      vaultNeMint := fun he => hNodupS.2.2.2.2.1.1 ((hKeys.2.2.2.2.2.1.symm.trans he).trans hKeys.2.2.2.2.1).symm
      vaultOwn := hOwns.2.2.2.2.trans P.vaultOwn
      mintOwn := hOwns.2.2.2.1.trans P.mintOwn
      destOwn := hOwns.2.2.1.trans P.destOwn
      vaultSz := hLens.2.2.2.2.trans P.vaultSz
      mintSz := hLens.2.2.2.1.trans P.mintSz
      destSz := hLens.2.2.1.trans P.destSz
      vaultWritable := hCW5, destWritable := hCW3
      mintInit := (mt8 45 (by decide)).trans P.mintInit
      mintDec := (mt8 44 (by decide)).trans (P.mintDec.trans (dx8 DexOff.decimals (by decide)).symm)
      vaultInit := (vl8 108 (by decide)).trans P.vaultInit
      destInit := (dt8 108 (by decide)).trans P.destInit
      vaultMint := hVM.trans (P.vaultMint.trans hKeys.2.2.2.2.1.symm)
      destMint := hDMt.trans (P.destMint.trans hKeys.2.2.2.2.1.symm)
      vaultNN := (vl32 109 (by decide)).trans P.vaultNN
      destNN := (dt32 109 (by decide)).trans P.destNN
      vaultAuth := (vlPk 32 (by decide)).trans (P.vaultAuth.trans hKeys.2.2.2.2.2.1.symm)
      noDel := by
        rw [vl32 72 (by decide), vlPk 76 (by decide), hKeys.2.2.2.2.2.1]
        exact P.noDel
      debit := by
        change amount.toNat ≤ (cs.readU64 (AccountView.dataPtr c5 + SPL_TOKEN_AMOUNT_OFF)).toNat
        rw [vl64 SPL_TOKEN_AMOUNT_OFF (by decide)]
        exact P.debit
      credit := by
        change (cs.readU64 (AccountView.dataPtr c3 + SPL_TOKEN_AMOUNT_OFF)).toNat + amount.toNat < 2 ^ 64
        rw [dt64 SPL_TOKEN_AMOUNT_OFF (by decide)]
        exact P.credit
      slots := fun a ha => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
        rcases ha with rfl | rfl | rfl
        · exact hSlotCaller ⟨5, by decide⟩
        · exact hSlotCaller ⟨4, by decide⟩
        · exact hSlotCaller ⟨3, by decide⟩
      pda := by
        rw [hFields.2.2.2.1, hKeys.1, hKeys.2.2.2.2.2.1, dx8 DexOff.vaultBump (by decide)]
        exact P.pda
      offCurve := hKeys.2.2.2.2.2.1.symm ▸ P.offCurve }

private theorem cpi7_pool_dispatch {kind : UInt8} {s u : SvmState}
    {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView} {amount : UInt64} {cs : SvmState}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (P : CorePoolCpiPremises kind s percProg dex mkt pool destTok mint vault tokProg amount)
    (hIxLen : ix.len = 9)
    (wire : CpiInvokeSpec s u call percProg ix
      [(dex, 1, 0), (mkt, 1, 0), (pool, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vault, 1, 0), (tokProg, 0, 0)]
      [dex, mkt, pool, destTok, mint, vault, tokProg])
    (hBytes : memReadBytes u.mem (call.inv u).dataPtr 9 = [poolWithdrawOp kind] ++ u64ToLeBytes amount)
    (hPriv : cpiPrivilegesValid u.mem (call.inv u) = true)
    (hM : marshalCpiCalleeState (accKey s percProg) u.mem (call.inv u) = some cs)
    (hSpl : CoreSplFacts cs
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 0)
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 6)
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 5)
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 4)
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 3) amount) :
    ∃ cs', Core.dispatch ACC_MEM_LO cs = .ok () cs' ∧
      (cs.cpiBaselineMem.isSome = true → cs'.cpiBaselineMem = some cs'.mem) ∧
      (∀ k, k < 7 →
        let slot := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k
        cs'.readU64 (slot + ABI.accLamportsOffset) = cs.readU64 (slot + ABI.accLamportsOffset) ∧
        cs'.readU64 (slot + ABI.accDataLenOffset) = cs.readU64 (slot + ABI.accDataLenOffset) ∧
        (∀ m : Nat, m < 32 → cs'.mem (slot + ABI.accOwnerOffset + UInt64.ofNat m) =
          cs.mem (slot + ABI.accOwnerOffset + UInt64.ofNat m))) := by
  let inv := call.inv u
  let specs := cpiCalleeAccSpecs u.mem inv
  have hWins : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], AccWindow a := fun a ha =>
    AccWindow.of_inAccMem88 (P.mems a ha)
  have hv := marshalCpiCalleeState_valid_input hM
  obtain ⟨hSLen, hIAll, hSlotSpan, hSlotStr, hDisjSlot, hStr88⟩ :=
    cpi7_slot_str_disj hHi hWins P.nodup hM wire
  obtain ⟨hND, hKeys, hOwns, hLens, hW0, hW1, hW3, hW5, hSg2, _, _, _⟩ :=
    cpi7_valid_slot_meta wire hHi hWins P.nodup hPriv hM
  obtain ⟨hPix, hUnp, _⟩ := valid7_parse_and_unpack hv hSLen (fun k => (hND k).2)
  have hInvLen : (call.inv u).dataLen = 9 := wire.dataLen.trans hIxLen
  rw [hInvLen] at hPix hUnp
  obtain ⟨hOp, hAmt⟩ := cpi7_ix_read wire hInvLen hBytes hM
  have hFields := marshalCpiCalleeState_fields hM
  obtain ⟨_, dx32, dx64, dxPk⟩ := cpi7_pool_slot_reads hHi P wire hM 0 (by decide) rfl hIAll.1 P.dexLen
  obtain ⟨_, mk32, mk64, mkPk⟩ := cpi7_pool_slot_reads hHi P wire hM 1 (by decide) rfl hIAll.2.1 P.mktLen
  have hPidEq : readPubkey cs (afterAccsPtr ACC_MEM_LO specs + 8 + 9) = accKey s percProg := by
    have h := marshalCpiCalleeState_progId hM
    rwa [wire.dataLen, hIxLen] at h
  have hS0 := hSlotStr 0 (by decide) dex DexOff.size rfl P.dexLen
  have hS1 := hSlotStr 1 (by decide) mkt MktOff.size rfl P.mktLen
  have hS3 := hSlotStr 3 (by decide) destTok 165 rfl P.destSz
  have hS4 := hSlotStr 4 (by decide) mint 82 rfl P.mintSz
  have hS5 := hSlotStr 5 (by decide) vault 165 rfl P.vaultSz
  have hMkHyps : ∀ {mAuthOff mCashOff dTotOff : UInt64},
      mAuthOff = poolAuthOff kind → mCashOff = poolCashOff kind →
      dTotOff = (if kind == 0 then DexOff.totalInsurance else DexOff.totalBuffer) →
      CorePoolWithdrawHyps cs ACC_MEM_LO (accPtr ACC_MEM_LO specs 0) (accPtr ACC_MEM_LO specs 1)
        (accPtr ACC_MEM_LO specs 2) (accPtr ACC_MEM_LO specs 3) (accPtr ACC_MEM_LO specs 4)
        (accPtr ACC_MEM_LO specs 5) (accPtr ACC_MEM_LO specs 6)
        ⟨afterAccsPtr ACC_MEM_LO specs + 8, 9⟩ (afterAccsPtr ACC_MEM_LO specs + 8 + 9)
        mAuthOff mCashOff dTotOff amount := by
    intro mAuthOff mCashOff dTotOff hAO hCO hTO
    subst hAO hCO hTO
    have hAFit : (poolAuthOff kind).toNat + 32 ≤ MktOff.size.toNat := by
      unfold poolAuthOff
      split
      all_goals decide
    have hCFit : (poolCashOff kind).toNat + 8 ≤ MktOff.size.toNat := by
      unfold poolCashOff
      split
      all_goals decide
    have hTFit : (if kind == 0 then DexOff.totalInsurance else DexOff.totalBuffer).toNat + 8 ≤ DexOff.size.toNat := by
      split
      all_goals decide
    exact
      { spl := hSpl, unpack := hUnp
        mktSpan := hSlotSpan 1 (by decide) MktOff.size hS1
        disjDM := hDisjSlot (by decide) (by decide) (by decide) hS0 hS1
        disjMV := hDisjSlot (by decide) (by decide) (by decide) hS1 hS5
        disjMM := hDisjSlot (by decide) (by decide) (by decide) hS1 hS4
        disjMD := hDisjSlot (by decide) (by decide) (by decide) hS1 hS3
        disjMT := hDisjSlot (by decide) (by decide) (by decide) hS1
          (show 88 + (0 : UInt64).toNat ≤ _ from hStr88 6 (by decide))
        ixLen := UInt64.le_refl 9, amtLoad := hAmt, amtPos := P.amtPos
        authSig := hSg2, dexWr := hW0, mktWr := hW1, destWr := hW3, vaultWr := hW5
        dexOwn := (hOwns.1.trans P.dexOwn).trans hPidEq.symm
        dexLen := hLens.1.trans P.dexLen
        dexMagic := (dx32 DexOff.magic (by decide)).trans P.dexMagic
        mktOwn := (hOwns.2.1.trans P.mktOwn).trans hPidEq.symm
        mktLen := hLens.2.1.trans P.mktLen
        mktMagic := (mk32 MktOff.magic (by decide)).trans P.mktMagic
        mktDex := (hKeys.1.trans P.mktDex).trans (mkPk MktOff.dex (by decide)).symm
        authNZ := (mkPk (poolAuthOff kind) hAFit).symm ▸ P.authNZ
        authEq := (hKeys.2.2.1.trans P.authEq).trans (mkPk (poolAuthOff kind) hAFit).symm
        tokND := (hND 6).1, mintND := (hND 4).1, vaultND := (hND 5).1
        tokId := hKeys.2.2.2.2.2.2.trans P.tokId
        dexMint := (hKeys.2.2.2.2.1.trans P.dexMint).trans (dxPk DexOff.quoteMint (by decide)).symm
        dexVault := (hKeys.2.2.2.2.2.1.trans P.dexVault).trans (dxPk DexOff.vaultPda (by decide)).symm
        destNeVault := hSpl.destNeVault
        cashGe := (mk64 (poolCashOff kind) hCFit).symm ▸ P.cashGe
        totGe := (dx64 _ hTFit).symm ▸ P.totGe
        vBalGe := (dx64 DexOff.vaultBalance (by decide)).symm ▸ P.vBalGe
        room := ⟨hFields.2.2.1.symm ▸ (by decide : 449 ≤ STACK_MEM_HI.toNat),
          hFields.2.2.1.symm ▸ Nat.le_refl _⟩
        baseOk := cpi7_baseline_ok wire hHi hWins P.nodup hPriv hM P.dexOwn P.mktOwn P.dexLen P.mktLen (by decide) }
  have hL0 : DexOff.size.toNat ≤ (specs[0]'(hSLen.symm ▸ (by decide))).dataLen.toNat :=
    ((cpi7_slot_valid hv (hSLen.symm ▸ (by decide)) (hND 0).2).2.2.2.2.2.2.symm.trans (hLens.1.trans P.dexLen)) ▸
      Nat.le_refl _
  have hL1 : MktOff.size.toNat ≤ (specs[1]'(hSLen.symm ▸ (by decide))).dataLen.toNat :=
    ((cpi7_slot_valid hv (hSLen.symm ▸ (by decide)) (hND 1).2).2.2.2.2.2.2.symm.trans (hLens.2.1.trans P.mktLen)) ▸
      Nat.le_refl _
  have hL3 : 165 ≤ (specs[3]'(hSLen.symm ▸ (by decide))).dataLen.toNat :=
    ((cpi7_slot_valid hv (hSLen.symm ▸ (by decide)) (hND 3).2).2.2.2.2.2.2.symm.trans (hLens.2.2.1.trans P.destSz)) ▸
      (by decide)
  have hL5 : 165 ≤ (specs[5]'(hSLen.symm ▸ (by decide))).dataLen.toNat :=
    ((cpi7_slot_valid hv (hSLen.symm ▸ (by decide)) (hND 5).2).2.2.2.2.2.2.symm.trans
      (hLens.2.2.2.2.trans P.vaultSz)) ▸ (by decide)
  by_cases hk0 : kind = 0
  · subst hk0
    obtain ⟨cs', hRun, _, _, _, _, _, hFr, hBs⟩ :=
      core_dispatch_withdrawInsurance hPix hOp (hMkHyps rfl rfl rfl)
    exact ⟨cs', hRun, hBs, cpi7_pool_hdr_keep hM hSLen (fun k => (hND k).2) hStr88
      hL0 hL1 hL3 hL5 (by decide) (by decide) hFr⟩
  · have hKB : (kind == 0) = false := beq_false_of_ne hk0
    have hOp2 : cs.readU8 (afterAccsPtr ACC_MEM_LO specs + 8) = IxOp.withdrawBuffer := by
      simpa [poolWithdrawOp, hKB] using hOp
    obtain ⟨cs', hRun, _, _, _, _, _, hFr, hBs⟩ := core_dispatch_withdrawBuffer hPix hOp2
      (hMkHyps (by simp [poolAuthOff, hKB]) (by simp [poolCashOff, hKB]) (by simp [hKB]))
    exact ⟨cs', hRun, hBs, cpi7_pool_hdr_keep hM hSLen (fun k => (hND k).2) hStr88
      hL0 hL1 hL3 hL5 (by decide) (by decide) hFr⟩

private theorem core_discharges_CalleeOk_gen {kind : UInt8} {s u : SvmState}
    {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView} {amount : UInt64}
    {fallback : VerifyCpiHandler}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hProgMem : inAccMem percProg 88)
    (hHandler : s.cpiHandler = calleeLinkedProgramCpiHandler (accKey s percProg) Core.dispatch fallback)
    (P : CorePoolCpiPremises kind s percProg dex mkt pool destTok mint vault tokProg amount)
    (hInvTx : (call.inv u).txDataAllocated = s.txDataAllocated)
    (hIxLen : ix.len = 9)
    (wire : CpiInvokeSpec s u call percProg ix
      [(dex, 1, 0), (mkt, 1, 0), (pool, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vault, 1, 0), (tokProg, 0, 0)]
      [dex, mkt, pool, destTok, mint, vault, tokProg])
    (hBytes : memReadBytes u.mem (call.inv u).dataPtr 9 = [poolWithdrawOp kind] ++ u64ToLeBytes amount)
    (hPriv : cpiPrivilegesValid u.mem (call.inv u) = true) :
    ∃ prop, cpiDataLensValid u.mem prop (call.inv u) (call.inv u).infos = true ∧
      s.cpiHandler u.mem (call.inv u) = (0, prop) ∧
      (cpiModeOf u (call.inv u) == .committed → cpiCommittedWritebackOk u.mem prop (call.inv u) = true) ∧
      s.txDataAllocated ≤ s.txDataAllocated + cpiTotalDataIncrease u.mem prop (call.inv u) (call.inv u).infos ∧
      s.txDataAllocated + cpiTotalDataIncrease u.mem prop (call.inv u) (call.inv u).infos ≤ MAX_TX_DATA_ALLOC := by
  have hWins : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], AccWindow a := fun a ha =>
    AccWindow.of_inAccMem88 (P.mems a ha)
  obtain ⟨cs, hM⟩ := cpi7_marshal_some wire hHi hWins P.nodup (fun a ha => (P.lens a ha).2) hIxLen (accKey s percProg)
  have hSpl := cpi7_pool_spl_facts hHi P hInvTx wire hPriv hM
  obtain ⟨cs', hDisp, hBs, hUnch⟩ := cpi7_pool_dispatch hHi P hIxLen wire hBytes hPriv hM hSpl
  exact cpi7_agave_commit_tail hHi hProgMem hHandler P.txAlloc P.mems P.nodup P.lens P.slotsDisj wire
    hPriv hM hDisp hBs hUnch

/-- **Direct Discharge (`CalleeOk`, #82-A)**: compiled `Percolator.Core.dispatch` linked via
    `calleeLinkedProgramCpiHandler` satisfies `TypedInsWithdrawExists.CalleeOk` constructively! -/
theorem core_discharges_CalleeOk {kind : UInt8} {s : SvmState}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView} {amount : UInt64}
    {fallback : VerifyCpiHandler}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hProgMem : inAccMem percProg 88)
    (hHandler : s.cpiHandler = calleeLinkedProgramCpiHandler (accKey s percProg) Core.dispatch fallback)
    (P : CorePoolCpiPremises kind s percProg dex mkt pool destTok mint vault tokProg amount) :
    CalleeOk s percProg dex mkt pool destTok mint vault tokProg (poolWithdrawOp kind) amount :=
  fun _ hTx wire hBytes hPriv =>
    core_discharges_CalleeOk_gen hHi hProgMem hHandler P hTx rfl wire hBytes hPriv

/-- SPL token identity and geometric premises for `PayContract` (#82-A). -/
structure CorePoolPayGeom (kind : UInt8) (P : SvmState)
    (dex mkt pool destTok mint vault tokProg : AccountView) : Prop where
  tokId : accKey P tokProg = splTokenProgId
  mems : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], inAccMem a 88
  nodup : ([dex, mkt, pool, destTok, mint, vault, tokProg].map (accKey P)).Nodup
  lens : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg],
    a.dataPtr.toNat + (P.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
    P.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN
  slotsDisj : ([dex, mkt, pool, destTok, mint, vault, tokProg]).Pairwise fun a b =>
    a.toNat + 88 + (P.readU64 (a + ABI.accDataLenOffset)).toNat ≤ b.toNat ∨
    b.toNat + 88 + (P.readU64 (b + ABI.accDataLenOffset)).toNat ≤ a.toNat
  vFit : 165 ≤ (P.readU64 (vault + ABI.accDataLenOffset)).toNat
  dFit : 165 ≤ (P.readU64 (destTok + ABI.accDataLenOffset)).toNat
  mFit : (poolCashOff kind).toNat + 8 ≤ (P.readU64 (mkt + ABI.accDataLenOffset)).toNat

private theorem core_pubkeyIsZero_pure {p : Ptr} {b : Bool} {s t : SvmState}
    (h : Core.Kernels.pubkeyIsZero p s = .ok b t) : t = s := by
  unfold Core.Kernels.pubkeyIsZero at h
  simp only [bind_ok_iff, loadU64_ok_iff, pure_ok_iff] at h
  rcases h with ⟨_, _, ⟨_, rfl⟩, _, _, ⟨_, rfl⟩, _, _, ⟨_, rfl⟩, _, _, ⟨_, rfl⟩, _, rfl⟩
  rfl

private theorem core_checkDexVaultAndMint_pure {dData : Ptr} {mint vaultPda tokProg : AccountView}
    {s t : SvmState}
    (h : Core.Kernels.checkDexVaultAndMint dData mint vaultPda tokProg s = .ok () t) :
    (accKey s tokProg = splTokenProgId ∨ accKey s tokProg = splToken2022ProgId) ∧ t = s := by
  unfold Core.Kernels.checkDexVaultAndMint at h
  simp only [bind_ok_iff, exists_unit, AccountView.requireNonDup_ok_iff, TypedVaultSpecs.kernel_checkToken_iff,
    requireKeyEq_ok_iff] at h
  rcases h with ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, _, ⟨_, rfl⟩, _, ⟨hTok, rfl⟩,
    _, ⟨_, rfl⟩, _, ⟨_, rfl⟩, _, ⟨_, rfl⟩, _, rfl⟩
  exact ⟨hTok, rfl⟩

private def poolWrite3 (cs : SvmState) (c0 c1 : AccountView) (mCashOff dTotOff payout : UInt64) : SvmState :=
  let s1 := cs.writeU64 (AccountView.dataPtr c1 + mCashOff) (cs.readU64 (AccountView.dataPtr c1 + mCashOff) - payout)
  let s2 := s1.writeU64 (AccountView.dataPtr c0 + dTotOff) (s1.readU64 (AccountView.dataPtr c0 + dTotOff) - payout)
  s2.writeU64 (AccountView.dataPtr c0 + DexOff.vaultBalance)
    (s2.readU64 (AccountView.dataPtr c0 + DexOff.vaultBalance) - payout)

private theorem core_pool_peel {cs cs' : SvmState}
    {c0 c1 c2 c3 c4 c5 c6 : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    {mAuthOff mCashOff dTotOff payout err1 err2 err3 : UInt64}
    (hTokId : accKey cs c6 = splTokenProgId)
    (hUnp : VaultOps.VaultTransferAccs.unpack ACC_MEM_LO cs = .ok (c0, c1, c2, c3, c4, c5, c6, ix, pid) cs)
    (hAmt : cs.readU64 (ix.ptr + 1) = payout)
    (hBody :
      (do
        let (dex, mkt, pAuth, destTok, mint, vaultPda, tokProg, ix, progId) ←
          VaultOps.VaultTransferAccs.unpack ACC_MEM_LO
        SolanaM.require (ix.len >= 9) Err.invalidInstructionData
        LeanSVM.AccountView.requireSigner pAuth
        LeanSVM.AccountView.requireWritable dex
        LeanSVM.AccountView.requireWritable mkt
        LeanSVM.AccountView.requireWritable destTok
        LeanSVM.AccountView.requireWritable vaultPda
        LeanSVM.Verify.checkOwnedMagic dex progId Dex.size MAGIC_DEX PErr.invalidMagic
        LeanSVM.Verify.checkOwnedMagic mkt progId Market.size MAGIC_MARKET PErr.invalidMagic
        let dData := AccountView.dataPtr dex
        let mData := AccountView.dataPtr mkt
        LeanSVM.requireKeyEq (AccountView.keyPtr dex) (Market.ptr_dex mData) PErr.dexMismatch
        SolanaM.require (!(← Core.Kernels.pubkeyIsZero (mData + mAuthOff))) PErr.unauthorized
        LeanSVM.requireKeyEq (AccountView.keyPtr pAuth) (mData + mAuthOff) PErr.unauthorized
        Core.Kernels.checkDexVaultAndMint dData mint vaultPda tokProg
        LeanSVM.requireKeyNe (AccountView.keyPtr destTok) (AccountView.keyPtr vaultPda) PErr.aliasedAccounts
        let amt ← loadU64 ix.ptr 1
        SolanaM.require (amt > 0) PErr.invalidParams
        let avail ← loadU64 mData mCashOff
        SolanaM.require (amt <= avail) PErr.insufficientFunds
        let _ ← LeanSVM.subU64At mData mCashOff amt err1
        let _ ← LeanSVM.subU64At dData dTotOff amt err2
        let _ ← LeanSVM.subU64At dData DexOff.vaultBalance amt err3
        let dec ← loadU8 dData DexOff.decimals
        let bump ← loadU8 dData DexOff.vaultBump
        CPI.tokenTransferCheckedSigned tokProg vaultPda mint destTok vaultPda amt dec
          TAG_DEX_VAULT (AccountView.keyPtr dex) bump) cs = .ok () cs') :
    let cs3 := poolWrite3 cs c0 c1 mCashOff dTotOff payout
    CPI.tokenTransferCheckedSigned c6 c5 c4 c3 c5 payout
      (cs3.mem (AccountView.dataPtr c0 + DexOff.decimals))
      TAG_DEX_VAULT (AccountView.keyPtr c0)
      (cs3.mem (AccountView.dataPtr c0 + DexOff.vaultBump)) cs3 = .ok () cs' ∧
    accKey cs c5 ≠ accKey cs c3 ∧ accKey cs c6 = splTokenProgId ∧
    cs.readU64 (c0 + ABI.accDataLenOffset) = DexOff.size ∧
    cs.readU64 (c1 + ABI.accDataLenOffset) = MktOff.size := by
  obtain ⟨_, _, hU, hR0⟩ := (bind_ok_iff ..).mp hBody
  rw [hUnp] at hU
  cases hU
  dsimp only at hR0
  have hPure1 : SvmPeel.PureOp (Core.Kernels.pubkeyIsZero (AccountView.dataPtr c1 + mAuthOff)) :=
    ⟨fun _ _ _ h => core_pubkeyIsZero_pure h⟩
  have hPure2 : SvmPeel.PureOp (Core.Kernels.checkDexVaultAndMint (AccountView.dataPtr c0) c4 c5 c6) :=
    ⟨fun _ _ _ h => (core_checkDexVaultAndMint_pure h).2⟩
  svm_peel_ext_all hR0
  simp only [bind_ok_iff, subU64At_ok_iff, loadU8_ok_iff] at hR0
  rcases hR0 with ⟨_, _, ⟨_, rfl, _, rfl⟩, _, _, ⟨_, rfl, _, rfl⟩, _, _, ⟨_, rfl, _, rfl⟩,
    _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, hSpl⟩
  rw [hAmt] at hSpl
  exact ⟨hSpl, (by assumption : accKey cs c3 ≠ accKey cs c5).symm, hTokId,
    (by assumption : accOwner cs c0 = readPubkey cs pid ∧
      cs.readU64 (c0 + ABI.accDataLenOffset) = DexOff.size ∧
      cs.readU32 (AccountView.dataPtr c0) = MAGIC_DEX).2.1,
    (by assumption : accOwner cs c1 = readPubkey cs pid ∧
      cs.readU64 (c1 + ABI.accDataLenOffset) = MktOff.size ∧
      cs.readU32 (AccountView.dataPtr c1) = MAGIC_MARKET).2.1⟩

private theorem cpi7_pool_pay_readback {kind : UInt8} {P u : SvmState} {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView}
    {payout : UInt64} {cs cs' : SvmState} {calleeId : Pubkey}
    (hHi : P.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (G : CorePoolPayGeom kind P dex mkt pool destTok mint vault tokProg)
    (wire : CpiInvokeSpec P u call percProg ix
      [(dex, 1, 0), (mkt, 1, 0), (pool, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vault, 1, 0), (tokProg, 0, 0)]
      [dex, mkt, pool, destTok, mint, vault, tokProg])
    (hM : marshalCpiCalleeState calleeId u.mem (call.inv u) = some cs)
    (hResOk : cpiPrivilegesValid u.mem (call.inv u) = true)
    (hVaultPay : splBalance cs' (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 5) =
      splBalance cs (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 5) - payout)
    (hDestPay : splBalance cs' (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 3) =
      splBalance cs (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 3) + payout)
    (hCashPay : cs'.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1) +
        poolCashOff kind) =
      cs.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1) +
        poolCashOff kind) - payout) :
    memReadU64 (commitCpiCalleeWritable u.mem (call.inv u) cs') (AccountView.dataPtr vault + SPL_TOKEN_AMOUNT_OFF) =
      memReadU64 u.mem (AccountView.dataPtr vault + SPL_TOKEN_AMOUNT_OFF) - payout ∧
    memReadU64 (commitCpiCalleeWritable u.mem (call.inv u) cs') (AccountView.dataPtr destTok + SPL_TOKEN_AMOUNT_OFF) =
      memReadU64 u.mem (AccountView.dataPtr destTok + SPL_TOKEN_AMOUNT_OFF) + payout ∧
    memReadU64 (commitCpiCalleeWritable u.mem (call.inv u) cs') (AccountView.dataPtr mkt + poolCashOff kind) =
      memReadU64 u.mem (AccountView.dataPtr mkt + poolCashOff kind) - payout := by
  let views := [dex, mkt, pool, destTok, mint, vault, tokProg]
  let specs := cpiCalleeAccSpecs u.mem (call.inv u)
  have hWins : ∀ a ∈ views, AccWindow a := fun a ha => AccWindow.of_inAccMem88 (G.mems a ha)
  obtain ⟨hRes, hLenI, _, hNdI, hInfos⟩ := cpi7_resolve_positional wire hHi hWins G.nodup
  obtain ⟨_, hIAll, _, _, _, _⟩ := cpi7_slot_str_disj hHi hWins G.nodup hM wire
  obtain ⟨hSh, hDisjViews, _⟩ := cpi7_views_geom hHi G.mems G.lens G.slotsDisj wire hLenI hInfos
  have hMAll :
      (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat)[1]? = some (expectedCpiMeta mkt 1 0) ∧
      (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat)[3]? =
        some (expectedCpiMeta destTok 1 0) ∧
      (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat)[5]? =
        some (expectedCpiMeta vault 1 0) := by
    rw [wire.metas]
    exact ⟨rfl, rfl, rfl⟩
  have hRB : ∀ {k : Nat} (hk : k < 7) {v : AccountView} {pInfo : Ptr}
      (hVk : views[k]? = some v) (hIk : (call.inv u).infos[k]? = some (expectedCpiInfo P pInfo v))
      (hMk : (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat)[k]? =
        some (expectedCpiMeta v 1 0))
      (off : UInt64) (hFit : off.toNat + 8 ≤ (P.readU64 (v + ABI.accDataLenOffset)).toNat),
      memReadU64 (commitCpiCalleeWritable u.mem (call.inv u) cs') (v.dataPtr + off) =
        cs'.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs k) + off) ∧
      cs.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs k) + off) =
        memReadU64 u.mem (v.dataPtr + off) := fun {k} hk {v pInfo} hVk hIk hMk off hFit => by
    have hkI : k < (call.inv u).infos.length := hLenI.symm ▸ hk
    have hW := cpi7_slot_allows_write wire hHi hWins G.nodup hResOk hk hMk hIk hkI
    obtain ⟨_, hV⟩ := List.getElem_of_getElem? hVk
    have hIn : v ∈ views := List.mem_of_getElem? hVk
    have hVnw : v.dataPtr.toNat + off.toNat + 8 ≤ 2 ^ 64 := by
      have := (G.lens v hIn).1
      omega
    have hSdata : ((call.inv u).infos[k]'hkI).dataPtr = v.dataPtr := (hSh k hkI).dataEq.trans (congrArg _ hV)
    have hSlen : ((call.inv u).infos[k]'hkI).dataLen = P.readU64 (v + ABI.accDataLenOffset) := by
      rw [getElem_eq_of_eq hInfos hkI, expectedCpiInfosList_getElem_dataLen P call.infosPtr views k (hInfos ▸ hkI), hV]
    have hVM := G.mems v hIn
    have hV1 := hVM.1
    have hVD := dataPtr_toNat_of_lt (a := v) hVM.2
    have hOffNW := u64_add_toNat_noWrap (a := v.dataPtr) (b := off) (by omega)
    refine ⟨?_, ?_⟩
    · simpa only [hSdata] using CpiCommitAuto.commitCpiCalleeWritable_slot_data_u64 (cs' := cs')
        hRes hNdI (mkAutoGeom (views := views) hLenI hSh hDisjViews) hkI hW (hSlen.symm ▸ hFit)
    · rw [memReadU64_eq_readU64 u, cpi7_above_u64 wire hHi (by omega) (by omega)]
      exact cpi7_readU64_data wire hHi G.mems G.nodup hM k hk hVk hIk hFit hVnw
  have hVF := G.vFit
  have hDF := G.dFit
  obtain ⟨hRb5, hCs5⟩ := hRB (by decide : 5 < 7) (v := vault) rfl hIAll.2.2.2.2.2.1 hMAll.2.2
    SPL_TOKEN_AMOUNT_OFF (by uomega)
  obtain ⟨hRb3, hCs3⟩ := hRB (by decide : 3 < 7) (v := destTok) rfl hIAll.2.2.2.1 hMAll.2.1
    SPL_TOKEN_AMOUNT_OFF (by uomega)
  obtain ⟨hRb1, hCs1⟩ := hRB (by decide : 1 < 7) (v := mkt) rfl hIAll.2.1 hMAll.1 (poolCashOff kind) G.mFit
  exact ⟨hRb5.trans (hVaultPay.trans (congrArg (· - payout) hCs5)),
    hRb3.trans (hDestPay.trans (congrArg (· + payout) hCs3)),
    hRb1.trans (hCashPay.trans (congrArg (· - payout) hCs1))⟩

/-- **Direct Discharge (`TypedInsWithdrawPayment.PayContract`, #82-A)**: any successful Core CPI via
    `calleeLinkedProgramCpiHandler (accKey P percProg) Core.dispatch fallback` satisfies exact vault
    debit, destination credit, and market cash bucket debit! -/
theorem core_discharges_PayContract {kind : UInt8} {P : SvmState}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView} {payout : UInt64}
    {fallback : VerifyCpiHandler}
    (hHi : P.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hProgMem : inAccMem percProg 88)
    (hHandler : P.cpiHandler = calleeLinkedProgramCpiHandler (accKey P percProg) Core.dispatch fallback)
    (G : CorePoolPayGeom kind P dex mkt pool destTok mint vault tokProg) :
    TypedInsWithdrawPayment.PayContract kind P percProg dex mkt pool destTok mint vault tokProg payout := by
  intro u prop wire hBytes hCall
  rw [hHandler] at hCall
  have wire' : CpiInvokeSpec P u (WL P dex mkt pool destTok mint vault tokProg).call percProg
      ⟨P.stackSp - 736 + 544, 9⟩
      [(dex, 1, 0), (mkt, 1, 0), (pool, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vault, 1, 0), (tokProg, 0, 0)]
      [dex, mkt, pool, destTok, mint, vault, tokProg] := wire
  have hProg := cpi7_isProgInv hHi hProgMem wire'
  obtain ⟨cs, cs', hM, hv, hDisp, rfl⟩ :=
    calleeLinkedProgramCpiHandler_callee_ok (accKey P percProg) Core.dispatch fallback u.mem prop _ hProg hCall
  obtain ⟨hResOk, _, _, _, _⟩ :=
    calleeLinkedProgramCpiHandler_callee_ok_resolved (accKey P percProg) Core.dispatch fallback u.mem
      (commitCpiCalleeWritable u.mem _ cs') _ hProg hCall
  have hWins : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], AccWindow a := fun a ha =>
    AccWindow.of_inAccMem88 (G.mems a ha)
  obtain ⟨hSLen, _, _, hSlotStr, _, hStr88⟩ := cpi7_slot_str_disj hHi hWins G.nodup hM wire'
  obtain ⟨hND, hKeys, _, hLens, _, _, _, _, _, _, _, _⟩ :=
    cpi7_valid_slot_meta wire' hHi hWins G.nodup hResOk hM
  obtain ⟨hPix, hUnp, _⟩ := valid7_parse_and_unpack hv hSLen (fun k => (hND k).2)
  obtain ⟨hOp, hAmt⟩ := cpi7_ix_read wire' (by rw [wire.dataLen]) hBytes hM
  have hFields := marshalCpiCalleeState_fields hM
  have hNoW := hv.noWrap
  let inv := (WL P dex mkt pool destTok mint vault tokProg).call.inv u
  let specs := cpiCalleeAccSpecs u.mem inv
  let c0 := accPtr ACC_MEM_LO specs 0
  let c1 := accPtr ACC_MEM_LO specs 1
  let c3 := accPtr ACC_MEM_LO specs 3
  let c4 := accPtr ACC_MEM_LO specs 4
  let c5 := accPtr ACC_MEM_LO specs 5
  let c6 := accPtr ACC_MEM_LO specs 6
  have hSlotBnd : ∀ (k : Nat) (hk : k < 7),
      ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs k).toNat ∧
      (accPtr ACC_MEM_LO specs k).toNat + (specs[k]'(hSLen.symm ▸ hk)).stride.toNat < 2 ^ 64 ∧
      88 ≤ (specs[k]'(hSLen.symm ▸ hk)).stride.toNat :=
    fun k hk => cpi7_slot_bnd hv (hSLen.symm ▸ hk) (hStr88 k hk)
  have hDisjSlotNat : ∀ {i j : Nat} (hi : i < 7) (hj : j < 7), i ≠ j →
      (accPtr ACC_MEM_LO specs i).toNat + (specs[i]'(hSLen.symm ▸ hi)).stride.toNat ≤
        (accPtr ACC_MEM_LO specs j).toNat ∨
      (accPtr ACC_MEM_LO specs j).toNat + (specs[j]'(hSLen.symm ▸ hj)).stride.toNat ≤
        (accPtr ACC_MEM_LO specs i).toNat := fun {i j} hi hj hne =>
    hv.slots_disjoint (hSLen.symm ▸ hi) (hSLen.symm ▸ hj) hne
  have hS1 := hSlotStr 1 (by decide) mkt _ rfl rfl
  have hS3 := hSlotStr 3 (by decide) destTok _ rfl rfl
  have hS5 := hSlotStr 5 (by decide) vault _ rfl rfl
  let dTotOff := if kind == 0 then DexOff.totalInsurance else DexOff.totalBuffer
  have hPeel : ∃ cs3 : SvmState, cs3 = poolWrite3 cs c0 c1 (poolCashOff kind) dTotOff payout ∧
      CPI.tokenTransferCheckedSigned c6 c5 c4 c3 c5 payout
        (cs3.mem (AccountView.dataPtr c0 + DexOff.decimals))
        TAG_DEX_VAULT (AccountView.keyPtr c0)
        (cs3.mem (AccountView.dataPtr c0 + DexOff.vaultBump)) cs3 = .ok () cs' ∧
      accKey cs c5 ≠ accKey cs c3 ∧ accKey cs c6 = splTokenProgId ∧
      cs.readU64 (c0 + ABI.accDataLenOffset) = DexOff.size ∧
      cs.readU64 (c1 + ABI.accDataLenOffset) = MktOff.size := by
    have hIx1 : 1 ≤ (⟨afterAccsPtr ACC_MEM_LO specs + 8, inv.dataLen⟩ : LeanSVM.ByteSlice).len.toNat := by
      change 1 ≤ inv.dataLen.toNat
      rw [wire.dataLen]
      change 1 ≤ (9 : UInt64).toNat
      decide
    rw [TypedChainComposition.dispatch_eq_route hPix hIx1, hOp] at hDisp
    by_cases hk0 : kind = 0
    · subst hk0
      rw [show poolWithdrawOp 0 = IxOp.withdrawInsurance from rfl, route_withdrawInsurance] at hDisp
      unfold VaultOps.handleWithdrawInsurance Market.ptr_insuranceAuth Market.get_insurance
        Market.sub_insurance Dex.sub_totalInsurance Dex.sub_vaultBalance Dex.get_decimals Dex.get_vaultBump at hDisp
      exact ⟨_, rfl, core_pool_peel (hKeys.2.2.2.2.2.2.trans G.tokId) hUnp hAmt hDisp⟩
    · have hKB : (kind == 0) = false := beq_false_of_ne hk0
      rw [show poolWithdrawOp kind = IxOp.withdrawBuffer by simp [poolWithdrawOp, hKB],
        route_withdrawBuffer] at hDisp
      unfold VaultOps.handleWithdrawBuffer Market.ptr_bufferAuth Market.get_buffer
        Market.sub_buffer Dex.sub_totalBuffer Dex.sub_vaultBalance Dex.get_decimals Dex.get_vaultBump at hDisp
      simp only [dTotOff, poolCashOff, hKB]
      exact ⟨_, rfl, core_pool_peel (hKeys.2.2.2.2.2.2.trans G.tokId) hUnp hAmt hDisp⟩
  obtain ⟨cs3, hCs3Eq, hSpl, hNe53, hTok6, hDexLenCs, _⟩ := hPeel
  have hS0 := hSlotStr 0 (by decide) dex DexOff.size rfl (hLens.1.symm.trans hDexLenCs)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hDsz : DexOff.size.toNat = 136 := rfl
  have hVb : DexOff.vaultBalance.toNat = 88 := rfl
  have hC0T : dTotOff.toNat + 8 ≤ 136 := by
    unfold dTotOff
    split
    all_goals decide
  have hB0 := hSlotBnd 0 (by decide)
  have hB1 := hSlotBnd 1 (by decide)
  have hB3 := hSlotBnd 3 (by decide)
  have hB4 := hSlotBnd 4 (by decide)
  have hB5 := hSlotBnd 5 (by decide)
  have hB6 := hSlotBnd 6 (by decide)
  have hMF := G.mFit
  have hVF := G.vFit
  have hDF := G.dFit
  have hMcNW := dataPtr_add_toNat (a := c1) (off := poolCashOff kind) (by
    dsimp only [c1, specs, inv] at hB1 ⊢
    omega)
  have hDtNW := dataPtr_add_toNat (a := c0) (off := dTotOff) (by
    dsimp only [c0, specs, inv] at hB0 ⊢
    omega)
  have hVbNW := dataPtr_add_toNat (a := c0) (off := DexOff.vaultBalance) (by
    dsimp only [c0, specs, inv] at hB0 ⊢
    omega)
  have hCs1Sub : MemStackOr cs cs3 (fun x =>
      inSpan (AccountView.dataPtr c1 + poolCashOff kind) 8 x ∨
      inSpan (AccountView.dataPtr c0 + dTotOff) 8 x ∨
      inSpan (AccountView.dataPtr c0 + DexOff.vaultBalance) 8 x) := by
    rw [hCs3Eq]
    dsimp only [poolWrite3]
    dsimp only [c0, c1, specs, inv] at hB0 hB1 hMcNW hDtNW hVbNW ⊢
    exact ((memStackOr_writeU64 _ (by omega)).trans_union
      ((memStackOr_writeU64 _ (by omega)).trans_union (memStackOr_writeU64 _ (by omega)))).weaken
      fun _ hx => hx.elim Or.inl (fun h => h.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr))
  have hOutside01 : ∀ {k : Nat} (hk : k < 7), k ≠ 0 → k ≠ 1 → ∀ x : Ptr,
      (accPtr ACC_MEM_LO specs k).toNat ≤ x.toNat →
      x.toNat < (accPtr ACC_MEM_LO specs k).toNat + (specs[k]'(hSLen.symm ▸ hk)).stride.toNat →
      cs3.mem x = cs.mem x := fun {k} hk hk0 hk1 x hx1 hx2 => by
    have hDj0 := hDisjSlotNat hk (by decide : 0 < 7) hk0
    have hDj1 := hDisjSlotNat hk (by decide : 1 < 7) hk1
    have hLim : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hBk := hSlotBnd k hk
    dsimp only [c0, c1, specs, inv] at hB0 hB1 hBk hDj0 hDj1 hMcNW hDtNW hVbNW hx1 hx2
    refine hCs1Sub x fun hSR => ?_
    rcases hSR with hStk | (hw | hw | hw)
    · omega
    · rcases hDj1 with hl | hr
      all_goals unfold inSpan at hw
      all_goals dsimp only [c1, specs, inv] at hw
      all_goals omega
    all_goals
      rcases hDj0 with hl | hr
      all_goals unfold inSpan at hw
      all_goals dsimp only [c0, specs, inv] at hw
      all_goals omega
  have hKeep64 : ∀ {k : Nat} (hk : k < 7), k ≠ 0 → k ≠ 1 → ∀ (off : UInt64),
      off.toNat + 8 ≤ (specs[k]'(hSLen.symm ▸ hk)).stride.toNat →
      cs3.readU64 (accPtr ACC_MEM_LO specs k + off) = cs.readU64 (accPtr ACC_MEM_LO specs k + off) :=
    fun {k} hk hk0 hk1 off hFit => by
      have hBk := hSlotBnd k hk
      have hP := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO specs k) (b := off) (by omega)
      exact readU64_eq_of_memEqRange (by omega) fun x hx =>
        hOutside01 hk hk0 hk1 x (Nat.le_trans (by omega) hx.1) (Nat.lt_of_lt_of_le hx.2 (by omega))
  have hKeyKeep : ∀ {k : Nat} (hk : k < 7), k ≠ 0 → k ≠ 1 →
      accKey cs3 (accPtr ACC_MEM_LO specs k) = accKey cs (accPtr ACC_MEM_LO specs k) :=
    fun {k} hk hk0 hk1 => by
      have hBk := hSlotBnd k hk
      have h8k : ABI.accKeyOffset.toNat = 8 := rfl
      have h32 : (32 : UInt64).toNat = 32 := rfl
      have hP8 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO specs k) (b := ABI.accKeyOffset) (by omega)
      unfold accKey AccountView.keyPtr
      exact readPubkey_eq_of_memEqRange (by omega) fun x hx =>
        hOutside01 hk hk0 hk1 x (Nat.le_trans (by omega) hx.1) (Nat.lt_of_lt_of_le hx.2 (by omega))
  have h80k : ABI.accDataLenOffset.toNat = 80 := rfl
  have hLen5 : cs3.readU64 (c5 + ABI.accDataLenOffset) = P.readU64 (vault + ABI.accDataLenOffset) :=
    (hKeep64 (by decide : 5 < 7) (by decide) (by decide) ABI.accDataLenOffset (by omega)).trans hLens.2.2.2.2
  have hLen3 : cs3.readU64 (c3 + ABI.accDataLenOffset) = P.readU64 (destTok + ABI.accDataLenOffset) :=
    (hKeep64 (by decide : 3 < 7) (by decide) (by decide) ABI.accDataLenOffset (by omega)).trans hLens.2.2.1
  have hSeed8 : (AccountView.keyPtr c0).toNat = c0.toNat + 8 := u64_add_toNat_noWrap (by
    have : ABI.accKeyOffset.toNat = 8 := rfl
    dsimp only [c0, specs, inv] at hB0 ⊢
    omega)
  have hDj53 : spansDisjoint c5 253 c3 253 := by
    have hDj := hDisjSlotNat (by decide : 5 < 7) (by decide : 3 < 7) (by decide)
    have : (253 : UInt64).toNat = 253 := rfl
    dsimp only [c5, c3, specs, inv] at hDj ⊢
    exact hDj.imp (by omega) (by omega)
  obtain ⟨hResP, hLenIP, hSpecsP, _, hInfosP⟩ := cpi7_resolve_positional wire' hHi hWins G.nodup
  have hMpiNat : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hGAt : ∀ (k : Nat) (hk : k < 7) {v : AccountView},
      [dex, mkt, pool, destTok, mint, vault, tokProg][k]? = some v →
      88 + (P.readU64 (v + ABI.accDataLenOffset)).toNat + 10240 ≤ (specs[k]'(hSLen.symm ▸ hk)).stride.toNat := by
    intro k hk v hVk
    have hG := cpi7_stride_ge88 hM hResP hSpecsP (hSLen.symm ▸ hk)
    obtain ⟨_, hV⟩ := List.getElem_of_getElem? hVk
    rw [getElem_eq_of_eq hInfosP (hLenIP.symm ▸ hk),
      expectedCpiInfosList_getElem_dataLen P _ [dex, mkt, pool, destTok, mint, vault, tokProg] k _, hV] at hG
    dsimp only [specs, inv] at hG ⊢
    omega
  have hG5 := hGAt 5 (by decide) (v := vault) rfl
  have hG3 := hGAt 3 (by decide) (v := destTok) rfl
  have hG4 := hGAt 4 (by decide) (v := mint) rfl
  have hSplOut := SplTokenSpecs.tokenTransferCheckedSigned_general_ok
    (defaultCpiHandler_satisfies_cpiPolicyAgave (accKey P percProg))
    (hCs3Eq ▸ hFields.2.2.2.2.2)
    (by
      rw [hCs3Eq]
      change 449 ≤ cs.stackSp.toNat
      rw [hFields.2.2.1]
      decide)
    (by
      rw [hCs3Eq]
      change cs.stackSp.toNat ≤ STACK_MEM_HI.toNat
      rw [hFields.2.2.1]
      exact Nat.le_refl _)
    hB6.1 (by omega) ((hKeyKeep (by decide) (by decide) (by decide)).trans hTok6)
    hB5.1 (hLen5 ▸ by omega) hB3.1 (hLen3 ▸ by omega)
    hB4.1 (by omega) hB5.1 (by omega)
    (by
      dsimp only [c0, specs, inv] at hB0 hSeed8 ⊢
      omega)
    (by
      dsimp only [c0, specs, inv] at hB0 hSeed8 ⊢
      omega)
    (by
      rw [hKeyKeep (by decide) (by decide) (by decide), hKeyKeep (by decide) (by decide) (by decide)]
      exact hNe53)
    hDj53 hSpl
  obtain ⟨_, _, _, _, _, _, hVBal', hDBal', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hGenFrame,
    _, _, _, _, _, _, _⟩ := hSplOut
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h5_64 := dataPtr_add_toNat (a := c5) (off := 64) (by
    dsimp only [c5, specs, inv] at hB5 ⊢
    omega)
  have h3_64 := dataPtr_add_toNat (a := c3) (off := 64) (by
    dsimp only [c3, specs, inv] at hB3 ⊢
    omega)
  have hCashC1' : cs'.readU64 (AccountView.dataPtr c1 + poolCashOff kind) =
      cs.readU64 (AccountView.dataPtr c1 + poolCashOff kind) - payout := by
    have hC1Eq : cs'.readU64 (AccountView.dataPtr c1 + poolCashOff kind) =
        cs3.readU64 (AccountView.dataPtr c1 + poolCashOff kind) := by
      dsimp only [c1, c3, c5, specs, inv] at hB1 hB3 hB5 hS1 hS3 hS5 hMcNW h5_64 h3_64 ⊢
      refine readU64_eq_of_memEqRange (by omega) fun x hx => ?_
      unfold inSpan at hx
      refine hGenFrame x (by omega) fun hFt => ?_
      have hDj15 := hDisjSlotNat (by decide : 1 < 7) (by decide : 5 < 7) (by decide)
      have hDj13 := hDisjSlotNat (by decide : 1 < 7) (by decide : 3 < 7) (by decide)
      have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
      have h5_L : (accPtr ACC_MEM_LO specs 5 + ABI.accLamportsOffset).toNat =
          (accPtr ACC_MEM_LO specs 5).toNat + 72 := u64_add_toNat_noWrap (by
        dsimp only [specs, inv] at hB5 ⊢
        omega)
      have h3_L : (accPtr ACC_MEM_LO specs 3 + ABI.accLamportsOffset).toNat =
          (accPtr ACC_MEM_LO specs 3).toNat + 72 := u64_add_toNat_noWrap (by
        dsimp only [specs, inv] at hB3 ⊢
        omega)
      have : (65 : UInt64).toNat = 65 := rfl
      unfold SplTokenSpecs.SplTransferFootprintGen inSpan at hFt
      dsimp only [specs, inv] at hDj15 hDj13 h5_L h3_L hFt
      rcases hFt with hFt | hFt | hFt | hFt
      · rcases hDj15 with hl | hr
        all_goals omega
      · rcases hDj13 with hl | hr
        all_goals omega
      · rcases hDj15 with hl | hr
        all_goals omega
      · rcases hDj13 with hl | hr
        all_goals omega
    have hDj10 := hDisjSlotNat (by decide : 1 < 7) (by decide : 0 < 7) (by decide)
    dsimp only [c0, c1, specs, inv] at hB0 hB1 hS0 hS1 hMcNW hDtNW hVbNW hDj10
    have hDisj01 : ∀ {off : UInt64}, off.toNat + 8 ≤ 136 →
        (AccountView.dataPtr c0 + off).toNat = c0.toNat + 88 + off.toNat →
        spansDisjoint (AccountView.dataPtr c0 + off) 8 (AccountView.dataPtr c1 + poolCashOff kind) 8 :=
      fun {off} hF hNw => by
        dsimp only [c0, c1, specs, inv] at hNw ⊢
        exact hDj10.elim (fun hl => Or.inr (by omega)) (fun hr => Or.inl (by omega))
    rw [hC1Eq, hCs3Eq]
    dsimp only [poolWrite3]
    rw [readU64_writeU64_disjoint_span _ _ _ _ (by
        dsimp only [c0, specs, inv]
        omega) (by
        dsimp only [c1, specs, inv]
        omega) (hDisj01 (by decide) hVbNW),
      readU64_writeU64_disjoint_span _ _ _ _ (by
        dsimp only [c0, specs, inv]
        omega) (by
        dsimp only [c1, specs, inv]
        omega) (hDisj01 hC0T hDtNW),
      SvmState.readU64_writeU64_same]
  have hBalKeep : ∀ {k : Nat} (hk : k < 7), k ≠ 0 → k ≠ 1 →
      165 ≤ (specs[k]'(hSLen.symm ▸ hk)).stride.toNat - 88 →
      splBalance cs3 (accPtr ACC_MEM_LO specs k) = splBalance cs (accPtr ACC_MEM_LO specs k) :=
    fun {k} hk hk0 hk1 hFit => by
      have hBk := hSlotBnd k hk
      have hSpl64 : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
      have hP64 := dataPtr_add_toNat (a := accPtr ACC_MEM_LO specs k) (off := SPL_TOKEN_AMOUNT_OFF) (by omega)
      exact readU64_eq_of_memEqRange (by omega) fun x hx =>
        hOutside01 hk hk0 hk1 x (Nat.le_trans (by omega) hx.1) (Nat.lt_of_lt_of_le hx.2 (by omega))
  have hBalV3 := hBalKeep (by decide : 5 < 7) (by decide) (by decide) (by omega)
  have hBalD3 := hBalKeep (by decide : 3 < 7) (by decide) (by decide) (by omega)
  exact cpi7_pool_pay_readback hHi G wire' hM hResOk (hVBal'.trans (congrArg (· - payout) hBalV3))
    (hDBal'.trans (congrArg (· + payout) hBalD3)) hCashC1'

/-! ### Section 5: End-to-End #82-A Composition (`handleWithdrawK` / `Insurance` / `Buffer`) -/

private theorem rd32 {s t : SvmState} {W : Ptr → Prop} {p : Ptr}
    (h : MemStackOr s t W) (c : Clear W p 4) : t.readU32 p = s.readU32 p :=
  readU32_eq_of_mem_eq_outside (Nat.le_of_lt c.1.2) h fun _ hx hR => c.notStack hx hR

private theorem mem6_to_mem7 {dex mkt pool destTok mint vault tokProg a : AccountView}
    (ha : a ∈ [dex, mkt, destTok, mint, vault, tokProg]) :
    a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg] := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha ⊢
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

private theorem clear_of_disj {rData pData p : Ptr} {n : Nat}
    (hp : inAccMem p n)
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

private theorem clear_accData {W : Ptr → Prop} {a : AccountView} {s : SvmState} {len : Nat}
    (ha : Clear W a (88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat))
    (hLen : len ≤ (s.readU64 (a + ABI.accDataLenOffset)).toNat)
    {off : UInt64} {m : Nat} (ho : off.toNat + m ≤ len) :
    Clear W (AccountView.dataPtr a + off) m := by
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  exact (ha.sub ABI.accDataOffset len (by omega)).sub off m ho

private theorem clear7_and_acc {kind : UInt8} {s : SvmState}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView} {amount : UInt64}
    {rData : Ptr}
    (C : CorePoolCpiPremises kind s percProg dex mkt pool destTok mint vault tokProg amount)
    (hPoolMem : inAccMem (AccountView.dataPtr pool) 168)
    (hPoolLen : InsPoolOff.size ≤ s.readU64 (pool + ABI.accDataLenOffset))
    (hRecOut : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg],
      rData.toNat + 136 ≤ a.toNat ∨
      a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat ≤ rData.toNat)
    (hPoolOut : ∀ a ∈ [dex, mkt, destTok, mint, vault, tokProg],
      (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat + 8 ≤ a.toNat ∨
      a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat ≤ (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat) :
    (∀ a ∈ [dex, mkt, destTok, mint, vault, tokProg],
      Clear (Wfoot rData (AccountView.dataPtr pool)) a
        (88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat)) ∧
    (∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg],
      Clear (Wfoot rData (AccountView.dataPtr pool)) a 88) ∧
    Clear (Wfoot rData (AccountView.dataPtr pool))
      (AccountView.dataPtr pool + InsPoolOff.cooldownSlots) 8 ∧
    Clear (Wfoot rData (AccountView.dataPtr pool))
      (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots) 8 ∧
    Clear (Wfoot rData (AccountView.dataPtr pool))
      (AccountView.dataPtr pool + InsPoolOff.bump) 1 := by
  have hP0 := C.mems pool (by simp)
  have hDpPool := dataPtr_toNat_of_lt (a := pool) hP0.2
  have hTotNW : (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat = pool.toNat + 104 := by
    have h16 : InsPoolOff.totalShares.toNat = 16 := rfl
    have hP2 := hPoolMem.2
    rw [u64_add_toNat_noWrap (by omega), hDpPool, h16]
  have hMP : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have hAcc6 : ∀ a ∈ [dex, mkt, destTok, mint, vault, tokProg],
      Clear (Wfoot rData (AccountView.dataPtr pool)) a
        (88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat) := fun a ha => by
    have ha7 := mem6_to_mem7 (pool := pool) ha
    have hMa := C.mems a ha7
    have hDa := dataPtr_toNat_of_lt (a := a) hMa.2
    have hLa := (C.lens a ha7).1
    refine clear_of_disj ⟨hMa.1, by omega⟩ ?_ ?_
    · rcases hRecOut a ha7 with hl | hr
      · exact Or.inr hl
      · exact Or.inl (by omega)
    · rcases hPoolOut a ha with hl | hr
      · exact Or.inr hl
      · exact Or.inl (by omega)
  have hPClr : Clear (Wfoot rData (AccountView.dataPtr pool)) pool 88 := by
    refine clear_of_disj hP0 ?_ (Or.inl (by omega))
    rcases hRecOut pool (by simp) with hl | hr
    · exact Or.inr hl
    · exact Or.inl (by omega)
  have hAcc7 : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg],
      Clear (Wfoot rData (AccountView.dataPtr pool)) a 88 := fun a ha => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    case inr.inr.inl => exact hPClr
    all_goals
      have hC := (hAcc6 a (by simp)).sub 0 88 (by
        have : (0 : UInt64).toNat = 0 := rfl
        omega)
      rwa [UInt64.add_zero] at hC
  have hPoolLenNat : 168 ≤ (s.readU64 (pool + ABI.accDataLenOffset)).toNat :=
    UInt64.le_iff_toNat_le.mp hPoolLen
  have hPoolSub : ∀ (off : UInt64) (sz : Nat),
      off.toNat + sz ≤ 168 → (off.toNat + sz ≤ 16 ∨ 24 ≤ off.toNat) →
      Clear (Wfoot rData (AccountView.dataPtr pool)) (AccountView.dataPtr pool + off) sz :=
    fun off sz hFit hDis => by
      have hP2 := hPoolMem.2
      have hNW : (AccountView.dataPtr pool + off).toNat = pool.toNat + 88 + off.toNat := by
        rw [u64_add_toNat_noWrap (by omega), hDpPool]
      refine clear_of_disj (inAcc_sub hPoolMem off sz hFit) ?_ (by omega)
      rcases hRecOut pool (by simp) with hl | hr
      · exact Or.inr (by omega)
      · exact Or.inl (by omega)
  exact ⟨hAcc6, hAcc7,
    hPoolSub InsPoolOff.cooldownSlots 8 (by decide) (by decide),
    hPoolSub InsPoolOff.withdrawDelaySlots 8 (by decide) (by decide),
    hPoolSub InsPoolOff.bump 1 (by decide) (by decide)⟩

private theorem pairwise_disj_cong {s P : SvmState} {l : List AccountView}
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

private theorem corePoolCpiPremises_mono {kind : UInt8} {s P : SvmState}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView} {amount : UInt64}
    {rData : Ptr}
    (hCfg : SameCfg s P)
    (hMem : MemStackOr s P (Wfoot rData (AccountView.dataPtr pool)))
    (C : CorePoolCpiPremises kind s percProg dex mkt pool destTok mint vault tokProg amount)
    (hPoolMem : inAccMem (AccountView.dataPtr pool) 168)
    (hPoolLen : InsPoolOff.size ≤ s.readU64 (pool + ABI.accDataLenOffset))
    (hPercClr : Clear (Wfoot rData (AccountView.dataPtr pool)) percProg.keyPtr 32)
    (hRecOut : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg],
      rData.toNat + 136 ≤ a.toNat ∨
      a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat ≤ rData.toNat)
    (hPoolOut : ∀ a ∈ [dex, mkt, destTok, mint, vault, tokProg],
      (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat + 8 ≤ a.toNat ∨
      a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat ≤ (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat) :
    CorePoolCpiPremises kind P percProg dex mkt pool destTok mint vault tokProg amount := by
  obtain ⟨hAcc6, hAcc7, _, _, _⟩ := clear7_and_acc C hPoolMem hPoolLen hRecOut hPoolOut
  have hKey7 : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], accKey P a = accKey s a :=
    fun a ha => rdPk hMem ((hAcc7 a ha).sub ABI.accKeyOffset 32 (by decide))
  have hOwn7 : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], accOwner P a = accOwner s a :=
    fun a ha => rdPk hMem ((hAcc7 a ha).sub ABI.accOwnerOffset 32 (by decide))
  have hLen7 : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg],
      P.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset) :=
    fun a ha => rd64 hMem ((hAcc7 a ha).sub ABI.accDataLenOffset 8 (by decide))
  have hPercKey : accKey P percProg = accKey s percProg := rdPk hMem hPercClr
  have hAcc : ∀ a ∈ [dex, mkt, destTok, mint, vault, tokProg],
      ∀ (len : Nat), len ≤ (s.readU64 (a + ABI.accDataLenOffset)).toNat →
      (∀ (off : UInt64), off.toNat + 1 ≤ len →
        P.readU8 (AccountView.dataPtr a + off) = s.readU8 (AccountView.dataPtr a + off)) ∧
      (∀ (off : UInt64), off.toNat + 4 ≤ len →
        P.readU32 (AccountView.dataPtr a + off) = s.readU32 (AccountView.dataPtr a + off)) ∧
      (∀ (off : UInt64), off.toNat + 8 ≤ len →
        P.readU64 (AccountView.dataPtr a + off) = s.readU64 (AccountView.dataPtr a + off)) ∧
      (∀ (off : UInt64), off.toNat + 32 ≤ len →
        readPubkey P (AccountView.dataPtr a + off) = readPubkey s (AccountView.dataPtr a + off)) :=
    fun a ha len hFit =>
      ⟨fun _ h => rd8 hMem (clear_accData (hAcc6 a ha) hFit h),
       fun _ h => rd32 hMem (clear_accData (hAcc6 a ha) hFit h),
       fun _ h => rd64 hMem (clear_accData (hAcc6 a ha) hFit h),
       fun _ h => rdPk hMem (clear_accData (hAcc6 a ha) hFit h)⟩
  obtain ⟨dx8, dx32, dx64, dxPk⟩ := hAcc dex (by simp) 136 (C.dexLen.symm ▸ Nat.le_refl 136)
  obtain ⟨_, mk32, mk64, mkPk⟩ := hAcc mkt (by simp) 464 (C.mktLen.symm ▸ Nat.le_refl 464)
  obtain ⟨mt8, _, _, _⟩ := hAcc mint (by simp) 82 (C.mintSz.symm ▸ Nat.le_refl 82)
  obtain ⟨vl8, vl32, vl64, vlPk⟩ := hAcc vault (by simp) 165 (C.vaultSz.symm ▸ Nat.le_refl 165)
  obtain ⟨dt8, dt32, dt64, dtPk⟩ := hAcc destTok (by simp) 165 (C.destSz.symm ▸ Nat.le_refl 165)
  have hAuFit : (poolAuthOff kind).toNat + 32 ≤ 464 := by
    unfold poolAuthOff
    split
    all_goals decide
  have hCaFit : (poolCashOff kind).toNat + 8 ≤ 464 := by
    unfold poolCashOff
    split
    all_goals decide
  have hTotFit : (if kind == 0 then DexOff.totalInsurance else DexOff.totalBuffer).toNat + 8 ≤ 136 := by
    split
    all_goals decide
  exact
    { txAlloc := hCfg.alloc.symm ▸ C.txAlloc, mems := C.mems
      nodup := List.map_congr_left hKey7 ▸ C.nodup
      lens := fun a ha => (hLen7 a ha).symm ▸ C.lens a ha
      slotsDisj := pairwise_disj_cong hLen7 C.slotsDisj
      dexOwn := (hOwn7 dex (by simp)).trans (C.dexOwn.trans hPercKey.symm)
      dexLen := (hLen7 dex (by simp)).trans C.dexLen
      dexMagic := (dx32 DexOff.magic (by decide)).trans C.dexMagic
      dexMint := ((hKey7 mint (by simp)).trans C.dexMint).trans (dxPk DexOff.quoteMint (by decide)).symm
      dexVault := ((hKey7 vault (by simp)).trans C.dexVault).trans (dxPk DexOff.vaultPda (by decide)).symm
      mktOwn := (hOwn7 mkt (by simp)).trans (C.mktOwn.trans hPercKey.symm)
      mktLen := (hLen7 mkt (by simp)).trans C.mktLen
      mktMagic := (mk32 MktOff.magic (by decide)).trans C.mktMagic
      mktDex := ((hKey7 dex (by simp)).trans C.mktDex).trans (mkPk MktOff.dex (by decide)).symm
      authNZ := (mkPk (poolAuthOff kind) hAuFit).symm ▸ C.authNZ
      authEq := ((hKey7 pool (by simp)).trans C.authEq).trans (mkPk (poolAuthOff kind) hAuFit).symm
      amtPos := C.amtPos
      cashGe := (mk64 (poolCashOff kind) hCaFit).symm ▸ C.cashGe
      totGe := (dx64 _ hTotFit).symm ▸ C.totGe
      vBalGe := (dx64 DexOff.vaultBalance (by decide)).symm ▸ C.vBalGe
      tokId := (hKey7 tokProg (by simp)).trans C.tokId
      vaultSz := (hLen7 vault (by simp)).trans C.vaultSz
      mintSz := (hLen7 mint (by simp)).trans C.mintSz
      destSz := (hLen7 destTok (by simp)).trans C.destSz
      vaultOwn := (hOwn7 vault (by simp)).trans C.vaultOwn
      mintOwn := (hOwn7 mint (by simp)).trans C.mintOwn
      destOwn := (hOwn7 destTok (by simp)).trans C.destOwn
      mintInit := (mt8 45 (by decide)).trans C.mintInit
      mintDec := (mt8 44 (by decide)).trans (C.mintDec.trans (dx8 DexOff.decimals (by decide)).symm)
      vaultInit := (vl8 108 (by decide)).trans C.vaultInit
      destInit := (dt8 108 (by decide)).trans C.destInit
      vaultMint := by
        have hR := vlPk 0 (by decide)
        rw [UInt64.add_zero] at hR
        rw [hR, hKey7 mint (by simp)]
        exact C.vaultMint
      destMint := by
        have hR := dtPk 0 (by decide)
        rw [UInt64.add_zero] at hR
        rw [hR, hKey7 mint (by simp)]
        exact C.destMint
      vaultNN := (vl32 109 (by decide)).trans C.vaultNN
      destNN := (dt32 109 (by decide)).trans C.destNN
      vaultAuth := ((vlPk 32 (by decide)).trans C.vaultAuth).trans (hKey7 vault (by simp)).symm
      noDel := by
        rw [vl32 72 (by decide), vlPk 76 (by decide), hKey7 vault (by simp)]
        exact C.noDel
      debit := by
        change amount.toNat ≤ (P.readU64 (AccountView.dataPtr vault + 64)).toNat
        rw [vl64 64 (by decide)]
        exact C.debit
      credit := by
        change (P.readU64 (AccountView.dataPtr destTok + 64)).toNat + amount.toNat < 2 ^ 64
        rw [dt64 64 (by decide)]
        exact C.credit
      pda := by
        have hVb := dx8 DexOff.vaultBump (by decide)
        change P.mem (AccountView.dataPtr dex + DexOff.vaultBump) =
          s.mem (AccountView.dataPtr dex + DexOff.vaultBump) at hVb
        rw [hVb, hKey7 dex (by simp), hKey7 vault (by simp), hPercKey]
        exact C.pda
      offCurve := (hKey7 vault (by simp)).symm ▸ C.offCurve }

private theorem corePoolPayGeom_of_cpiPremises {kind : UInt8} {P : SvmState}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView} {amount : UInt64}
    (C : CorePoolCpiPremises kind P percProg dex mkt pool destTok mint vault tokProg amount) :
    CorePoolPayGeom kind P dex mkt pool destTok mint vault tokProg :=
  { tokId := C.tokId, mems := C.mems, nodup := C.nodup, lens := C.lens, slotsDisj := C.slotsDisj
    vFit := C.vaultSz.symm ▸ Nat.le_refl 165
    dFit := C.destSz.symm ▸ Nat.le_refl 165
    mFit := by
      rw [C.mktLen]
      unfold poolCashOff
      split
      all_goals decide }

private theorem payFacts_of_cpiPremises {kind : UInt8} {P s : SvmState}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView} {amount : UInt64}
    (C : CorePoolCpiPremises kind P percProg dex mkt pool destTok mint vault tokProg amount)
    (hLen : ∀ a ∈ [dex, mkt, destTok, mint, vault, tokProg],
      P.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset))
    (hPoolOut : ∀ a ∈ [dex, mkt, destTok, mint, vault, tokProg],
      (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat + 8 ≤ a.toNat ∨
      a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat ≤ (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat) :
    PayFacts kind P dex mkt pool destTok mint vault tokProg :=
  { lens := fun b hb => C.lens b (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb ⊢
      rcases hb with rfl | rfl | rfl
      all_goals simp)
    vFit := C.vaultSz.symm ▸ (by decide : SPL_TOKEN_AMOUNT_OFF.toNat + 8 ≤ (165 : UInt64).toNat)
    dFit := C.destSz.symm ▸ (by decide : SPL_TOKEN_AMOUNT_OFF.toNat + 8 ≤ (165 : UInt64).toNat)
    mFit := by
      rw [C.mktLen]
      unfold poolCashOff
      split
      all_goals decide
    poolOut := fun a ha => Or.inr ⟨(C.lens a (mem6_to_mem7 ha)).1, (hLen a ha).symm ▸ hPoolOut a ha⟩ }

/-- Complete concrete initial-state hypotheses for an end-to-end #82-A `InsuranceModule.handleWithdrawK`
    execution (zero `CalleeOk`, `PayContract`, `PayPre`, or `PayExtra` hypotheses). -/
structure EndToEndPoolHyps (kind : UInt8) (s : SvmState) (input : Ptr) (n : UInt64)
    (pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView)
    (progId : Ptr) (ix : LeanSVM.ByteSlice) (ins : UInt64) : Prop where
  parsed : Parsed10 s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix
  guards : WdGuards s pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix
  minOk : (if ix.len == 17 then s.readU64 (ix.ptr + 9) else 0).toNat ≤
    wdPayNat s ix pool.dataPtr receipt.dataPtr ins
  room : StackRoom s (96 + 56 + 736 + 1)
  align : s.stackSp.toNat % 8 = 0
  receiptMem : inAccMem (AccountView.dataPtr receipt) 136
  poolHdr : inAccMem pool 88
  poolMem : inAccMem (AccountView.dataPtr pool) 168
  cooled : s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots) > 0 →
    (s.readU64 (AccountView.dataPtr receipt + InsRecOff.lastDepositSlot)).toNat +
      (s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots)).toNat < 2 ^ 64 ∧
    s.readU64 (AccountView.dataPtr receipt + InsRecOff.lastDepositSlot) +
      s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots) ≤ s.slot
  delayed : s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots) > 0 →
    0 < s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) ∧
    s.readU64 (ix.ptr + 1) ≤ s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) ∧
    s.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawUnlockSlot) ≤ s.slot
  mktHdr : inAccMem mkt 88
  mktMem : inAccMem (AccountView.dataPtr mkt) MktOff.size.toNat
  mktPoolDisj : spansDisjoint mkt (88 + MktOff.size) pool (88 + InsPoolOff.size)
  mktOwn : readPubkey s (AccountView.ownerPtr mkt) = readPubkey s percProg.keyPtr
  mktLen : MktOff.size ≤ s.readU64 (mkt + ABI.accDataLenOffset)
  mktMagic : s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET
  mktId : s.readU64 (AccountView.dataPtr mkt + MktOff.marketId) =
    s.readU64 (AccountView.dataPtr pool + InsPoolOff.marketId)
  mktCash : s.readU64 (AccountView.dataPtr mkt + poolCashOff kind) = ins
  percMem : inAccMem percProg 88
  handler : ∃ fallback, s.cpiHandler = calleeLinkedProgramCpiHandler (accKey s percProg) Core.dispatch fallback
  link : s.linkedCalleeProgs.contains (pubkeyToBytes (accKey s percProg)) = true
  callerLen : s.callerProgramId.length = 32
  noBase : s.cpiBaselineMem = none
  callerSlots : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], CallerAccount s a
  wDex : (s.readU8 (dex + ABI.accIsWritableOffset) != 0) = true
  wMkt : (s.readU8 (mkt + ABI.accIsWritableOffset) != 0) = true
  wDest : (s.readU8 (destTok + ABI.accIsWritableOffset) != 0) = true
  wVault : (s.readU8 (vault + ABI.accIsWritableOffset) != 0) = true
  wCallerDex : SplTokenSpecs.accCallerWritable s dex = true
  wCallerMkt : SplTokenSpecs.accCallerWritable s mkt = true
  wCallerDest : SplTokenSpecs.accCallerWritable s destTok = true
  wCallerVault : SplTokenSpecs.accCallerWritable s vault = true
  poolPda : pdaDerive (insSeedBytes (poolTag kind) (readPubkey s (AccountView.keyPtr mkt))
      (s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots))
      (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots))
      (s.readU8 (AccountView.dataPtr pool + InsPoolOff.bump)))
    s.callerProgramId = pubkeyToBytes (accKey s pool)
  poolOffCurve : ConcreteIsOffCurvePda (accKey s pool)
  recOut : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg],
    (AccountView.dataPtr receipt).toNat + 136 ≤ a.toNat ∨
    a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat ≤ (AccountView.dataPtr receipt).toNat
  poolOut : ∀ a ∈ [dex, mkt, destTok, mint, vault, tokProg],
    (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat + 8 ≤ a.toNat ∨
    a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat ≤ (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat
  percClear : ((AccountView.dataPtr receipt).toNat + 136 ≤ percProg.keyPtr.toNat ∨
      percProg.keyPtr.toNat + 32 ≤ (AccountView.dataPtr receipt).toNat) ∧
    ((AccountView.dataPtr pool + InsPoolOff.totalShares).toNat + 8 ≤ percProg.keyPtr.toNat ∨
      percProg.keyPtr.toNat + 32 ≤ (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat)
  coreCpi : ∀ payout : UInt64,
    payout.toNat = wdPayNat s ix (AccountView.dataPtr pool) (AccountView.dataPtr receipt) ins →
    payout > 0 →
    CorePoolCpiPremises kind s percProg dex mkt pool destTok mint vault tokProg payout

/-- Initial market facts remain valid across every stack-only frame used before payout. -/
private theorem endToEnd_market {kind : UInt8} {s : SvmState} {input : Ptr} {n : UInt64}
    {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView}
    {progId : Ptr} {ix : LeanSVM.ByteSlice} {ins : UInt64}
    (H : EndToEndPoolHyps kind s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins)
    (t : SvmState) (mem : MemStackOr s t (fun _ => False)) :
    wdIns kind percProg mkt (AccountView.dataPtr pool) t = .ok ins t := by
  have cm : Clear (fun _ => False) mkt 88 := ⟨H.mktHdr, fun _ _ h => h⟩
  have cd : Clear (fun _ => False) (AccountView.dataPtr mkt) MktOff.size.toNat := ⟨H.mktMem, fun _ _ h => h⟩
  have cp : Clear (fun _ => False) (AccountView.dataPtr pool) 168 := ⟨H.poolMem, fun _ _ h => h⟩
  have ck : Clear (fun _ => False) percProg 88 := ⟨H.percMem, fun _ _ h => h⟩
  have own : readPubkey t (AccountView.ownerPtr mkt) = readPubkey t percProg.keyPtr := by
    change readPubkey t (mkt + ABI.accOwnerOffset) = readPubkey t (percProg + ABI.accKeyOffset)
    rw [rdPk mem (cm.sub ABI.accOwnerOffset 32 (by decide)), rdPk mem (ck.sub ABI.accKeyOffset 32 (by decide))]
    exact H.mktOwn
  have hOwn : pubkeyEq (AccountView.ownerPtr mkt) percProg.keyPtr t = .ok true t :=
    (pubkeyEq_ok_iff ..).mpr ⟨by simp [own], rfl⟩
  have fit : (poolCashOff kind).toNat + 8 ≤ MktOff.size.toNat := by
    unfold poolCashOff
    split
    all_goals decide
  unfold wdIns
  rw [bind_run hOwn]
  simp only [AccountView.dataLen, loadU32, loadU64, rawLoadU32, rawLoadU64, bind, SolanaM.bind, pure,
    rd64 mem (cm.sub ABI.accDataLenOffset 8 (by decide)), rd32 mem (cd.sub MktOff.magic 4 (by decide)),
    rd64 mem (cd.sub MktOff.marketId 8 (by decide)), rd64 mem (cp.sub InsPoolOff.marketId 8 (by decide)),
    H.mktMagic, H.mktId]
  simp [H.mktLen, rd64 mem (cd.sub (poolCashOff kind) 8 fit), H.mktCash]

private theorem endToEnd_wdDisjoint {kind : UInt8} {s : SvmState} {input : Ptr} {n : UInt64}
    {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView}
    {progId : Ptr} {ix : LeanSVM.ByteSlice} {ins : UInt64}
    (H : EndToEndPoolHyps kind s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins) :
    (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat + 8 ≤ (AccountView.dataPtr receipt).toNat ∨
    (AccountView.dataPtr receipt).toNat + 136 ≤ (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat := by
  have hPoolLen : 168 ≤ (s.readU64 (pool + ABI.accDataLenOffset)).toNat :=
    UInt64.le_iff_toNat_le.mp H.guards.poolLen
  have h16 : InsPoolOff.totalShares.toNat = 16 := rfl
  have hTotNW : (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat =
      (AccountView.dataPtr pool).toNat + 16 := u64_add_toNat_noWrap (by
    have := H.poolMem.2
    omega)
  have hD0 := dataPtr_toNat_of_lt (a := pool) H.poolHdr.2
  rcases H.recOut pool (by simp) with hl | hr
  · exact Or.inr (by omega)
  · exact Or.inl (by omega)

private theorem endToEnd_payPre_and_extra {kind : UInt8} {s tE : SvmState} {input : Ptr} {n : UInt64}
    {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView}
    {progId : Ptr} {ix : LeanSVM.ByteSlice} {ins : UInt64}
    (H : EndToEndPoolHyps kind s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins)
    (K : WdKept (Wfoot (AccountView.dataPtr receipt) (AccountView.dataPtr pool)) 96 s tE)
    (pos : 0 < wdPayNat s ix (AccountView.dataPtr pool) (AccountView.dataPtr receipt) ins) :
    PayPre tE kind pool dex mkt destTok mint vault tokProg percProg (AccountView.dataPtr pool)
      (AccountView.dataPtr receipt) (wdPayNat s ix (AccountView.dataPtr pool) (AccountView.dataPtr receipt) ins) ∧
    PayExtra kind tE percProg dex mkt pool destTok mint vault tokProg (AccountView.dataPtr receipt)
      (AccountView.dataPtr pool) (wdPayNat s ix (AccountView.dataPtr pool) (AccountView.dataPtr receipt) ins) := by
  have hPayLt : wdPayNat s ix (AccountView.dataPtr pool) (AccountView.dataPtr receipt) ins < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.min_le_left _ _)
      (mulDiv_bound (UInt64.le_iff_toNat_le.mpr (Nat.le_trans
        (UInt64.le_iff_toNat_le.mp H.guards.burnLeCur)
        (UInt64.le_iff_toNat_le.mp H.guards.curLeTot))))
  let p0 : UInt64 := UInt64.ofNat (wdPayNat s ix (AccountView.dataPtr pool) (AccountView.dataPtr receipt) ins)
  have hp0Nat : p0.toNat = wdPayNat s ix (AccountView.dataPtr pool) (AccountView.dataPtr receipt) ins := by
    dsimp only [p0]
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hPayLt]
  have Cs := H.coreCpi p0 hp0Nat (UInt64.lt_iff_toNat_lt.mpr (by
    have : (0 : UInt64).toNat = 0 := rfl
    omega))
  obtain ⟨hAcc6, hAcc7, hCd, hDl, hBump⟩ := clear7_and_acc Cs H.poolMem H.guards.poolLen H.recOut H.poolOut
  have hMkKey : Clear (Wfoot (AccountView.dataPtr receipt) (AccountView.dataPtr pool)) (AccountView.keyPtr mkt) 32 :=
    (hAcc7 mkt (by simp)).sub ABI.accKeyOffset 32 (by decide)
  have hRoomE : StackRoom tE (56 + 736 + 1) := K.2.2.room_after (H.room.mono (by omega))
  let P := payPre tE dex mkt pool destTok mint vault tokProg
  obtain ⟨cfgP, memP⟩ := payPre_frame tE dex mkt pool destTok mint vault tokProg (hRoomE.mono (by omega))
  have cfgSP : SameCfg s P := cfgP.trans K.1
  have memSP : MemStackOr s P (Wfoot (AccountView.dataPtr receipt) (AccountView.dataPtr pool)) :=
    (K.2.1.trans_union memP).weaken fun _ hx => hx.elim id fun f => f.elim
  have hLenP : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg],
      P.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset) :=
    fun a ha => rd64 memSP ((hAcc7 a ha).sub ABI.accDataLenOffset 8 (by decide))
  have hPercClr : Clear (Wfoot (AccountView.dataPtr receipt) (AccountView.dataPtr pool)) percProg.keyPtr 32 :=
    clear_of_disj (inAcc_sub H.percMem ABI.accKeyOffset 32 (by decide)) H.percClear.1.symm H.percClear.2.symm
  have hPercKey : accKey P percProg = accKey s percProg := rdPk memSP hPercClr
  have hSPHi : P.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have h56 : (56 : UInt64).toNat = 56 := rfl
    have hR1 := hRoomE.1
    have hR2 := hRoomE.2
    have hSub : (tE.stackSp - 56).toNat = tE.stackSp.toNat - 56 := u64_sub_toNat_noWrap (by omega)
    change (tE.stackSp - 56).toNat ≤ _
    omega
  obtain ⟨fallback, hHandS⟩ := H.handler
  have hHandP : P.cpiHandler = calleeLinkedProgramCpiHandler (accKey P percProg) Core.dispatch fallback := by
    rw [cfgSP.handler, hHandS, hPercKey]
  have hStatS : CpiStatic s dex mkt pool destTok mint vault tokProg (AccountView.keyPtr mkt)
      (AccountView.dataPtr pool + InsPoolOff.cooldownSlots)
      (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)
      (s.readU8 (AccountView.dataPtr pool + InsPoolOff.bump)) (poolTag kind) :=
    ⟨Cs.mems, H.callerSlots, Cs.nodup, H.wCallerDex, H.wCallerMkt, H.wCallerDest, H.wCallerVault,
      hMkKey.1, hCd.1, hDl.1, H.callerLen, H.poolPda, H.poolOffCurve, H.noBase⟩
  have hWrE : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg],
      tE.readU8 (a + ABI.accIsWritableOffset) = s.readU8 (a + ABI.accIsWritableOffset) :=
    fun a ha => rd8 K.2.1 ((hAcc7 a ha).sub ABI.accIsWritableOffset 1 (by decide))
  have CP0 := corePoolCpiPremises_mono cfgSP memSP Cs H.poolMem H.guards.poolLen hPercClr H.recOut H.poolOut
  have hCashFit : (poolCashOff kind).toNat + 8 ≤ 464 := by
    unfold poolCashOff
    split
    all_goals decide
  refine ⟨
    { wDx := (hWrE dex (by simp)).symm ▸ H.wDex
      wMk := (hWrE mkt (by simp)).symm ▸ H.wMkt
      wDt := (hWrE destTok (by simp)).symm ▸ H.wDest
      wVl := (hWrE vault (by simp)).symm ▸ H.wVault
      tok := (rdPk K.2.1 ((hAcc7 tokProg (by simp)).sub ABI.accKeyOffset 32 (by decide))).trans Cs.tokId
      room := hRoomE
      bump := hBump.1
      static := (rd8 K.2.1 hBump).symm ▸ hStatS.mono K.1 K.2.1 hAcc7 hMkKey hCd hDl
      recOut := fun a ha => Or.inr ⟨(hLenP a ha).symm ▸ (Cs.lens a ha).1, (hLenP a ha).symm ▸ H.recOut a ha⟩
      callee := fun payout hp =>
        core_discharges_CalleeOk hSPHi H.percMem hHandP
          (corePoolCpiPremises_mono cfgSP memSP
            (H.coreCpi payout hp (UInt64.lt_iff_toNat_lt.mpr (by
              have : (0 : UInt64).toNat = 0 := rfl
              omega)))
            H.poolMem H.guards.poolLen hPercClr H.recOut H.poolOut) },
    { facts := payFacts_of_cpiPremises CP0 (fun a ha => hLenP a (mem6_to_mem7 ha)) H.poolOut
      contract := fun _ _ => core_discharges_PayContract hSPHi H.percMem hHandP (corePoolPayGeom_of_cpiPremises CP0)
      vBal := clear_accData (hAcc6 vault (by simp)) (len := 165) (by
        rw [Cs.vaultSz]
        decide) (by decide)
      dBal := clear_accData (hAcc6 destTok (by simp)) (len := 165) (by
        rw [Cs.destSz]
        decide) (by decide)
      cash := clear_accData (hAcc6 mkt (by simp)) (len := 464) (by
        rw [Cs.mktLen]
        decide) hCashFit
      prog := hPercClr }⟩

/-- **End-to-End Composition (#82-A, generic pool kind)**: under concrete module-level and Core/SPL
    preconditions `EndToEndPoolHyps` (with zero `CalleeOk`, `PayContract`, `PayPre`, or `PayExtra`
    hypotheses), `InsuranceModule.handleWithdrawK` executes constructively, burns receipt & pool shares,
    and when `wdPayNat > 0` dispatches compiled `Percolator.Core.dispatch` → SPL `TransferChecked`, debiting
    vault & market cash and crediting destination by exact `payout`. -/
theorem handleWithdrawK_end_to_end {kind : UInt8} {s : SvmState} {input : Ptr} {n : UInt64}
    {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView}
    {progId : Ptr} {ix : LeanSVM.ByteSlice} {ins : UInt64}
    (H : EndToEndPoolHyps kind s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins) :
    WdPayConcl kind s input pool receipt mkt destTok vault ix ins :=
  handleWithdrawK_payment_exists
    { parsed := H.parsed, guards := H.guards, minOk := H.minOk, room := H.room.mono (by omega)
      align := H.align, receiptMem := H.receiptMem, poolMem := H.poolMem
      disjoint := endToEnd_wdDisjoint H, cooled := H.cooled, delayed := H.delayed
      market := endToEnd_market H, pay := fun _ K pos => (endToEnd_payPre_and_extra H K pos).1 }
    (fun _ K pos => (endToEnd_payPre_and_extra H K pos).2) H.link

/-- **End-to-End Composition (#82-A Insurance Pool, `kind = 0`)**: zero assumed CPI contracts. -/
theorem handleWithdrawInsurance_end_to_end {s : SvmState} {input : Ptr} {n : UInt64}
    {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView}
    {progId : Ptr} {ix : LeanSVM.ByteSlice} {ins : UInt64}
    (H : EndToEndPoolHyps 0 s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins) :
    WdPayConcl 0 s input pool receipt mkt destTok vault ix ins :=
  handleWithdrawK_end_to_end H

/-- **End-to-End Composition (#82-A Buffer Pool, `kind = 1`)**: zero assumed CPI contracts. -/
theorem handleWithdrawBuffer_end_to_end {s : SvmState} {input : Ptr} {n : UInt64}
    {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView}
    {progId : Ptr} {ix : LeanSVM.ByteSlice} {ins : UInt64}
    (H : EndToEndPoolHyps 1 s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins) :
    WdPayConcl 1 s input pool receipt mkt destTok vault ix ins :=
  handleWithdrawK_end_to_end H

/-- The module's pool-kind selector composes with the discharged generic withdrawal. -/
theorem handleWithdraw_end_to_end {kind : UInt8} {s : SvmState} {input : Ptr} {n : UInt64}
    {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView}
    {progId : Ptr} {ix : LeanSVM.ByteSlice} {ins : UInt64}
    (H : EndToEndPoolHyps kind s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins)
    (kindByte : s.readU8 (pool.dataPtr + InsPoolOff.poolKind) = kind) :
  ∃ sPost, handleWithdraw input s = .ok () sPost ∧
    sPost.readU64 (pool.dataPtr + InsPoolOff.totalShares) =
      s.readU64 (pool.dataPtr + InsPoolOff.totalShares) - s.readU64 (ix.ptr + 1) ∧
    sPost.readU64 (receipt.dataPtr + InsRecOff.shares) =
      s.readU64 (receipt.dataPtr + InsRecOff.shares) - s.readU64 (ix.ptr + 1) ∧
    (0 < wdPayNat s ix pool.dataPtr receipt.dataPtr ins → ∃ payout : UInt64,
      payout.toNat = wdPayNat s ix pool.dataPtr receipt.dataPtr ins ∧
      splBalance sPost destTok = splBalance s destTok + payout ∧
      splBalance sPost vault = splBalance s vault - payout ∧
      sPost.readU64 (mkt.dataPtr + poolCashOff kind) = s.readU64 (mkt.dataPtr + poolCashOff kind) - payout) := by
  obtain ⟨t, run, post⟩ := handleWithdrawK_end_to_end H
  have hn : n ≥ 1 := by
    have h := H.parsed.ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact UInt64.le_trans (by decide : (1 : UInt64) ≤ 10) h.1
  have hl : s.readU64 (pool + ABI.accDataLenOffset) > InsPoolOff.poolKind := by
    have := UInt64.le_iff_toNat_le.mp H.guards.poolLen
    apply UInt64.lt_iff_toNat_lt.mpr
    have : InsPoolOff.size.toNat = 168 := rfl
    have : InsPoolOff.poolKind.toNat = 5 := rfl
    omega
  have peek : peekPoolKind input s = .ok kind s := by
    unfold peekPoolKind
    rw [bind_run H.parsed.parse]
    simp only [AccountView.dataLen, rawLoadU64, bind, SolanaM.bind, hn, hl, decide_true,
      Bool.true_and, ↓reduceIte, loadU8, rawLoadU8, kindByte]
  refine ⟨t, ?_, post⟩
  unfold handleWithdraw
  exact bind_step peek run

end Percolator.Verify.TypedCoreCpiDischarge

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCoreCpiDischarge."
