import Percolator.Verify.AbstractInsResolvedExitDepPre
import Percolator.Verify.AbstractInsResolvedExitSteps
import Percolator.Verify.TypedAuthenticLinkedCpiBridge
import LeanSVM.Verify.ConstructiveCpiFwd
import LeanSVM.Verify.CpiCommitAuto
import LeanSVM.Verify.Hygiene
/-! # Concrete Stage 2b-1: Core CPI Marshal & Handler Call for LP B `Deposit(1000)` (Issue #163) -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractInsResolvedExitDepCpi
open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Input LeanSVM.Verify.AgaveAuto LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiCommitAuto LeanSVM.Verify.ConstructiveCpiFwd WitnessAuto AccountView
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)
open Percolator Percolator.Core TypedChainComposition TypedInsDelayedExitFixture TypedInsDelayedExitBridge
open TypedAuthenticCorePoolFrame TypedAuthenticCoreReplayPrims TypedAuthenticLinkedMarshal TypedAuthenticLinkedCpiBridge
open AbstractInsResolvedExitFixture AbstractInsResolvedExitSteps AbstractInsResolvedExitDepPre
theorem pk_eq {m : Ptr → UInt8} (hm : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → m a = s2PostPreMem a)
    {p : Ptr} (hLo : ACC_MEM_LO.toNat ≤ p.toNat) (hHi : p.toNat + 32 ≤ 2 ^ 64) :
    memReadPubkey m p = memReadPubkey s2PostPreMem p :=
  readPubkey_eq_of_memEqRange (s1 := { s2CoreCs with mem := m }) (s2 := { s2CoreCs with mem := s2PostPreMem })
    hHi fun x hx => hm x (Nat.le_trans hLo hx.1)
theorem u64_eq {m : Ptr → UInt8} (hm : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → m a = s2PostPreMem a)
    {p : Ptr} (hLo : ACC_MEM_LO.toNat ≤ p.toNat) (hHi : p.toNat + 8 ≤ 2 ^ 64) :
    memReadU64 m p = memReadU64 s2PostPreMem p :=
  readU64_eq_of_memEqRange (s1 := { s2CoreCs with mem := m }) (s2 := { s2CoreCs with mem := s2PostPreMem })
    (hNoWrap := hHi) fun x hx => hm x (Nat.le_trans hLo hx.1)
theorem s2_dep_bounds : AgaveTxBounds rChain1 rMetasDep rSgDep rIxDep := by
  unfold AgaveTxBounds
  decide +kernel
private abbrev depSp := txAccSpecs rChain1 rMetasDep rSgDep
private abbrev s2A' (k : Nat) : AccountView := accPtr ACC_MEM_LO depSp k
theorem s2_dep_sp : depSp = s2Specs := by decide +kernel
private theorem s2_sp_get {i : Nat} (hi : i < 10) : depSp[i]'(txAccSpecs_length .. ▸ hi) =
    s2Specs[i]'(show i < s2Specs.length from hi) :=
  Option.some.inj (by rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, s2_dep_sp])
theorem s2_dep_nd10 : ∀ k : Fin 10, (depSp[k.1]'(txAccSpecs_length .. ▸ k.isLt)).isDup = false := fun k =>
  (congrArg SerializedAccSpec.isDup (s2_sp_get k.isLt)).trans ((by decide : ∀ k : Fin 10, s2Specs[k.1].isDup = false) k)
theorem s2_dep_fr {sW : SvmState}
    (hFr : MemStackOr s2Fast sW (fun x => inSpan (dataPtr (s2A 0)) 168 x ∨ inSpan (dataPtr (s2A 1)) 136 x)) :
    MemStackOr (serializeLinkedCoreTx fCoreProg rChain1 rMetasDep rSgDep rIxDep fModProg
      (calleeLinkedProgramCpiHandler fCoreProg Core.dispatch defaultCpiHandler)) sW (fun x =>
      inSpan (dataPtr (s2A' 0)) (depSp[0]'(txAccSpecs_length .. ▸ by decide)).dataLen x ∨
      inSpan (dataPtr (s2A' 1)) (depSp[1]'(txAccSpecs_length .. ▸ by decide)).dataLen x) := by
  have hD0 : (depSp[0]'(txAccSpecs_length .. ▸ by decide)).dataLen = 168 :=
    congrArg SerializedAccSpec.dataLen (s2_sp_get (by decide))
  have hD1 : (depSp[1]'(txAccSpecs_length .. ▸ by decide)).dataLen = 136 :=
    congrArg SerializedAccSpec.dataLen (s2_sp_get (by decide))
  intro x hx
  change sW.mem x = (serializeLinkedInsTx rChain1 rMetasDep rSgDep rIxDep fModProg fCoreProg).mem x
  rw [s2_fast_eq]
  refine hFr x fun hS => hx ?_
  simpa only [show dataPtr (s2A' 0) = dataPtr (s2A 0) from by rw [s2A', s2_dep_sp],
    show dataPtr (s2A' 1) = dataPtr (s2A 1) from by rw [s2A', s2_dep_sp], hD0, hD1] using hS
private theorem s2SlotB {m wMem : Ptr → UInt8} (hm : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → m a = s2PostPreMem a)
    (hw : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → wMem a = s2PostPreMem a) {sW : SvmState} (hW : sW.mem = wMem)
    (pI : Ptr) (k : Nat) (spec : SerializedAccSpec) (pcs : List BufPiece) (n : Nat)
    (hNd : spec.isDup = false := by decide) (hSz : spec.dataLen.toNat = n := by decide)
    (hOk : ACC_MEM_LO.toNat ≤ (s2A k + ABI.accDataLenOffset).toNat ∧
      (s2A k + ABI.accDataLenOffset).toNat + 8 ≤ 2 ^ 64 ∧ memReadU64 s2PostPreMem (s2A k + ABI.accDataLenOffset) =
      spec.dataLen ∧ ACC_MEM_LO.toNat ≤ (dataPtr (s2A k)).toNat ∧ (dataPtr (s2A k)).toNat + n < 2 ^ 64 ∧
      (List.range n).all (fun d => s2PostPreMem (dataPtr (s2A k) + UInt64.ofNat d) == readPieces pcs d) = true := by
      decide +kernel) (off : Nat) :
    cpiSlotByte m spec (expectedCpiInfo sW pI (s2A k)) off = fastSlotByte spec pcs n off := by
  obtain ⟨h1, h2, h3, h4, _, h6⟩ := hOk
  have hLen : (expectedCpiInfo sW pI (s2A k)).dataLen = spec.dataLen :=
    (congrArg (memReadU64 · _) hW).trans ((u64_eq hw h1 h2).trans h3)
  unfold cpiSlotByte fastSlotByte
  simp only [hNd, Bool.false_eq_true, ↓reduceIte, hLen, hSz]
  iterate 9 refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  refine ite_congr rfl (fun h => ?_) fun _ => rfl
  rw [hm _ (by
    rw [show (expectedCpiInfo sW pI (s2A k)).dataPtr = dataPtr (s2A k) from rfl, u64_add_ofNat_toNat_noWrap (by omega)]
    exact Nat.le_trans h4 (Nat.le_add_right _ _))]
  exact eq_of_beq (List.all_eq_true.mp h6 (off - 88) (List.mem_range.mpr (by omega)))
private theorem txAccSpecsAux_step (c : Chain) (all : List TxAccMeta) (sg seenRev : List Pubkey)
    (mk : Pubkey) (mw : Bool) (rest : List TxAccMeta) (hN : findKeyIdx mk seenRev.reverse = none) :
    txAccSpecsAux c all sg seenRev (⟨mk, mw⟩ :: rest) =
      { isDup := false, dupIdx := ABI.nonDupMarker, isSigner := if sg.contains mk then 1 else 0,
        isWritable := if metaIsWritable all mk then 1 else 0,
        isExecutable := if (c.acctOrEmpty mk).executable then 1 else 0, key := mk,
        owner := (c.acctOrEmpty mk).owner, lamports := (c.acctOrEmpty mk).lamports,
        dataLen := UInt64.ofNat (c.acctOrEmpty mk).data.size } ::
      txAccSpecsAux c all sg (mk :: seenRev) rest := by
  conv =>
    lhs
    unfold txAccSpecsAux
  simp only [hN]
theorem memReadBytes_at (mem : Ptr → UInt8) (p : Ptr) (n k : Nat) (hk : k < n) :
    (memReadBytes mem p n)[k]? = some (mem (p + UInt64.ofNat k)) := by
  induction n generalizing p k with
  | zero => cases hk
  | succ n ih =>
    cases k with
    | zero => simp [memReadBytes]
    | succ k =>
      simp only [memReadBytes, List.getElem?_cons_succ, ih (p + 1) k (Nat.lt_of_succ_lt_succ hk)]
      rw [u64_add_assoc, show (1 : UInt64) + UInt64.ofNat k = UInt64.ofNat (k + 1) from
        (UInt64.ofNat_add 1 k).symm.trans (congrArg UInt64.ofNat (Nat.add_comm 1 k))]
private theorem rCpi {m : Ptr → UInt8} {rel : Nat} {info : CpiAccountInfo} {ps : List BufPiece}
    {sz : Nat} {accSp : SerializedAccSpec}
    {rest1 : List (CpiAccountInfo × SerializedAccSpec)} {rest2 : List (List BufPiece × Nat × SerializedAccSpec)}
    (hH : ∀ off, cpiSlotByte m accSp info off = fastSlotByte accSp ps sz off)
    (hT : ∀ off, readCpiAccsMem m off rest1 = fastReadAccsMem off rest2) :
    readCpiAccsMem m rel ((info, accSp) :: rest1) = fastReadAccsMem rel ((ps, sz, accSp) :: rest2) := by
  unfold readCpiAccsMem fastReadAccsMem
  split
  · exact hH rel
  · exact hT _
private theorem s2_mem_eq {sW sPre : SvmState} {inv : CpiInvocation}
    (hAccPre : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → sPre.mem a = s2PostPreMem a)
    (hAccW : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → sW.mem a = s2PostPreMem a)
    (hRes : resolveCpiInfos sPre.mem inv = some inv.infos) (hSpecs : cpiCalleeAccSpecs sPre.mem inv = s2cSpecs)
    (hDL : inv.dataLen = 9) (hDP : inv.dataPtr = s2Buf + 544)
    (hInfos : inv.infos = expectedCpiInfosList sW s2Infos s2CpiViews)
    (hBr : BytesReady sPre (s2Buf + 544) ([IxOp.depositInsurance] ++ u64ToLeBytes 1000)) :
    marshalCpiCalleeMem fCoreProg sPre.mem inv = s2CoreMem := by
  have hIx9 : ∀ j : Fin 9, ([IxOp.depositInsurance] ++ u64ToLeBytes 1000)[j.1]? =
      some (byteArrayRead rIxCoreDep j.1) := by decide +kernel
  have hAccs (r : Nat) : readCpiAccsMem sPre.mem r (inv.infos.zip s2cSpecs) = fastReadAccsMem r s2cDpairs := by
    rw [hInfos]
    dsimp only [expectedCpiInfosList, s2CpiViews, s2cSpecs, s2cDpairs, List.zip]
    refine rCpi (s2SlotB hAccPre hAccW rfl _ 3 (s2cSpecs[0]) (rDexPieces 4520 1520 3000) 136) fun _ => ?_
    refine rCpi (s2SlotB hAccPre hAccW rfl _ 4 (s2cSpecs[1]) rMkt0Pieces 464) fun _ => ?_
    refine rCpi (s2SlotB hAccPre hAccW rfl _ 2 (s2cSpecs[2]) [] 0) fun _ => ?_
    refine rCpi (s2SlotB hAccPre hAccW rfl _ 5 (s2cSpecs[3]) (rTokPieces fOwnerB 5000) 165) fun _ => ?_
    refine rCpi (s2SlotB hAccPre hAccW rfl _ 6 (s2cSpecs[4]) rMintPieces 82) fun _ => ?_
    refine rCpi (s2SlotB hAccPre hAccW rfl _ 7 (s2cSpecs[5]) (rTokPieces fVaultKey 4520) 165) fun _ => ?_
    refine rCpi (s2SlotB hAccPre hAccW rfl _ 8 (s2cSpecs[6]) [] 0) fun _ => rfl
  funext addr
  unfold marshalCpiCalleeMem s2CoreMem fastSerializeMem
  rw [hRes, hSpecs, hDL, show rIxCoreDep.size = 9 from rfl]
  simp only [Option.getD_some, show s2cSpecs.length = 7 from rfl, show (9 : UInt64).toNat = 9 from rfl]
  by_cases h0 : addr.toNat < ACC_MEM_LO.toNat
  · simp only [h0, ↓reduceIte]
  · simp only [h0, ↓reduceIte]
    by_cases h1 : addr.toNat - ACC_MEM_LO.toNat < 8
    · simp only [h1, ↓reduceIte]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : addr.toNat - ACC_MEM_LO.toNat < 8 + totalAccsBytes s2cSpecs
      · simp only [h2, ↓reduceIte]
        exact hAccs _
      · simp only [h2, ↓reduceIte]
        generalize totalAccsBytes s2cSpecs = ab
        by_cases h3 : addr.toNat - ACC_MEM_LO.toNat < 8 + ab + 8
        · simp only [h3, ↓reduceIte, show (9 : UInt64) = UInt64.ofNat 9 from rfl]
        · simp only [h3, ↓reduceIte]
          by_cases h4 : addr.toNat - ACC_MEM_LO.toNat < 8 + ab + 8 + 9
          · simp only [h4, ↓reduceIte, hDP]
            have hk : addr.toNat - ACC_MEM_LO.toNat - (8 + ab + 8) < 9 := by omega
            have hRd := congrArg (·[addr.toNat - ACC_MEM_LO.toNat - (8 + ab + 8)]?) hBr.2
            rw [show ([IxOp.depositInsurance] ++ u64ToLeBytes 1000).length = 9 from rfl,
              memReadBytes_at _ _ _ _ hk] at hRd
            exact Option.some.inj (hRd.trans (hIx9 ⟨_, hk⟩))
          · simp only [h4, ↓reduceIte]
private theorem s2_bnd_ok : ((decide (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 ≤ 255) && [3, 4, 2, 5, 6, 7, 8].all (fun j =>
    decide ((memReadU64 s2PostPreMem (s2A j + ABI.accDataLenOffset)).toNat + ABI.accStrideRoundAdd.toNat < 2 ^ 64))) &&
    decide (ACC_MEM_LO.toNat + 8 + totalAccsBytes s2cSpecs + 8 + (9 : UInt64).toNat + 32 < 2 ^ 64)) = true := by
  decide +kernel
theorem s2_cpi_marshal :
    let inv := fun sPre => s2CpiLayout.call.inv sPre
    let cMid := fun sW => commitTx rChain1 rMetasDep rSgDep sW
    let k (j : Fin 10) : Pubkey := (rMetasDep[j.1]'j.isLt).key
    let cpiMetas : List TxAccMeta :=
      [⟨k 3, true⟩, ⟨k 4, true⟩, ⟨k ⟨2, by decide⟩, false⟩, ⟨k 5, true⟩, ⟨k 6, false⟩, ⟨k 7, true⟩, ⟨k 8, false⟩]
    ∃ sW sPre,
      s2PreProg s2Fast = .ok (s2Buf, s2Infos, 1000, 1000, 4000, 3000) sPre ∧
      CpiInvokeSpec sW sPre s2CpiLayout.call (s2A 9) ⟨s2Buf + 544, 9⟩ s2CpiEntries s2CpiViews ∧
      (∀ a, ACC_MEM_LO.toNat ≤ a.toNat → sPre.mem a = s2PostPreMem a) ∧
      sW.stackSp = STACK_MEM_HI - 96 ∧ (∀ a, ACC_MEM_LO.toNat ≤ a.toNat → sW.mem a = s2PostPreMem a) ∧
      sPre.cpiBaselineMem = none ∧ sPre.txDataAllocated = 0 ∧ sPre.linkedCalleeProgs = [pubkeyToBytes fCoreProg] ∧
      sPre.cpiHandler = calleeLinkedProgramCpiHandler fCoreProg Core.dispatch defaultCpiHandler ∧
      sPre.callerSlotPrivileges = s2Fast.callerSlotPrivileges ∧
      MemStackOr s2Fast sW (fun x => inSpan (dataPtr (s2A 0)) 168 x ∨ inSpan (dataPtr (s2A 1)) 136 x) ∧
      cpiPrivilegesValid sPre.mem (inv sPre) = true ∧ ([k 3, k 4, k ⟨2, by decide⟩, k 5, k 6, k 7, k 8]).Nodup ∧
      resolveCpiInfos sPre.mem (inv sPre) = some (inv sPre).infos ∧ (inv sPre).infos.length = 7 ∧
      (inv sPre).infos = expectedCpiInfosList sW s2Infos s2CpiViews ∧
      ((inv sPre).infos.map (cpiInfoKey sPre.mem)).Nodup ∧
      (∀ (idx : Fin 7) (hi : idx.1 < (inv sPre).infos.length), cpiMetaAllowsWrite sPre.mem (inv sPre)
        ((inv sPre).infos[idx.1]'hi) = (idx.1 == 0 || idx.1 == 1 || idx.1 == 3 || idx.1 == 5)) ∧
      cpiCalleeAccSpecs sPre.mem (inv sPre) = txAccSpecs (cMid sW) cpiMetas [k ⟨2, by decide⟩] ∧
      txAccSpecs (cMid sW) cpiMetas [k ⟨2, by decide⟩] = s2cSpecs ∧
      marshalCpiCalleeState fCoreProg sPre.mem (inv sPre) = some s2CoreCs ∧
      (∀ a ∈ s2CpiViews, AccWindow a ∧ inAccMem a 88 ∧ (a + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 ∧
        ACC_MEM_LO.toNat ≤ a.toNat ∧ (s2Fast.callerSlotPrivileges (a + ABI.accLamportsOffset)).isSome = true) := by
  obtain ⟨sW, sPre, hProg, hWire, hHdr, hBr, hAccPre, hSpW, hAccW, hBl, hAllocPre, hHndPre, hLnkPre, _, hPrivW, hFr⟩ :=
    s2_preProg_spec
  let inv := s2CpiLayout.call.inv sPre
  have pkK (p : Ptr) (h : ACC_MEM_LO.toNat ≤ p.toNat ∧ p.toNat + 32 ≤ 2 ^ 64 := by decide) := pk_eq hAccW h.1 h.2
  have uK (p : Ptr) (h : ACC_MEM_LO.toNat ≤ p.toNat ∧ p.toNat + 8 ≤ 2 ^ 64 := by decide) := u64_eq hAccW h.1 h.2
  have pkP (p : Ptr) (h : ACC_MEM_LO.toNat ≤ p.toNat ∧ p.toNat + 32 ≤ 2 ^ 64 := by decide) := pk_eq hAccPre h.1 h.2
  have hFr' := s2_dep_fr hFr
  have hV7 : ∀ a ∈ s2CpiViews, AccWindow a ∧ inAccMem a 88 ∧ (a + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 ∧
      ACC_MEM_LO.toNat ≤ a.toNat ∧ (s2Fast.callerSlotPrivileges (a + ABI.accLamportsOffset)).isSome = true := by
    have hD : (s2CpiViews.all fun a => decide (AccWindow a ∧ (STACK_MEM_HI.toNat ≤ a.toNat ∧ a.toNat + 88 < 2 ^ 64) ∧
        (a + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 ∧ ACC_MEM_LO.toNat ≤ a.toNat ∧
        (s2Fast.callerSlotPrivileges (a + ABI.accLamportsOffset)).isSome = true)) = true := by decide
    exact fun a ha => (of_decide_eq_true (List.all_eq_true.mp hD a ha) : AccWindow a ∧ (STACK_MEM_HI.toNat ≤ a.toNat ∧
      a.toNat + 88 < 2 ^ 64) ∧ (a + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 ∧ ACC_MEM_LO.toNat ≤ a.toNat ∧
      (s2Fast.callerSlotPrivileges (a + ABI.accLamportsOffset)).isSome = true)
  have hNodup : (s2CpiViews.map (accKey sW)).Nodup := by
    simp only [s2CpiViews, List.map_cons, List.map_nil, accKey, keyPtr, ← memReadPubkey_eq_readPubkey,
      pkK (s2A 3 + ABI.accKeyOffset), pkK (s2A 4 + ABI.accKeyOffset), pkK (s2A 2 + ABI.accKeyOffset),
      pkK (s2A 5 + ABI.accKeyOffset), pkK (s2A 6 + ABI.accKeyOffset), pkK (s2A 7 + ABI.accKeyOffset),
      pkK (s2A 8 + ABI.accKeyOffset)]
    decide
  have hPrivV : cpiPrivilegesValid sPre.mem inv = true := by
    refine hWire.privileges_unsigned (hSpW ▸ by decide) (fun e he => ?_) (fun a ha => (hV7 a ha).1) hNodup rfl
      (by decide) (fun _ => by
        rw [show inv.metasPtr = sPre.readU64 (s2Buf + 8) from rfl, hHdr.2.2.1]
        decide) fun e he => ?_
    · simp only [s2CpiEntries, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals exact (hV7 _ (by simp [s2CpiViews])).1
    · have hPrivSW : sW.callerSlotPrivileges = s2Fast.callerSlotPrivileges := hWire.privileges.symm.trans hPrivW
      have hWr (j : Nat) (hm : s2A j ∈ s2CpiViews := by simp [s2CpiViews])
          (hw : s2Fast.callerSlotPrivileges (s2A j + ABI.accLamportsOffset) = some (false, true) := by decide) :
          ∃ v ∈ s2CpiViews, accKey sW v = accKey sW (s2A j) ∧
            ((1 : UInt8) ≠ 0 → SplTokenSpecs.accCallerWritable sW v = true) ∧
            ((0 : UInt8) ≠ 0 → SplTokenSpecs.accCallerSigner sW v = true) :=
        ⟨s2A j, hm, rfl, fun _ => by simp [SplTokenSpecs.accCallerWritable, hPrivSW, hw], fun h => absurd rfl h⟩
      simp only [s2CpiEntries, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hWr 3
      · exact hWr 4
      · exact ⟨s2A 2, by simp [s2CpiViews], rfl, fun h => absurd rfl h, fun _ => by
          simp only [SplTokenSpecs.accCallerSigner, hPrivSW,
            show s2Fast.callerSlotPrivileges (s2A 2 + ABI.accLamportsOffset) = some (true, false) by decide]⟩
      · exact hWr 5
      · exact ⟨s2A 6, by simp [s2CpiViews], rfl, fun h => absurd rfl h, fun h => absurd rfl h⟩
      · exact hWr 7
      · exact ⟨s2A 8, by simp [s2CpiViews], rfl, fun h => absurd rfl h, fun h => absurd rfl h⟩
  have hVeq : [s2A' 3, s2A' 4, s2A' 2, s2A' 5, s2A' 6, s2A' 7, s2A' 8] = s2CpiViews := by
    simp only [s2A', s2CpiViews, s2_dep_sp]
  have hWire' : CpiInvokeSpec sW sPre s2CpiLayout.call (s2A' 9) { ptr := s2Buf + 544, len := 9 }
      [(s2A' 3, 1, 0), (s2A' 4, 1, 0), (s2A' 2, 0, 1), (s2A' 5, 1, 0), (s2A' 6, 0, 0), (s2A' 7, 1, 0),
        (s2A' 8, 0, 0)] [s2A' 3, s2A' 4, s2A' 2, s2A' 5, s2A' 6, s2A' 7, s2A' 8] := by
    simp only [s2A', s2_dep_sp]
    exact hWire
  obtain ⟨hNodupK, hRes, hLenI, hInfosEq', hSpecsEq', hWrIdx⟩ := cpi7_specs_bridge s2_dep_bounds (by decide) s2_dep_nd10
    (by decide) (by decide) (j2 := ⟨2, by decide⟩) (by decide) hFr' (hSpW ▸ by decide) hWire' hPrivV
  have hInfosEq : inv.infos = expectedCpiInfosList sW s2Infos s2CpiViews :=
    hInfosEq'.trans (congrArg (expectedCpiInfosList sW s2Infos) hVeq)
  have hNdInfo : (inv.infos.map (cpiInfoKey sPre.mem)).Nodup := by
    rw [hInfosEq]
    simp only [expectedCpiInfosList, s2CpiViews, List.map_cons, List.map_nil, cpiInfoKey, expectedCpiInfo,
      pkP (keyPtr (s2A 3)), pkP (keyPtr (s2A 4)), pkP (keyPtr (s2A 2)), pkP (keyPtr (s2A 5)), pkP (keyPtr (s2A 6)),
      pkP (keyPtr (s2A 7)), pkP (keyPtr (s2A 8))]
    decide
  let cMid := commitTx rChain1 rMetasDep rSgDep sW
  let k (j : Fin 10) : Pubkey := (rMetasDep[j.1]'j.isLt).key
  let cpiMetas : List TxAccMeta :=
    [⟨k 3, true⟩, ⟨k 4, true⟩, ⟨k ⟨2, by decide⟩, false⟩, ⟨k 5, true⟩, ⟨k 6, false⟩, ⟨k 7, true⟩, ⟨k 8, false⟩]
  have hAgree (j : Fin 10) := cMid_slot_agree s2_dep_bounds (by decide) s2_dep_nd10 (by decide) (by decide) hFr' j
  have hTxCpiEq : txAccSpecs cMid cpiMetas [k ⟨2, by decide⟩] = s2cSpecs := by
    have hE (j : Fin 10) (h1 : ACC_MEM_LO.toNat ≤ (ownerPtr (s2A j.1)).toNat ∧
        (ownerPtr (s2A j.1)).toNat + 32 ≤ 2 ^ 64 ∧ ACC_MEM_LO.toNat ≤ (s2A j.1 + ABI.accLamportsOffset).toNat ∧
        (s2A j.1 + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 := by decide) :
        (cMid.acctOrEmpty (k j)).owner = memReadPubkey s2PostPreMem (ownerPtr (s2A j.1)) ∧
        (cMid.acctOrEmpty (k j)).lamports = memReadU64 s2PostPreMem (s2A j.1 + ABI.accLamportsOffset) ∧
        (cMid.acctOrEmpty (k j)).data.size = s2Specs[j.1].dataLen.toNat ∧
        (cMid.acctOrEmpty (k j)).executable = (s2Specs[j.1].isExecutable != 0) := by
      have ha := hAgree j
      simp only [s2_dep_sp] at ha
      exact ⟨ha.2.1.trans (pk_eq hAccW h1.1 h1.2.1), ha.2.2.1.trans (u64_eq hAccW h1.2.2.1 h1.2.2.2),
        ha.2.2.2.1, ha.2.2.2.2.2.1⟩
    rw [txAccSpecs, txAccSpecsAux_step _ _ _ _ _ _ _ rfl, txAccSpecsAux_step _ _ _ _ _ _ _ (by decide),
      txAccSpecsAux_step _ _ _ _ _ _ _ (by decide), txAccSpecsAux_step _ _ _ _ _ _ _ (by decide),
      txAccSpecsAux_step _ _ _ _ _ _ _ (by decide), txAccSpecsAux_step _ _ _ _ _ _ _ (by decide),
      txAccSpecsAux_step _ _ _ _ _ _ _ (by decide)]
    unfold txAccSpecsAux
    simp only [hE 3, hE 4, hE ⟨2, by decide⟩, hE 5, hE 6, hE 7, hE 8]
    decide
  have hSpecsEq : cpiCalleeAccSpecs sPre.mem inv = s2cSpecs := hSpecsEq'.trans hTxCpiEq
  have hMar : marshalCpiCalleeState fCoreProg sPre.mem inv = some s2CoreCs := by
    have hBnd : cpiCalleeMarshalBoundsBool sPre.mem inv = true := by
      unfold cpiCalleeMarshalBoundsBool
      rw [hRes, hInfosEq, hSpecsEq, hWire.dataLen]
      dsimp only [expectedCpiInfosList, expectedCpiInfo, s2CpiViews, List.length_cons, List.length_nil,
        List.all_cons, List.all_nil, Bool.and_true]
      simp only [← memReadU64_eq_readU64, uK (s2A 3 + ABI.accDataLenOffset), uK (s2A 4 + ABI.accDataLenOffset),
        uK (s2A 2 + ABI.accDataLenOffset), uK (s2A 5 + ABI.accDataLenOffset), uK (s2A 6 + ABI.accDataLenOffset),
        uK (s2A 7 + ABI.accDataLenOffset), uK (s2A 8 + ABI.accDataLenOffset)]
      exact s2_bnd_ok
    unfold marshalCpiCalleeState marshalCpiCalleeStateWith
    rw [hBnd, ite_eq_left rfl, s2_mem_eq hAccPre hAccW hRes hSpecsEq hWire.dataLen hWire.dataPtr hInfosEq hBr,
      hSpecsEq, show inv.txDataAllocated = 0 from hAllocPre]
    congr 1
  exact ⟨sW, sPre, hProg, hWire, hAccPre, hSpW, hAccW, hBl, hAllocPre, hLnkPre, hHndPre, hPrivW, hFr,
    hPrivV, hNodupK, hRes, hLenI, hInfosEq, hNdInfo, hWrIdx, hSpecsEq', hTxCpiEq, hMar, hV7⟩
theorem s2_len_ok : s2CpiViews.all (fun v =>
    decide (memReadU64 s2PostPreMem (v + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN)) = true := by decide +kernel
end Percolator.Verify.AbstractInsResolvedExitDepCpi
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsResolvedExitDepCpi."
