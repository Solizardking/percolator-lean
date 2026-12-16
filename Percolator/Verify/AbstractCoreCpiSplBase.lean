import Percolator.Verify.AbstractCoreCpiAlgebra
import Percolator.Verify.AbstractCpiWitnessKit

/-! Core baseline predicates, write-footprint and guard helpers for the shared Core SPL payout tail. -/

namespace Percolator.Verify.AbstractCoreCpiDischarge

open LeanSVM
open LeanSVM.Verify LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.TxForward
open Percolator
open Percolator.Verify.AbstractInsWithdrawExists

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

theorem tokenTransferCheckedSigned_ok_baseline {s t : SvmState} {tok src mint dst auth : AccountView}
    {amt : UInt64} {dec bump : UInt8} {tag : UInt32} {seed : Ptr}
    (h : CPI.tokenTransferCheckedSigned tok src mint dst auth amt dec tag seed bump s = .ok () t)
    (hB : s.cpiBaselineMem.isSome = true) :
    t.cpiBaselineMem = some t.mem := by
  have hDef : CPI.tokenTransferCheckedSigned tok src mint dst auth amt dec tag seed bump s =
      (stackAlloc 104 >>= fun sbuf =>
        storeU64 sbuf 0 src >>= fun _ => storeU64 sbuf 8 mint >>= fun _ =>
        storeU64 sbuf 16 dst >>= fun _ => storeU64 sbuf 24 auth >>= fun _ =>
        storeU32 (sbuf + 32) 0 tag >>= fun _ => storeU8 (sbuf + 32) 4 bump >>= fun _ =>
        storeU64 (sbuf + 40) 0 (sbuf + 32) >>= fun _ => storeU64 (sbuf + 40) 8 4 >>= fun _ =>
        storeU64 (sbuf + 40) 16 seed >>= fun _ => storeU64 (sbuf + 40) 24 32 >>= fun _ =>
        storeU64 (sbuf + 40) 32 (sbuf + 32 + 4) >>= fun _ => storeU64 (sbuf + 40) 40 1 >>= fun _ =>
        storeU64 (sbuf + 88) 0 (sbuf + 40) >>= fun _ => storeU64 (sbuf + 88) 8 3 >>= fun _ =>
        SplTokenSpecs.mirrorExecTransferChecked tok sbuf amt dec (sbuf + 88)) s := rfl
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
    rw [(AbstractCpiWitnessKit.invoke_baseline h33).1]
    simp only [hW64, hW32, hW8, hB, ↓reduceIte]
  · cases h

structure CoreCfgEq (s t : SvmState) : Prop where
  cpi : t.cpiHandler = s.cpiHandler
  alloc : t.txDataAllocated = s.txDataAllocated
  cid : t.callerProgramId = s.callerProgramId
  priv : t.callerSlotPrivileges = s.callerSlotPrivileges
  base : t.cpiBaselineMem = s.cpiBaselineMem
  slots : t.cpiBaselineSlots = s.cpiBaselineSlots
  linked : t.linkedCalleeProgs = s.linkedCalleeProgs

theorem CoreCfgEq.refl (s : SvmState) : CoreCfgEq s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem CoreCfgEq.trans {s t u : SvmState} (h1 : CoreCfgEq s t) (h2 : CoreCfgEq t u) : CoreCfgEq s u :=
  ⟨h2.cpi.trans h1.cpi, h2.alloc.trans h1.alloc, h2.cid.trans h1.cid, h2.priv.trans h1.priv,
    h2.base.trans h1.base, h2.slots.trans h1.slots, h2.linked.trans h1.linked⟩

theorem CoreCfgEq.of_writeU64 {s t : SvmState} {p v : UInt64} (h : CoreCfgEq s t) :
    CoreCfgEq s (t.writeU64 p v) := ⟨h.cpi, h.alloc, h.cid, h.priv, h.base, h.slots, h.linked⟩

private theorem coreWriteFoot_avoids {dex subj base sz subjLen : UInt64}
    (hDex : inAccMem dex 224) (hSubj : inAccMem subj (88 + subjLen.toNat)) (hSubjGe : 408 ≤ subjLen.toNat)
    (hD : dex.toNat + 224 ≤ base.toNat ∨ base.toNat + sz.toNat ≤ dex.toNat + 176)
    (hS : subj.toNat + 88 + subjLen.toNat ≤ base.toNat ∨ base.toNat + sz.toNat ≤ subj.toNat + 176) :
    Avoids base sz (coreWriteFoot dex subj) := by
  have := dataPtr_add_toNat (a := dex) (off := 88) (Nat.lt_of_le_of_lt (by uomega) hDex.2)
  have := dataPtr_add_toNat (a := subj) (off := 88) (Nat.lt_of_le_of_lt (by uomega) hSubj.2)
  rintro x hx (hw | hw)
  all_goals unfold inSpan at hx hw
  all_goals uomega

theorem coreWriteFoot_avoids_sub {dex subj a : AccountView} {sz subjLen : UInt64}
    (hDex : inAccMem dex 224) (hSubj : inAccMem subj (88 + subjLen.toNat)) (hSubjGe : 408 ≤ subjLen.toNat)
    (dD : spansDisjoint dex 224 a sz) (dS : spansDisjoint subj (88 + subjLen) a sz) :
    Avoids a sz (coreWriteFoot dex subj) := by
  have := u64_add_toNat_noWrap (a := 88) (b := subjLen) (Nat.lt_of_le_of_lt (by uomega) hSubj.2)
  exact coreWriteFoot_avoids hDex hSubj hSubjGe (dD.imp (fun _ => by uomega) (fun _ => by uomega))
    (dS.imp (fun _ => by uomega) (fun _ => by uomega))

theorem coreWriteFoot_avoids_dexPrefix {dex subj base sz subjLen : UInt64}
    (hDex : inAccMem dex 224) (hLo : dex.toNat ≤ base.toNat) (hHi : base.toNat + sz.toNat ≤ dex.toNat + 176)
    (hSubj : inAccMem subj (88 + subjLen.toNat)) (hSubjGe : 408 ≤ subjLen.toNat)
    (dDS : spansDisjoint dex 224 subj (88 + subjLen)) :
    Avoids base sz (coreWriteFoot dex subj) := by
  have := u64_add_toNat_noWrap (a := 88) (b := subjLen) (Nat.lt_of_le_of_lt (by uomega) hSubj.2)
  exact coreWriteFoot_avoids hDex hSubj hSubjGe (Or.inr hHi)
    (dDS.symm.imp (fun _ => by uomega) (fun _ => by uomega))

theorem readU64_of_accKeep {sW s : SvmState} {base sz off : UInt64}
    (hKeep : AccMemUnchanged sW s base sz) (hNW : base.toNat + sz.toNat ≤ 2 ^ 64)
    (hFit : off.toNat + 8 ≤ sz.toNat) :
    memReadU64 sW.mem (base + off) = memReadU64 s.mem (base + off) := by
  have := u64_add_toNat_noWrap (a := base) (b := off) (by uomega)
  refine CpiCommitAuto.memReadU64_eq_of_8bytes fun k hk => ?_
  have := add_ofNat_eq (b := base + off) (n := 8) (by uomega) hk
  exact hKeep _ ⟨by uomega, by uomega⟩

theorem core_checkOwnedMagic_ok {acc : AccountView} {progId : Ptr} {exactLen : UInt64} {magic : UInt32}
    {err : UInt64} {s : SvmState} (hO : accOwner s acc = readPubkey s progId)
    (hL : s.readU64 (acc + ABI.accDataLenOffset) = exactLen) (hM : s.readU32 (AccountView.dataPtr acc + 0) = magic) :
    LeanSVM.Verify.checkOwnedMagic acc progId exactLen magic err s = .ok () s :=
  bind_step (fwd_checkOwned acc progId exactLen s hO hL).run
    (fwd_checkMagic acc magic err s (by simpa only [u64_add_0] using! hM)).run

theorem core_checkDexVaultAndMint_ok {dex mint vaultPda tokProg : AccountView} {s : SvmState}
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
    (bind_step ((AbstractVaultSpecs.kernel_checkToken_iff _ _ _).mpr ⟨Or.inl hTok, rfl⟩)
    (bind_step ((requireKeyEq_ok_iff ..).mpr ⟨hMint, rfl⟩)
    (bind_step ((requireKeyEq_ok_iff ..).mpr ⟨hVault, rfl⟩)
    (bind_step ((requireKeyEq_ok_iff ..).mpr ⟨hMintOwn, rfl⟩)
      ((requireKeyEq_ok_iff ..).mpr ⟨hVaultOwn, rfl⟩)))))))

theorem core_pubkeyIsZero_false {p : Ptr} {s : SvmState} (h : readPubkey s p ≠ Pubkey.zero) :
    Core.Kernels.pubkeyIsZero p s = .ok false s :=
  (fwd_pubkeyIsZero_false p s h).run

theorem avoids_transferBalanceWrites {a vaultPda destTok p sz aSz : UInt64}
    (hV : inAccMem vaultPda 253) (hD : inAccMem destTok 253)
    (hSub : a.toNat ≤ p.toNat ∧ p.toNat + sz.toNat ≤ a.toNat + aSz.toNat)
    (dV : spansDisjoint a aSz vaultPda 253) (dD : spansDisjoint a aSz destTok 253) :
    Avoids p sz (transferBalanceWrites vaultPda destTok) := by
  have := dataPtr_add_toNat (a := vaultPda) (off := 64) (Nat.lt_of_le_of_lt (by uomega) hV.2)
  have := dataPtr_add_toNat (a := destTok) (off := 64) (Nat.lt_of_le_of_lt (by uomega) hD.2)
  rintro x hx (hw | hw)
  all_goals unfold inSpan at hx hw
  all_goals rcases dV, dD with ⟨_ | _, _ | _⟩
  all_goals uomega

end Percolator.Verify.AbstractCoreCpiDischarge

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreCpiDischarge."
