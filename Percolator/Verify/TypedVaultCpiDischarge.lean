import Percolator.Verify.TypedCoreCpiDischarge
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


/-!
Part 2 of #101: compiled Core collateral withdrawal, committed payment,
and composition with the flat vault withdrawal proof.
-/
namespace Percolator.Verify.TypedVaultCpiDischarge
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

open Percolator.Verify.TypedCoreCpiDischarge
open Percolator.PercolatorVault

/-- Caller memory facts for op 7. Here `mkt` is the vault portfolio and `pool` its PDA authority. -/
structure CoreVaultCpiPremises (s : SvmState)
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
  mktLen : s.readU64 (mkt + ABI.accDataLenOffset) = PflOff.size
  mktMagic : s.readU32 (AccountView.dataPtr mkt + PflOff.magic) = MAGIC_PORTFOLIO
  mktDex : accKey s dex = readPubkey s (AccountView.dataPtr mkt + PflOff.dex)
  authEq : accKey s pool = readPubkey s (AccountView.dataPtr mkt + PflOff.owner)
  amtPos : amount > 0
  capGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr mkt + PflOff.capital)).toNat
  totGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat
  flat : ∀ j : Fin 8, s.mem (AccountView.dataPtr mkt + 144 + UInt64.ofNat j.val * 104) = 0
  imZero : s.readU64 (AccountView.dataPtr mkt + PflOff.totalIm) = 0
  lockedZero : s.readU64 (AccountView.dataPtr mkt + PflOff.totalLockedMm) = 0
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


private theorem dataPtr_add_toNat {a off : UInt64} (h : a.toNat + 88 + off.toNat < 2 ^ 64) :
    (AccountView.dataPtr a + off).toNat = a.toNat + 88 + off.toNat := by
  have hD := dataPtr_toNat_of_lt (a := a) (by omega)
  rw [u64_add_toNat_noWrap (by omega), hD]

private theorem cpi7_vault_slot_reads {s u : SvmState}
    {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView} {amount : UInt64} {cs : SvmState}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (P : CoreVaultCpiPremises s percProg dex mkt pool destTok mint vault tokProg amount)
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

private theorem cpi7_vault_spl_facts {s u : SvmState}
    {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView} {amount : UInt64} {cs : SvmState}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (P : CoreVaultCpiPremises s percProg dex mkt pool destTok mint vault tokProg amount)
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
  obtain ⟨dx8, _, _, dxPk⟩ := cpi7_vault_slot_reads hHi P wire hM 0 (by decide) rfl hIAll.1 P.dexLen
  obtain ⟨dt8, dt32, dt64, dtPk⟩ := cpi7_vault_slot_reads hHi P wire hM 3 (by decide) rfl hIAll.2.2.2.1 P.destSz
  obtain ⟨mt8, _, _, _⟩ := cpi7_vault_slot_reads hHi P wire hM 4 (by decide) rfl hIAll.2.2.2.2.1 P.mintSz
  obtain ⟨vl8, vl32, vl64, vlPk⟩ := cpi7_vault_slot_reads hHi P wire hM 5 (by decide) rfl hIAll.2.2.2.2.2.1 P.vaultSz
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

private theorem cpi7_vault_hdr_keep {calleeId : Pubkey} {u : SvmState} {inv : CpiInvocation}
    {cs cs' : SvmState} {mCashOff dTotOff : UInt64}
    (hM : marshalCpiCalleeState calleeId u.mem inv = some cs)
    (hSLen : (cpiCalleeAccSpecs u.mem inv).length = 7)
    (hStr88 : ∀ k (hk : k < 7),
      88 ≤ ((cpiCalleeAccSpecs u.mem inv)[k]'(hSLen.symm ▸ hk)).stride.toNat)
    (hDisjSlot : ∀ {i j : Nat} (hi : i < 7) (hj : j < 7) (_hne : i ≠ j) {lenI lenJ : UInt64},
      88 + lenI.toNat ≤ ((cpiCalleeAccSpecs u.mem inv)[i]'(hSLen.symm ▸ hi)).stride.toNat →
      88 + lenJ.toNat ≤ ((cpiCalleeAccSpecs u.mem inv)[j]'(hSLen.symm ▸ hj)).stride.toNat →
      spansDisjoint (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) i) (88 + lenI)
        (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) j) (88 + lenJ))
    (hS0 : 88 + DexOff.size.toNat ≤ ((cpiCalleeAccSpecs u.mem inv)[0]'(hSLen.symm ▸ (by decide))).stride.toNat)
    (hS1 : 88 + PflOff.size.toNat ≤ ((cpiCalleeAccSpecs u.mem inv)[1]'(hSLen.symm ▸ (by decide))).stride.toNat)
    (hS3 : 88 + (165 : UInt64).toNat ≤ ((cpiCalleeAccSpecs u.mem inv)[3]'(hSLen.symm ▸ (by decide))).stride.toNat)
    (hS5 : 88 + (165 : UInt64).toNat ≤ ((cpiCalleeAccSpecs u.mem inv)[5]'(hSLen.symm ▸ (by decide))).stride.toNat)
    (_hm1 : 88 ≤ mCashOff.toNat) (hm2 : mCashOff.toNat + 8 ≤ PflOff.size.toNat)
    (_hd1 : 88 ≤ dTotOff.toNat) (hd2 : dTotOff.toNat + 8 ≤ DexOff.size.toNat)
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
  intro k hk slot
  have hv := marshalCpiCalleeState_valid_input hM
  have hNoW := hv.noWrap
  have hLim : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hSlotMem : ∀ (j : Nat) (hj : j < 7) (len : UInt64),
      88 + len.toNat ≤ ((cpiCalleeAccSpecs u.mem inv)[j]'(hSLen.symm ▸ hj)).stride.toNat →
      inAccMem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) j) (88 + len.toNat) := fun j hj len hLe => by
    have hP := hv.accPtr_toNat (Nat.le_of_lt (hSLen.symm ▸ hj))
    have hTot := accOffsetNat_add_stride_le_total (hSLen.symm ▸ hj)
    exact ⟨by omega, by omega⟩
  have hSlotK := hSlotMem k hk 0 (hStr88 k hk)
  have hAvData : ∀ (j : Nat) (hj : j < 7) (len off : UInt64),
      88 + len.toNat ≤ ((cpiCalleeAccSpecs u.mem inv)[j]'(hSLen.symm ▸ hj)).stride.toNat →
      off.toNat + 8 ≤ len.toNat →
      ∀ x : Ptr, slot.toNat ≤ x.toNat → x.toNat < slot.toNat + 88 →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) j) + off) 8 x :=
    fun j hj len off hSj hFit x hx1 hx2 hw => by
      have hJ := hSlotMem j hj len hSj
      have hOff := dataPtr_add_toNat (a := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) j) (off := off) (by
        have := hJ.2
        omega)
      unfold inSpan at hw
      by_cases hEq : k = j
      · subst hEq
        dsimp only [slot] at hx1 hx2
        omega
      · have hd := hDisjSlot hk hj hEq (show 88 + (0 : UInt64).toNat ≤ _ from hStr88 k hk) hSj
        have hEqL : (88 + len).toNat = 88 + len.toNat := u64_add_toNat_noWrap (by
          have := hJ.2
          omega)
        have hEq0 : (88 + (0 : UInt64)).toNat = 88 := rfl
        unfold spansDisjoint at hd
        rw [hEq0, hEqL] at hd
        dsimp only [slot] at hx1 hx2
        rcases hd with hl | hr
        all_goals omega
  have hAvHdr : ∀ x : Ptr, slot.toNat ≤ x.toNat → x.toNat < slot.toNat + 88 →
      cs'.mem x = cs.mem x := fun x hx1 hx2 => by
    refine hFr x fun hSR => ?_
    rcases hSR with hStk | (hw | hw | hw | (hw | hw))
    · have := hSlotK.1
      dsimp only [slot] at hx1
      omega
    · exact hAvData 1 (by decide) PflOff.size mCashOff hS1 hm2 x hx1 hx2 hw
    · exact hAvData 0 (by decide) DexOff.size dTotOff hS0 hd2 x hx1 hx2 hw
    · exact hAvData 0 (by decide) DexOff.size DexOff.vaultBalance hS0 (by decide) x hx1 hx2 hw
    · exact hAvData 5 (by decide) 165 64 hS5 (by decide) x hx1 hx2 hw
    · exact hAvData 3 (by decide) 165 64 hS3 (by decide) x hx1 hx2 hw
  have hSlotNW : slot.toNat + 88 < 2 ^ 64 := hSlotK.2
  have hSOf (off : UInt64) (ho : off.toNat ≤ 80) : (slot + off).toNat = slot.toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  have hRd (off : UInt64) (ho : off.toNat ≤ 80) :
      cs'.readU64 (slot + off) = cs.readU64 (slot + off) := by
    have hO := hSOf off ho
    refine readU64_eq_of_memEqRange (by omega) fun x hx => ?_
    unfold inSpan at hx
    exact hAvHdr x (by omega) (by omega)
  refine ⟨hRd ABI.accLamportsOffset (by decide), hRd ABI.accDataLenOffset (by decide), fun m hm => ?_⟩
  have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have hS40 := hSOf ABI.accOwnerOffset (by decide)
  have hSm : (slot + ABI.accOwnerOffset + UInt64.ofNat m).toNat = slot.toNat + 40 + m := by
    rw [u64_add_ofNat_toNat_noWrap (by omega), hS40, h40]
  exact hAvHdr _ (by omega) (by omega)

private theorem cpi7_vault_dispatch {s u : SvmState}
    {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView} {amount : UInt64} {cs : SvmState}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (P : CoreVaultCpiPremises s percProg dex mkt pool destTok mint vault tokProg amount)
    (hIxLen : ix.len = 9)
    (wire : CpiInvokeSpec s u call percProg ix
      [(dex, 1, 0), (mkt, 1, 0), (pool, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vault, 1, 0), (tokProg, 0, 0)]
      [dex, mkt, pool, destTok, mint, vault, tokProg])
    (hBytes : memReadBytes u.mem (call.inv u).dataPtr 9 = [IxOp.withdrawCollateral] ++ u64ToLeBytes amount)
    (hPriv : cpiPrivilegesValid u.mem (call.inv u) = true)
    (hM : marshalCpiCalleeState (accKey s percProg) u.mem (call.inv u) = some cs)
    (hSpl : CoreSplFacts cs
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 0)
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 6)
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 5)
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 4)
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 3) amount) :
    ∃ cs', Core.dispatch ACC_MEM_LO cs = .ok () cs' ∧
      cs'.readU64 (AccountView.dataPtr
        (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1) + PflOff.capital) =
        cs.readU64 (AccountView.dataPtr
          (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1) + PflOff.capital) - amount ∧
      splBalance cs' (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 5) =
        splBalance cs (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 5) - amount ∧
      splBalance cs' (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 3) =
        splBalance cs (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 3) + amount ∧
      GateWords cs'.readU64 (AccountView.dataPtr
        (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1)) ∧
      (cs.cpiBaselineMem.isSome = true → cs'.cpiBaselineMem = some cs'.mem) ∧
      (∀ k, k < 7 →
        let slot := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k
        cs'.readU64 (slot + ABI.accLamportsOffset) = cs.readU64 (slot + ABI.accLamportsOffset) ∧
        cs'.readU64 (slot + ABI.accDataLenOffset) = cs.readU64 (slot + ABI.accDataLenOffset) ∧
        (∀ m : Nat, m < 32 → cs'.mem (slot + ABI.accOwnerOffset + UInt64.ofNat m) =
          cs.mem (slot + ABI.accOwnerOffset + UInt64.ofNat m))) := by
  let inv := call.inv u
  let specs := cpiCalleeAccSpecs u.mem inv
  let c0 := accPtr ACC_MEM_LO specs 0
  let c1 := accPtr ACC_MEM_LO specs 1
  let c3 := accPtr ACC_MEM_LO specs 3
  let c5 := accPtr ACC_MEM_LO specs 5
  have hWins : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], AccWindow a := fun a ha =>
    AccWindow.of_inAccMem88 (P.mems a ha)
  have hv := marshalCpiCalleeState_valid_input hM
  obtain ⟨hSLen, hIAll, hSlotSpan, hSlotStr, hDisjSlot, hStr88⟩ :=
    cpi7_slot_str_disj hHi hWins P.nodup hM wire
  obtain ⟨hND, hKeys, hOwns, hLens, hW0, hW1, _, _, hSg2, _, _, _⟩ :=
    cpi7_valid_slot_meta wire hHi hWins P.nodup hPriv hM
  obtain ⟨hPix, _, hUnp⟩ := valid7_parse_and_unpack hv hSLen (fun k => (hND k).2)
  have hInvLen : (call.inv u).dataLen = 9 := wire.dataLen.trans hIxLen
  rw [hInvLen] at hPix hUnp
  obtain ⟨hOp, hAmt⟩ := cpi7_ix_read wire hInvLen hBytes hM
  have hFields := marshalCpiCalleeState_fields hM
  obtain ⟨_, dx32, dx64, dxPk⟩ := cpi7_vault_slot_reads hHi P wire hM 0 (by decide) rfl hIAll.1 P.dexLen
  obtain ⟨pf8, pf32, pf64, pfPk⟩ := cpi7_vault_slot_reads hHi P wire hM 1 (by decide) rfl hIAll.2.1 P.mktLen
  have hPidEq : readPubkey cs (afterAccsPtr ACC_MEM_LO specs + 8 + 9) = accKey s percProg := by
    have h := marshalCpiCalleeState_progId hM
    rwa [wire.dataLen, hIxLen] at h
  have hS0 := hSlotStr 0 (by decide) dex DexOff.size rfl P.dexLen
  have hS1 := hSlotStr 1 (by decide) mkt PflOff.size rfl P.mktLen
  have hS3 := hSlotStr 3 (by decide) destTok 165 rfl P.destSz
  have hS4 := hSlotStr 4 (by decide) mint 82 rfl P.mintSz
  have hS5 := hSlotStr 5 (by decide) vault 165 rfl P.vaultSz
  have hSp1 : inAccMem c1 (88 + PflOff.size.toNat) := hSlotSpan 1 (by decide) PflOff.size hS1
  have hH : CoreCollateralHyps cs ACC_MEM_LO c0 c1 (accPtr ACC_MEM_LO specs 2) c3 (accPtr ACC_MEM_LO specs 4)
      c5 (accPtr ACC_MEM_LO specs 6) (accPtr ACC_MEM_LO specs 7) 0
      ⟨afterAccsPtr ACC_MEM_LO specs + 8, 9⟩ (afterAccsPtr ACC_MEM_LO specs + 8 + 9) amount :=
    { spl := hSpl, parse := hUnp, pflSpan := hSp1
      disjDP := hDisjSlot (by decide) (by decide) (by decide) hS0 hS1
      disjPV := hDisjSlot (by decide) (by decide) (by decide) hS1 hS5
      disjPM := hDisjSlot (by decide) (by decide) (by decide) hS1 hS4
      disjPD := hDisjSlot (by decide) (by decide) (by decide) hS1 hS3
      disjPT := hDisjSlot (by decide) (by decide) (by decide) hS1
        (show 88 + (0 : UInt64).toNat ≤ _ from hStr88 6 (by decide))
      ixLen := UInt64.le_refl 9, amtLoad := hAmt, amtPos := P.amtPos
      ownerSig := hSg2, dexWr := hW0, pflWr := hW1
      dexOwn := (hOwns.1.trans P.dexOwn).trans hPidEq.symm, dexLen := hLens.1.trans P.dexLen
      dexMagic := (dx32 DexOff.magic (by decide)).trans P.dexMagic
      pflOwn := (hOwns.2.1.trans P.mktOwn).trans hPidEq.symm, pflLen := hLens.2.1.trans P.mktLen
      pflMagic := (pf32 PflOff.magic (by decide)).trans P.mktMagic
      pflDex := (hKeys.1.trans P.mktDex).trans (pfPk PflOff.dex (by decide)).symm
      pflOwner := (hKeys.2.2.1.trans P.authEq).trans (pfPk PflOff.owner (by decide)).symm
      tokND := (hND 6).1, mintND := (hND 4).1, vaultND := (hND 5).1
      tokId := hKeys.2.2.2.2.2.2.trans P.tokId
      dexMint := (hKeys.2.2.2.2.1.trans P.dexMint).trans (dxPk DexOff.quoteMint (by decide)).symm
      dexVault := (hKeys.2.2.2.2.2.1.trans P.dexVault).trans (dxPk DexOff.vaultPda (by decide)).symm
      destNeVault := hSpl.destNeVault
      capGe := (pf64 PflOff.capital (by decide)).symm ▸ P.capGe
      noOvTot := by
        rw [pf64 PflOff.capital (by decide), pf64 PflOff.totalLockedMm (by decide), P.lockedZero]
        have := UInt64.toNat_lt (s.readU64 (AccountView.dataPtr mkt + PflOff.capital))
        simp only [UInt64.toNat_zero]
        omega
      imOk := by
        rw [pf64 PflOff.totalIm (by decide), P.imZero]
        exact Nat.zero_le _
      totCapGe := (dx64 DexOff.totalCapital (by decide)).symm ▸ P.totGe
      vBalGe := (dx64 DexOff.vaultBalance (by decide)).symm ▸ P.vBalGe
      room := ⟨by
          rw [hFields.2.2.1]
          decide, hFields.2.2.1.symm ▸ Nat.le_refl _⟩
      align := hFields.2.2.1.symm ▸ (by decide : STACK_MEM_HI.toNat % 8 = 0)
      baseOk := cpi7_baseline_ok wire hHi hWins P.nodup hPriv hM P.dexOwn P.mktOwn P.dexLen P.mktLen (by decide) }
  have hFlat : ∀ j : UInt64, j.toNat < 8 →
      cs.mem (Core.Kernels.legPtrAt (AccountView.dataPtr c1) j + LegOff.active) = 0 ∨
      cs.mem (Core.Kernels.legPtrAt (AccountView.dataPtr c1) j + LegOff.side) = SIDE_FLAT := fun j hj => by
    left
    have jEq : UInt64.ofNat j.toNat = j := UInt64.ofNat_toNat
    have hMsz : PflOff.size.toNat = 976 := rfl
    have offFit : (144 + j * 104 : UInt64).toNat + 1 ≤ PflOff.size.toNat := by
      simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, hMsz]
      rw [Nat.mod_eq_of_lt (by omega : j.toNat * 104 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
      omega
    have eq1 : Core.Kernels.legPtrAt (AccountView.dataPtr c1) j + LegOff.active =
        AccountView.dataPtr c1 + (144 + j * 104) := by
      simp [Core.Kernels.legPtrAt, slotAddr, PortfolioHeader.size, Leg.size, LegOff.active, u64_add_assoc]
    rw [eq1, pf8 _ offFit]
    simpa only [jEq, u64_add_assoc] using P.flat ⟨j.toNat, hj⟩
  obtain ⟨cs', run, cap, _, _, vb, db, fr, bs⟩ := core_dispatch_withdrawCollateral_flat hPix hOp hH hFlat
  have hdr := cpi7_vault_hdr_keep hM hSLen hStr88
    (fun {_ _} hi hj hne {_ _} hLI hLJ => hDisjSlot hi hj hne hLI hLJ)
    hS0 hS1 hS3 hS5 (mCashOff := PflOff.capital) (dTotOff := DexOff.totalCapital)
    (by decide) (by decide) (by decide) (by decide) fr
  have gate : GateWords cs'.readU64 (AccountView.dataPtr c1) := by
    change inAccMem c1 1064 at hSp1
    have ds : inAccMem c0 224 := hSpl.dexSpan
    have vs : inAccMem c5 253 := hSpl.vaultSpan
    have ts : inAccMem c3 253 := hSpl.destSpan
    have pLo := hSp1.1
    have pHi := hSp1.2
    have dHi := ds.2
    have vHi := vs.2
    have tHi := ts.2
    have pDat := dataPtr_toNat_of_lt (a := c1) (by omega)
    have dDat := dataPtr_toNat_of_lt (a := c0) (by omega)
    have vDat := dataPtr_toNat_of_lt (a := c5) (by omega)
    have tDat := dataPtr_toNat_of_lt (a := c3) (by omega)
    have dp : spansDisjoint c0 224 c1 1064 := hH.disjDP
    have pv : spansDisjoint c1 1064 c5 253 := hH.disjPV
    have pd : spansDisjoint c1 1064 c3 253 := hH.disjPD
    have kept (off : UInt64) (ho : off = PflOff.totalIm ∨ off = PflOff.totalLockedMm) :
        cs'.readU64 (AccountView.dataPtr c1 + off) = cs.readU64 (AccountView.dataPtr c1 + off) := by
      apply readU64_outside_writes fr
      · rcases ho with rfl | rfl
        all_goals exact inAccMem_sub (show inAccMem (AccountView.dataPtr c1) 976 from ⟨by omega, by omega⟩) (by decide)
      · intro x hx hw
        rcases ho with rfl | rfl
        all_goals
          change inSpan (AccountView.dataPtr c1 + PflOff.capital) 8 x ∨
            inSpan (AccountView.dataPtr c0 + DexOff.totalCapital) 8 x ∨
            inSpan (AccountView.dataPtr c0 + DexOff.vaultBalance) 8 x ∨
            transferBalanceWrites c5 c3 x at hw
          simp only [transferBalanceWrites, inSpan, PflOff.capital, PflOff.totalIm, PflOff.totalLockedMm,
            DexOff.totalCapital, DexOff.vaultBalance, PortfolioHeader.capitalOff, PortfolioHeader.totalImOff,
            PortfolioHeader.totalLockedMmOff, Dex.totalCapitalOff, Dex.vaultBalanceOff,
            UInt64.toNat_add, UInt64.reduceToNat, pDat, dDat, vDat, tDat, spansDisjoint] at hx hw dp pv pd
          omega
    have im : cs'.readU64 (AccountView.dataPtr c1 + PflOff.totalIm) = 0 :=
      (kept _ (Or.inl rfl)).trans ((pf64 _ (by decide)).trans P.imZero)
    have lm : cs'.readU64 (AccountView.dataPtr c1 + PflOff.totalLockedMm) = 0 :=
      (kept _ (Or.inr rfl)).trans ((pf64 _ (by decide)).trans P.lockedZero)
    refine ⟨Or.inl im, ?_⟩
    rw [lm]
    simp only [UInt64.toNat_zero, Nat.add_zero]
    exact UInt64.toNat_lt _
  exact ⟨cs', run, cap, vb, db, gate, bs, hdr⟩

/-- Read a writable account word from the linked callee's committed proposal. -/
theorem committed_word {s u cs cs' : SvmState} {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    {percProg dex pfl auth destTok mint vault tokProg : AccountView} {amount : UInt64}
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (P : CoreVaultCpiPremises s percProg dex pfl auth destTok mint vault tokProg amount)
    (wire : CpiInvokeSpec s u call percProg ix
      [(dex, 1, 0), (pfl, 1, 0), (auth, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vault, 1, 0), (tokProg, 0, 0)]
      [dex, pfl, auth, destTok, mint, vault, tokProg])
    (hm : marshalCpiCalleeState (accKey s percProg) u.mem (call.inv u) = some cs)
    (priv : cpiPrivilegesValid u.mem (call.inv u) = true)
    (k : Nat) (hk : k < 7) (v : AccountView)
    (idx : [dex, pfl, auth, destTok, mint, vault, tokProg][k]? = some v)
    (kw : k = 0 ∨ k = 1 ∨ k = 3 ∨ k = 5)
    (off : UInt64) (fit : off.toNat + 8 ≤ (s.readU64 (v + ABI.accDataLenOffset)).toNat) :
    memReadU64 (commitCpiCalleeWritable u.mem (call.inv u) cs') (v.dataPtr + off) =
      cs'.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k) + off) := by
  have wins : ∀ a ∈ [dex, pfl, auth, destTok, mint, vault, tokProg], AccWindow a :=
    fun a ha => AccWindow.of_inAccMem88 (P.mems a ha)
  obtain ⟨res, len, _, nd, infos⟩ := cpi7_resolve_positional wire hi wins P.nodup
  obtain ⟨sh, dj, _⟩ := cpi7_views_geom hi P.mems P.lens P.slotsDisj wire len infos
  have ki : k < (call.inv u).infos.length := by omega
  have iw : cpiMetaAllowsWrite u.mem (call.inv u) ((call.inv u).infos[k]'ki) = true := by
    have metas := wire.metas
    rcases kw with rfl | rfl | rfl | rfl
    all_goals
      apply cpi7_slot_allows_write wire hi wins P.nodup priv (by decide)
      · rw [metas]
        rfl
      · rw [infos]
        rfl
  have rb := (commitCpiCalleeWritable_slot_readback (cs' := cs')
    (views := [dex, pfl, auth, destTok, mint, vault, tokProg]) hm res
    (by simpa using len) nd sh dj ki iw).2.2.2.2
  have ve : [dex, pfl, auth, destTok, mint, vault, tokProg][k]'hk = v :=
    Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans idx)
  have dp : ((call.inv u).infos[k]'ki).dataPtr = v.dataPtr := by rw [(sh k ki).dataEq, ve]
  have dl : ((call.inv u).infos[k]'ki).dataLen = s.readU64 (v + ABI.accDataLenOffset) := by
    have get := (List.getElem?_eq_getElem ki).symm.trans (congrArg (·[k]?) infos)
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at idx
      subst v
      rw [Option.some.inj get]
      rfl
  apply memReadU64_eq_of_8bytes_ptrs
  intro j hj
  have add (p : UInt64) : p + off + UInt64.ofNat j = p + UInt64.ofNat (off.toNat + j) := by
    rw [u64_add_assoc, UInt64.ofNat_add, UInt64.ofNat_toNat]
  rw [add, add, ← dp]
  exact rb (off.toNat + j) (by
    rw [dl]
    omega)

/-- Account words are unchanged by the caller's stack marshalling. -/
theorem wire_word {s u : SvmState} {call : CpiCallArgs} {program : AccountView} {ix : LeanSVM.ByteSlice}
    {entries : List (AccountView × UInt8 × UInt8)} {views : List AccountView}
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (wire : CpiInvokeSpec s u call program ix entries views)
    {p : Ptr} (mem : inAccMem p 8) : memReadU64 u.mem p = s.readU64 p := by
  rw [memReadU64_eq_readU64 u]
  exact readU64_eq_of_memEqRange (by
    have := mem.2
    omega) fun x hx => wire.above x (by
    unfold inSpan at hx
    have := mem.1
    omega)

private theorem vault_commit_tail {s u : SvmState} {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView}
    {fallback : VerifyCpiHandler} {cs cs' : SvmState}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hProgMem : inAccMem percProg 88)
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
      s.txDataAllocated + cpiTotalDataIncrease u.mem prop (call.inv u) (call.inv u).infos ≤ MAX_TX_DATA_ALLOC ∧
      prop = commitCpiCalleeWritable u.mem (call.inv u) cs' := by
  have hWins : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], AccWindow a := fun a ha =>
    AccWindow.of_inAccMem88 (hMems a ha)
  obtain ⟨hRes, hLenI, hSpecs, hNdI, hInfos⟩ := cpi7_resolve_positional wire hHi hWins hNodup
  obtain ⟨hND, _, _, _, _, _, _, _, _, _, _, _⟩ := cpi7_valid_slot_meta wire hHi hWins hNodup hPriv hM
  have hInfoMax : ∀ info ∈ (call.inv u).infos, info.dataLen ≤ MAX_ACCOUNT_DATA_LEN := fun info hMem => by
    have hIn : info ∈ expectedCpiInfosList s call.infosPtr
        [dex, mkt, pool, destTok, mint, vault, tokProg] := hInfos ▸ hMem
    simp only [expectedCpiInfosList, List.mem_cons, List.mem_nil_iff, or_false] at hIn
    rcases hIn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact (hLens _ (by simp)).2
  have hDiff := cpi7_diff_ok hM hRes hLenI hSpecs (fun k => (hND k).2) hInfoMax hBs fun k hk => (hUnch k hk).2.1
  have hCalOk := cpi7_callee_succeeds hHi hProgMem hHandler wire hPriv hM hDisp hDiff
  obtain ⟨hSh, hDisjViews, hOrigLen⟩ := cpi7_views_geom hHi hMems hLens hSlotsDisj wire hLenI hInfos
  obtain ⟨hDataLens, hWbOk, hZeroInc⟩ := agave_commit_checks_ok
    (views := [dex, mkt, pool, destTok, mint, vault, tokProg]) hM hRes rfl hLenI hNdI hSh hDisjViews hOrigLen
    (cpi7_unch_adapt hM hRes hLenI hSpecs (fun k => (hND k).2) hUnch)
  refine ⟨commitCpiCalleeWritable u.mem (call.inv u) cs', hDataLens, hCalOk, fun _ => hWbOk, ?_, ?_, rfl⟩
  · rw [hZeroInc, UInt64.add_zero]
    exact UInt64.le_refl _
  · rw [hZeroInc, UInt64.add_zero]
    exact hTxAlloc

/-- Direct #82-B discharge from caller memory facts, through real Core op 7 and SPL. -/
theorem core_discharges_CoreVaultWithdrawPaymentContract {s : SvmState}
    {percProg dex pfl auth destTok mint vault tokProg : AccountView} {amount : UInt64}
    {fallback : VerifyCpiHandler}
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (pm : inAccMem percProg 88)
    (handler : s.cpiHandler = calleeLinkedProgramCpiHandler (accKey s percProg) Core.dispatch fallback)
    (P : CoreVaultCpiPremises s percProg dex pfl auth destTok mint vault tokProg amount) :
    CoreVaultWithdrawPaymentContract s percProg dex pfl auth destTok mint vault tokProg amount := by
  intro u tx wire bytes priv
  have wins : ∀ a ∈ [dex, pfl, auth, destTok, mint, vault, tokProg], AccWindow a :=
    fun a ha => AccWindow.of_inAccMem88 (P.mems a ha)
  obtain ⟨cs, hm⟩ := cpi7_marshal_some wire hi wins P.nodup (fun a ha => (P.lens a ha).2) rfl (accKey s percProg)
  have spl := cpi7_vault_spl_facts hi P tx wire priv hm
  obtain ⟨cs', run, _, vb, db, gate, bs, hdr⟩ := cpi7_vault_dispatch hi P rfl wire bytes priv hm spl
  obtain ⟨prop, lens, hand, wb, allocLo, allocHi, rfl⟩ :=
    vault_commit_tail hi pm handler P.txAlloc P.mems P.nodup P.lens P.slotsDisj wire priv hm run bs hdr
  have readback := committed_word (cs' := cs') hi P wire hm priv
  obtain ⟨_, _, _, _, infos⟩ := cpi7_resolve_positional wire hi wins P.nodup
  have idx3 := congrArg (·[3]?) infos
  have idx5 := congrArg (·[5]?) infos
  obtain ⟨_, _, dt64, _⟩ := cpi7_vault_slot_reads hi P wire hm 3 (by decide) rfl idx3 P.destSz
  obtain ⟨_, _, vl64, _⟩ := cpi7_vault_slot_reads hi P wire hm 5 (by decide) rfl idx5 P.vaultSz
  have wm (a : AccountView) (ha : a ∈ [dex, pfl, auth, destTok, mint, vault, tokProg])
      (off : UInt64) (fit : off.toNat + 8 ≤ (s.readU64 (a + ABI.accDataLenOffset)).toNat) :
      memReadU64 u.mem (a.dataPtr + off) = s.readU64 (a.dataPtr + off) := by
    apply wire_word hi wire
    have geom := (P.lens a ha).1
    have h := inAccMem_dataPtr_ge (P.mems a ha)
    have add := u64_add_toNat_noWrap (a := a.dataPtr) (b := off) (by omega)
    exact ⟨by omega, by omega⟩
  have fit3 : SPL_TOKEN_AMOUNT_OFF.toNat + 8 ≤ (s.readU64 (destTok + ABI.accDataLenOffset)).toNat :=
    P.destSz.symm ▸ (by decide)
  have fit5 : SPL_TOKEN_AMOUNT_OFF.toNat + 8 ≤ (s.readU64 (vault + ABI.accDataLenOffset)).toNat :=
    P.vaultSz.symm ▸ (by decide)
  have rb3 := readback 3 (by decide) destTok rfl (Or.inr (Or.inr (Or.inl rfl))) _ fit3
  have rb5 := readback 5 (by decide) vault rfl (Or.inr (Or.inr (Or.inr rfl))) _ fit5
  have rg (off : UInt64) (fit : off.toNat + 8 ≤ PflOff.size.toNat) :=
    readback 1 (by decide) pfl rfl (Or.inr (Or.inl rfl)) off (P.mktLen.symm ▸ fit)
  refine ⟨_, lens, hand, wb, allocLo, allocHi, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rb3]
    change splBalance cs' _ = _
    rw [db]
    change cs.readU64 _ + amount = _
    rw [dt64 SPL_TOKEN_AMOUNT_OFF (by decide), wm _ (by simp) _ fit3]
  · rw [rb5]
    change splBalance cs' _ = _
    rw [vb]
    change cs.readU64 _ - amount = _
    rw [vl64 SPL_TOKEN_AMOUNT_OFF (by decide), wm _ (by simp) _ fit5]
  · rw [wm _ (by simp) _ fit3]
    exact P.credit
  · rw [wm _ (by simp) _ fit5]
    exact P.debit
  · unfold GateWords at gate ⊢
    rw [rg _ (by decide), rg _ (by decide), rg _ (by decide)]
    exact gate

/-- Initial account spans read by Core avoid the vault's share and receipt writes. -/
def CoreClear (a : Accs) : Prop :=
  ∀ x ∈ Seven a ++ [a.percProg], Clear (Wall a) x 1064

theorem corePremises_frame {a : Accs} {s t : SvmState} {pay : UInt64}
    (H : CoreVaultCpiPremises s a.percProg a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint
      a.dexVault a.tokProg pay) (clear : CoreClear a) (fr : MemStackOr s t (Wall a)) (pl : Plain s t) :
    CoreVaultCpiPremises t a.percProg a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg pay := by
  have c (v : AccountView) (hv : v ∈ Seven a ++ [a.percProg]) (off len : UInt64)
      (fit : off.toNat + len.toNat ≤ 1064) : Clear (Wall a) (v + off) len.toNat :=
    (clear v hv).sub off len.toNat fit
  have r64 (v : AccountView) (hv : v ∈ Seven a ++ [a.percProg]) (off : UInt64)
      (fit : off.toNat + 8 ≤ 1064) : t.readU64 (v + off) = s.readU64 (v + off) :=
    rd64 fr (c v hv off 8 fit)
  have r32 (v : AccountView) (hv : v ∈ Seven a ++ [a.percProg]) (off : UInt64)
      (fit : off.toNat + 4 ≤ 1064) : t.readU32 (v + off) = s.readU32 (v + off) :=
    readU32_eq_of_mem_eq_outside (Nat.le_of_lt (c v hv off 4 fit).1.2) fr
      (fun _ hx hr => (c v hv off 4 fit).notStack hx hr)
  have r8 (v : AccountView) (hv : v ∈ Seven a ++ [a.percProg]) (off : UInt64)
      (fit : off.toNat + 1 ≤ 1064) : t.mem (v + off) = s.mem (v + off) :=
    rd8 fr (c v hv off 1 fit)
  have rpk (v : AccountView) (hv : v ∈ Seven a ++ [a.percProg]) (off : UInt64)
      (fit : off.toNat + 32 ≤ 1064) : readPubkey t (v + off) = readPubkey s (v + off) :=
    rdPk fr (c v hv off 32 fit)
  have key (v : AccountView) (hv : v ∈ Seven a ++ [a.percProg]) : accKey t v = accKey s v :=
    rpk v hv ABI.accKeyOffset (by decide)
  have own (v : AccountView) (hv : v ∈ Seven a ++ [a.percProg]) : accOwner t v = accOwner s v :=
    rpk v hv ABI.accOwnerOffset (by decide)
  have bal (v : AccountView) (hv : v ∈ Seven a ++ [a.percProg]) : splBalance t v = splBalance s v := by
    simpa only [splBalance, AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc, UInt64.reduceAdd] using
      r64 v hv (88 + SPL_TOKEN_AMOUNT_OFF) (by decide)
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have fit88 (off : UInt64) (w : Nat) (fit : off.toNat + w ≤ 976) : (88 + off).toNat + w ≤ 1064 := by
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  have d64 (v : AccountView) (hv : v ∈ Seven a ++ [a.percProg]) (off : UInt64) (fit : off.toNat + 8 ≤ 976) :
      t.readU64 (AccountView.dataPtr v + off) = s.readU64 (AccountView.dataPtr v + off) := by
    simpa only [AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc] using r64 v hv (88 + off) (fit88 off 8 fit)
  have d32 (v : AccountView) (hv : v ∈ Seven a ++ [a.percProg]) (off : UInt64) (fit : off.toNat + 4 ≤ 976) :
      t.readU32 (AccountView.dataPtr v + off) = s.readU32 (AccountView.dataPtr v + off) := by
    simpa only [AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc] using r32 v hv (88 + off) (fit88 off 4 fit)
  have d8 (v : AccountView) (hv : v ∈ Seven a ++ [a.percProg]) (off : UInt64) (fit : off.toNat + 1 ≤ 976) :
      t.mem (AccountView.dataPtr v + off) = s.mem (AccountView.dataPtr v + off) := by
    simpa only [AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc] using r8 v hv (88 + off) (fit88 off 1 fit)
  have dpk (v : AccountView) (hv : v ∈ Seven a ++ [a.percProg]) (off : UInt64) (fit : off.toNat + 32 ≤ 976) :
      readPubkey t (AccountView.dataPtr v + off) = readPubkey s (AccountView.dataPtr v + off) := by
    simpa only [AccountView.dataPtr, ABI.accDataOffset, u64_add_assoc] using rpk v hv (88 + off) (fit88 off 32 fit)
  have dpk0 (v : AccountView) (hv : v ∈ Seven a ++ [a.percProg]) :
      readPubkey t (AccountView.dataPtr v) = readPubkey s (AccountView.dataPtr v) :=
    rpk v hv ABI.accDataOffset (by decide)
  have keys : (Seven a).map (accKey t) = (Seven a).map (accKey s) :=
    List.map_congr_left (fun x hx => key x (List.mem_append_left _ hx))
  have tx : t.txDataAllocated = s.txDataAllocated := by
    obtain ⟨m, sp, rfl⟩ := pl
    rfl
  have hD : a.dex ∈ Seven a ++ [a.percProg] := by simp [Seven]
  have hP : a.vaultPfl ∈ Seven a ++ [a.percProg] := by simp [Seven]
  have hA : a.vaultAuthPda ∈ Seven a ++ [a.percProg] := by simp [Seven]
  have hDt : a.destTok ∈ Seven a ++ [a.percProg] := by simp [Seven]
  have hMt : a.mint ∈ Seven a ++ [a.percProg] := by simp [Seven]
  have hV : a.dexVault ∈ Seven a ++ [a.percProg] := by simp [Seven]
  have hT : a.tokProg ∈ Seven a ++ [a.percProg] := by simp [Seven]
  have hPr : a.percProg ∈ Seven a ++ [a.percProg] := by simp [Seven]
  refine {
    txAlloc := tx.symm ▸ H.txAlloc
    mems := H.mems
    nodup := keys.symm ▸ H.nodup
    lens := fun v hv => by
      rw [r64 v (List.mem_append_left _ hv) _ (by decide)]
      exact H.lens v hv
    slotsDisj := H.slotsDisj.imp_of_mem fun {x y} hx hy h => by
      rw [r64 x (List.mem_append_left _ hx) _ (by decide), r64 y (List.mem_append_left _ hy) _ (by decide)]
      exact h
    dexOwn := (own _ hD).trans (H.dexOwn.trans (key _ hPr).symm)
    dexLen := (r64 _ hD _ (by decide)).trans H.dexLen
    dexMagic := (d32 _ hD _ (by decide)).trans H.dexMagic
    dexMint := (key _ hMt).trans (H.dexMint.trans (dpk _ hD _ (by decide)).symm)
    dexVault := (key _ hV).trans (H.dexVault.trans (dpk _ hD _ (by decide)).symm)
    mktOwn := (own _ hP).trans (H.mktOwn.trans (key _ hPr).symm)
    mktLen := (r64 _ hP _ (by decide)).trans H.mktLen
    mktMagic := (d32 _ hP _ (by decide)).trans H.mktMagic
    mktDex := (key _ hD).trans (H.mktDex.trans (dpk _ hP _ (by decide)).symm)
    authEq := (key _ hA).trans (H.authEq.trans (dpk _ hP _ (by decide)).symm)
    amtPos := H.amtPos
    capGe := (d64 _ hP PflOff.capital (by decide)).symm ▸ H.capGe
    totGe := (d64 _ hD DexOff.totalCapital (by decide)).symm ▸ H.totGe
    flat := fun j => by
      have hj := j.isLt
      have fit : (144 + UInt64.ofNat j.val * 104 : UInt64).toNat + 1 ≤ 976 := by
        simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat', UInt64.reduceToNat]
        rw [Nat.mod_eq_of_lt (by omega : j.val < 2 ^ 64), Nat.mod_eq_of_lt (by omega : j.val * 104 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega)]
        omega
      simpa only [u64_add_assoc] using
        (d8 _ hP (144 + UInt64.ofNat j.val * 104) fit).trans (by simpa only [u64_add_assoc] using H.flat j)
    imZero := (d64 _ hP _ (by decide)).trans H.imZero
    lockedZero := (d64 _ hP _ (by decide)).trans H.lockedZero
    vBalGe := (d64 _ hD DexOff.vaultBalance (by decide)).symm ▸ H.vBalGe
    tokId := (key _ hT).trans H.tokId
    vaultSz := (r64 _ hV _ (by decide)).trans H.vaultSz
    mintSz := (r64 _ hMt _ (by decide)).trans H.mintSz
    destSz := (r64 _ hDt _ (by decide)).trans H.destSz
    vaultOwn := (own _ hV).trans H.vaultOwn
    mintOwn := (own _ hMt).trans H.mintOwn
    destOwn := (own _ hDt).trans H.destOwn
    mintInit := (d8 _ hMt _ (by decide)).trans H.mintInit
    mintDec := (d8 _ hMt _ (by decide)).trans (H.mintDec.trans (d8 _ hD _ (by decide)).symm)
    vaultInit := (d8 _ hV _ (by decide)).trans H.vaultInit
    destInit := (d8 _ hDt _ (by decide)).trans H.destInit
    vaultMint := (dpk0 _ hV).trans (H.vaultMint.trans (key _ hMt).symm)
    destMint := (dpk0 _ hDt).trans (H.destMint.trans (key _ hMt).symm)
    vaultNN := (d32 _ hV _ (by decide)).trans H.vaultNN
    destNN := (d32 _ hDt _ (by decide)).trans H.destNN
    vaultAuth := (dpk _ hV _ (by decide)).trans (H.vaultAuth.trans (key _ hV).symm)
    noDel := by
      rw [d32 _ hV _ (by decide), dpk _ hV _ (by decide), key _ hV]
      exact H.noDel
    debit := (bal _ hV).symm ▸ H.debit
    credit := (bal _ hDt).symm ▸ H.credit
    pda := by
      rw [key _ hD, d8 _ hD _ (by decide), key _ hPr, key _ hV]
      exact H.pda
    offCurve := (key _ hV).symm ▸ H.offCurve }

/-- Pure serialized input and the eleven concrete account positions. -/
def VaultInput (input : Ptr) (a : Accs) (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState) : Prop :=
  ∃ specs : List SerializedAccSpec, ValidSerializedInput s input specs ix.len ∧ specs.length = 11 ∧
    a.vault = accPtr input specs 0 ∧
    a.receipt = accPtr input specs 1 ∧
    a.owner = accPtr input specs 2 ∧
    a.destTok = accPtr input specs 3 ∧
    a.dex = accPtr input specs 4 ∧
    a.vaultPfl = accPtr input specs 5 ∧
    a.vaultAuthPda = accPtr input specs 6 ∧
    a.mint = accPtr input specs 7 ∧
    a.dexVault = accPtr input specs 8 ∧
    a.tokProg = accPtr input specs 9 ∧
    a.percProg = accPtr input specs 10 ∧
    ix.ptr = afterAccsPtr input specs + 8 ∧ progId = afterAccsPtr input specs + 8 + ix.len

/-- Read-only vault and receipt checks at entry, without any parser execution assumptions. -/
structure VaultHeaderChecks (a : Accs) (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState) : Prop where
  g0 : (decide (11 ≥ 11) && decide (ix.len ≥ 9)) = true
  g1 : (s.readU8 a.vault == ABI.nonDupMarker) = true
  g2 : (s.readU8 a.receipt == ABI.nonDupMarker) = true
  g3 : (s.readU8 a.owner == ABI.nonDupMarker) = true
  g4 : (s.readU8 a.destTok == ABI.nonDupMarker) = true
  g5 : (s.readU8 a.dex == ABI.nonDupMarker) = true
  g6 : (s.readU8 a.vaultPfl == ABI.nonDupMarker) = true
  g7 : (s.readU8 a.vaultAuthPda == ABI.nonDupMarker) = true
  g8 : (s.readU8 a.mint == ABI.nonDupMarker) = true
  g9 : (s.readU8 a.dexVault == ABI.nonDupMarker) = true
  g10 : (s.readU8 a.tokProg == ABI.nonDupMarker) = true
  g11 : (s.readU8 a.percProg == ABI.nonDupMarker) = true
  g12 : (s.readU8 (a.owner + ABI.accIsSignerOffset) != 0) = true
  g13 : (s.readU8 (a.vault + ABI.accIsWritableOffset) != 0) = true
  g14 : (s.readU8 (a.receipt + ABI.accIsWritableOffset) != 0) = true
  g15 : (s.readU8 (a.owner + ABI.accIsWritableOffset) != 0) = true
  g16 : (!decide (readPubkey s a.receipt.keyPtr = readPubkey s a.owner.keyPtr)) = true
  g17 : decide (readPubkey s a.vault.ownerPtr = readPubkey s progId) = true
  g18 : (s.readU64 (a.vault + ABI.accDataLenOffset) == PvOff.size) = true
  g19 : (s.readU32 (a.vault.dataPtr + PvOff.magic) == MAGIC_PVAULT) = true
  g20 : decide (readPubkey s a.percProg.keyPtr = readPubkey s (a.vault.dataPtr + PvOff.percProg)) = true
  g21 : decide (readPubkey s a.dex.keyPtr = readPubkey s (a.vault.dataPtr + PvOff.dex)) = true
  g22 : (s.readU64 (a.tokProg.keyPtr + 0) == SPL_TOK_W0 && s.readU64 (a.tokProg.keyPtr + 8) == SPL_TOK_W1 &&
    s.readU64 (a.tokProg.keyPtr + 16) == SPL_TOK_W2 && s.readU64 (a.tokProg.keyPtr + 24) == SPL_TOK_W3) = true
  g23 : decide (readPubkey s a.receipt.ownerPtr = readPubkey s progId) = true
  g24 : (s.readU64 (a.receipt + ABI.accDataLenOffset) == PvRecOff.size) = true
  g25 : (s.readU32 (a.receipt.dataPtr + PvRecOff.magic) == MAGIC_PVREC) = true
  g26 : decide (readPubkey s (a.receipt.dataPtr + PvRecOff.vault) = readPubkey s a.vault.keyPtr) = true
  g27 : decide (readPubkey s (a.receipt.dataPtr + PvRecOff.owner) = readPubkey s a.owner.keyPtr) = true

private theorem vaultInput_header {input : Ptr} {a : Accs} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    {s : SvmState} (wire : VaultInput input a ix progId s) (checks : VaultHeaderChecks a ix progId s) :
    Hdr input a ix progId s := by
  obtain ⟨specs, valid, len, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, ptr, pid⟩ := wire
  have hp : Input.parseIxOnly input s = .ok (11, a.vault, ix, progId) s := by
    have pe : ix.ptr + ix.len = progId := by rw [ptr, pid]
    have eta : LeanSVM.ByteSlice.mk ix.ptr ix.len = ix := by
      cases ix
      rfl
    have num : UInt64.ofNat 11 = (11 : UInt64) := by decide
    simpa only [len, ← a0, ← ptr, pe, eta, num] using valid.parseIxOnly_valid
  exact ⟨hp,
    by simpa only [← a0, ← a1] using valid.nextCursor_at (k := 0) (by omega),
    by simpa only [← a1, ← a2] using valid.nextCursor_at (k := 1) (by omega),
    by simpa only [← a2, ← a3] using valid.nextCursor_at (k := 2) (by omega),
    by simpa only [← a3, ← a4] using valid.nextCursor_at (k := 3) (by omega),
    by simpa only [← a4, ← a5] using valid.nextCursor_at (k := 4) (by omega),
    by simpa only [← a5, ← a6] using valid.nextCursor_at (k := 5) (by omega),
    by simpa only [← a6, ← a7] using valid.nextCursor_at (k := 6) (by omega),
    by simpa only [← a7, ← a8] using valid.nextCursor_at (k := 7) (by omega),
    by simpa only [← a8, ← a9] using valid.nextCursor_at (k := 8) (by omega),
    by simpa only [← a9, ← a10] using valid.nextCursor_at (k := 9) (by omega),
    checks.g0, checks.g1, checks.g2, checks.g3, checks.g4, checks.g5, checks.g6, checks.g7, checks.g8,
    checks.g9, checks.g10, checks.g11, checks.g12, checks.g13, checks.g14, checks.g15, checks.g16,
    checks.g17, checks.g18, checks.g19, checks.g20, checks.g21, checks.g22, checks.g23, checks.g24,
    checks.g25, checks.g26, checks.g27⟩

/-- Pure initial-state preconditions for the flat vault-to-Core-to-SPL withdrawal. -/
structure EndToEndVaultHyps (input : Ptr) (a : Accs) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (s : SvmState) : Prop where
  wire : VaultInput input a ix progId s
  checks : VaultHeaderChecks a ix progId s
  room : StackRoom s 2000
  align : s.stackSp.toNat % 8 = 0
  lay : Lay a ix
  nav : NavHyp a ix s.slot s
  fresh : FreshHyp a s
  burn : B1Hyp a ix (capOf a s) s
  balances : BalHyps a
  payment : PayHyps a ix s
  clear : CoreClear a
  handler : ∃ fallback, s.cpiHandler =
    calleeLinkedProgramCpiHandler (accKey s a.percProg) Core.dispatch fallback
  core : 0 < (payoutOf a ix s).toNat →
    CoreVaultCpiPremises s a.percProg a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault
      a.tokProg (payoutOf a ix s)

/-- Flat vault withdrawal with no assumed CPI contracts or residual execution premises. -/
theorem handleWithdrawVault_end_to_end {input : Ptr} {a : Accs} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    {s : SvmState} (H : EndToEndVaultHyps input a ix progId s) :
    ∃ v, PercolatorVault.handleWithdrawVault input s = .ok () v ∧
      TypedVaultWithdrawFinal.WithdrawPost a ix s v
        (fun x => Wall a x ∨ TypedVaultWithdrawCpi.CpiFoot s (Seven a) x) := by
  apply handleWithdrawVault_flat_exists input a ix progId s (vaultInput_header H.wire H.checks)
    H.room H.align H.lay H.nav H.fresh H.burn H.balances (fun _ => H.payment)
  intro pos t fr pl step
  have hi : t.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have := H.room.2
    unfold StackStep at step
    omega
  have pk : accKey t a.percProg = accKey s a.percProg :=
    rdPk fr ((H.clear a.percProg (by simp)).sub ABI.accKeyOffset 32 (by decide))
  obtain ⟨fb, handler⟩ := H.handler
  have ht : t.cpiHandler = calleeLinkedProgramCpiHandler (accKey t a.percProg) Core.dispatch fb := by
    obtain ⟨m, sp, rfl⟩ := pl
    rw [pk, handler]
  exact core_discharges_CoreVaultWithdrawPaymentContract hi (H.payment.mem _ (by simp [Hdrs])) ht
    (corePremises_frame (H.core pos) H.clear fr pl)

/-- The compiled vault entrypoint dispatches op 3 to the discharged withdrawal. -/
theorem vault_withdraw_dispatch_end_to_end {input : Ptr} {a : Accs} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    {s : SvmState} (H : EndToEndVaultHyps input a ix progId s)
    (op : s.readU8 ix.ptr = 3) :
    ∃ v, PercolatorVault.dispatch input s = .ok () v ∧
      TypedVaultWithdrawFinal.WithdrawPost a ix s v
        (fun x => Wall a x ∨ TypedVaultWithdrawCpi.CpiFoot s (Seven a) x) := by
  obtain ⟨v, run, post⟩ := handleWithdrawVault_end_to_end H
  refine ⟨v, ?_, post⟩
  unfold PercolatorVault.dispatch
  rw [bind_run (vaultInput_header H.wire H.checks).hp]
  have len : ix.len ≥ 1 := by
    have h := H.checks.g0
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact UInt64.le_trans (by decide : (1 : UInt64) ≤ 9) h.2
  refine bind_step (guard (decide_eq_true len)) ?_
  refine bind_step ((loadU8_ok_iff ..).mpr ⟨by simpa only [UInt64.add_zero] using op.symm, rfl⟩) ?_
  exact run

/-! Concrete positive-payout regression inputs. Account images are serialized exactly as runtime inputs. -/
private instance (p : Ptr) (n : Nat) : Decidable (inAccMem p n) :=
  inferInstanceAs (Decidable (_ ∧ _))
private instance (p n q m : UInt64) : Decidable (spansDisjoint p n q m) :=
  inferInstanceAs (Decidable (_ ∨ _))
private instance (s : SvmState) (n : Nat) : Decidable (StackRoom s n) :=
  inferInstanceAs (Decidable (_ ∧ _))
private instance (s : SvmState) (a : AccountView) : Decidable (CallerAccount s a) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))
private instance (pk : Pubkey) : Decidable (ConcreteIsOffCurvePda pk) :=
  inferInstanceAs (Decidable (ed25519IsOffCurve pk = true))
private instance (s : SvmState) (p : Ptr) (spec : SerializedAccSpec) : Decidable (ValidAccSlot s p spec) := by
  unfold ValidAccSlot
  infer_instance

private def pkCore : Pubkey := ⟨100, 0, 0, 0⟩
private def pkDex : Pubkey := ⟨101, 0, 0, 0⟩
private def pkMarket : Pubkey := ⟨102, 0, 0, 0⟩
private def pkOwner : Pubkey := ⟨103, 0, 0, 0⟩
private def pkDest : Pubkey := ⟨104, 0, 0, 0⟩
private def pkMint : Pubkey := ⟨105, 0, 0, 0⟩
private def pkReceipt : Pubkey := ⟨106, 0, 0, 0⟩
private def pkVault : Pubkey := ⟨107, 0, 0, 0⟩
private def pkPortfolio : Pubkey := ⟨108, 0, 0, 0⟩
private def pkIns : Pubkey := ⟨200, 0, 0, 0⟩
private def pkPv : Pubkey := ⟨201, 0, 0, 0⟩
private def pkTokenVault : Pubkey :=
  ⟨11267170378617438388, 10543857819829831814, 17078339113764362306, 6863667260965273150⟩
private def pkPool (kind : UInt8) : Pubkey :=
  if kind == 0 then ⟨9489718147160650906, 4218328964676077537, 12696625935865390396, 8860290273203341270⟩
  else ⟨16908630496319026849, 16319216020110525484, 1158100330320911923, 3402103403193637063⟩
private def pkAuth : Pubkey :=
  ⟨5559518776992631330, 686612855286280691, 14459653417167796088, 11332368465602039124⟩

private def dataImage (words : List (UInt64 × UInt64 × Nat)) (keys : List (UInt64 × Pubkey))
    (n : Nat) : UInt8 :=
  match keys.find? (fun kv => kv.1.toNat ≤ n && n < kv.1.toNat + 32) with
  | some kv => pubkeyByte kv.2 (n - kv.1.toNat)
  | none =>
    match words.find? (fun kv => kv.1.toNat ≤ n && n < kv.1.toNat + kv.2.2) with
    | some kv => u64Byte kv.2.1 (n - kv.1.toNat)
    | none => 0

private def dexImage : Nat → UInt8 :=
  dataImage [(DexOff.magic, MAGIC_DEX.toUInt64, 4), (DexOff.decimals, 6, 1),
    (DexOff.totalCapital, 2000, 8), (DexOff.vaultBalance, 2000, 8),
    (DexOff.totalInsurance, 2000, 8), (DexOff.totalBuffer, 2000, 8)]
    [(DexOff.quoteMint, pkMint), (DexOff.vaultPda, pkTokenVault)]
private def tokImage (auth : Pubkey) (bal : UInt64) : Nat → UInt8 :=
  dataImage [(64, bal, 8), (108, 1, 1)] [(0, pkMint), (32, auth)]
private def mintImage : Nat → UInt8 := dataImage [(44, 6, 1), (45, 1, 1)] []
private def poolImage (kind : UInt8) : Nat → UInt8 :=
  dataImage [(InsPoolOff.poolKind, kind.toUInt64, 1), (InsPoolOff.magic, MAGIC_INS_POOL.toUInt64, 4),
    (InsPoolOff.totalShares, 2000, 8)]
    [(InsPoolOff.percolatorProg, pkCore), (InsPoolOff.dex, pkDex), (InsPoolOff.market, pkMarket),
      (InsPoolOff.quoteMint, pkMint)]
private def insReceiptImage (kind : UInt8) : Nat → UInt8 :=
  dataImage [(InsRecOff.magic, MAGIC_INS_RECPT.toUInt64, 4), (InsRecOff.shares, 100, 8)]
    [(InsRecOff.pool, pkPool kind), (InsRecOff.owner, pkOwner)]
private def marketImage (kind : UInt8) : Nat → UInt8 :=
  dataImage [(MktOff.magic, MAGIC_MARKET.toUInt64, 4), (poolCashOff kind, 2000, 8)]
    [(MktOff.dex, pkDex), (poolAuthOff kind, pkPool kind)]
private def vaultImage : Nat → UInt8 :=
  dataImage [(PvOff.magic, MAGIC_PVAULT.toUInt64, 4), (PvOff.pdaBump, 3, 1),
    (PvOff.totalShares, 2000, 8)]
    [(PvOff.percProg, pkCore), (PvOff.dex, pkDex), (PvOff.vaultPortfolio, pkPortfolio)]
private def pvReceiptImage : Nat → UInt8 :=
  dataImage [(PvRecOff.magic, MAGIC_PVREC.toUInt64, 4), (PvRecOff.shares, 100, 8)]
    [(PvRecOff.vault, pkVault), (PvRecOff.owner, pkOwner)]
private def portfolioImage : Nat → UInt8 :=
  dataImage [(PflOff.magic, MAGIC_PORTFOLIO.toUInt64, 4), (PflOff.capital, 2000, 8)]
    [(PflOff.dex, pkDex), (PflOff.owner, pkAuth)]

private structure FixtureAcc where
  spec : SerializedAccSpec
  data : Nat → UInt8
private def fixtureAcc (key owner : Pubkey) (len : UInt64) (data : Nat → UInt8 := fun _ => 0)
    (signer : UInt8 := 0) : FixtureAcc :=
  ⟨{ key, owner, dataLen := len, lamports := 1000, isSigner := signer, isWritable := 1 }, data⟩
private def insAccounts (kind : UInt8) : List FixtureAcc :=
  [fixtureAcc (pkPool kind) pkIns InsPoolOff.size (poolImage kind),
    fixtureAcc pkReceipt pkIns InsRecOff.size (insReceiptImage kind),
    fixtureAcc pkOwner systemProgId 0 (fun _ => 0) 1,
    fixtureAcc pkDex pkCore DexOff.size dexImage,
    fixtureAcc pkMarket pkCore MktOff.size (marketImage kind),
    fixtureAcc pkDest splTokenProgId 165 (tokImage pkOwner 100),
    fixtureAcc pkMint splTokenProgId 82 mintImage,
    fixtureAcc pkTokenVault splTokenProgId 165 (tokImage pkTokenVault 2000),
    fixtureAcc splTokenProgId systemProgId 0, fixtureAcc pkCore systemProgId 0]
private def pvAccounts : List FixtureAcc :=
  [fixtureAcc pkVault pkPv PvOff.size vaultImage, fixtureAcc pkReceipt pkPv PvRecOff.size pvReceiptImage,
    fixtureAcc pkOwner systemProgId 0 (fun _ => 0) 1,
    fixtureAcc pkDest splTokenProgId 165 (tokImage pkOwner 100), fixtureAcc pkDex pkCore DexOff.size dexImage,
    fixtureAcc pkPortfolio pkCore PflOff.size portfolioImage, fixtureAcc pkAuth systemProgId 0,
    fixtureAcc pkMint splTokenProgId 82 mintImage,
    fixtureAcc pkTokenVault splTokenProgId 165 (tokImage pkTokenVault 2000),
    fixtureAcc splTokenProgId systemProgId 0, fixtureAcc pkCore systemProgId 0]
private def fixtureSpecs (accs : List FixtureAcc) : List SerializedAccSpec := accs.map (·.spec)
private def fixtureByte (a : FixtureAcc) (rel : Nat) : UInt8 :=
  cpiSlotByte (fun p => a.data p.toNat) a.spec ⟨0, 0, 0, a.spec.dataLen, 0, 0, false, false⟩ rel
private def insMem (kind : UInt8) (addr : Ptr) : UInt8 :=
  let n := addr.toNat
  if n < 17179869184 then 0
  else if n < 17179869192 then u64Byte 10 (n - 17179869184)
  else if n < 17179879696 then
    fixtureByte (fixtureAcc (pkPool kind) pkIns InsPoolOff.size (poolImage kind)) (n - 17179869192)
  else if n < 17179890168 then
    fixtureByte (fixtureAcc pkReceipt pkIns InsRecOff.size (insReceiptImage kind)) (n - 17179879696)
  else if n < 17179900504 then fixtureByte (fixtureAcc pkOwner systemProgId 0 (fun _ => 0) 1) (n - 17179890168)
  else if n < 17179910976 then fixtureByte (fixtureAcc pkDex pkCore DexOff.size dexImage) (n - 17179900504)
  else if n < 17179921776 then fixtureByte (fixtureAcc pkMarket pkCore MktOff.size (marketImage kind)) (n - 17179910976)
  else if n < 17179932280 then
    fixtureByte (fixtureAcc pkDest splTokenProgId 165 (tokImage pkOwner 100)) (n - 17179921776)
  else if n < 17179942704 then fixtureByte (fixtureAcc pkMint splTokenProgId 82 mintImage) (n - 17179932280)
  else if n < 17179953208 then
    fixtureByte (fixtureAcc pkTokenVault splTokenProgId 165 (tokImage pkTokenVault 2000)) (n - 17179942704)
  else if n < 17179963544 then fixtureByte (fixtureAcc splTokenProgId systemProgId 0) (n - 17179953208)
  else if n < 17179973880 then fixtureByte (fixtureAcc pkCore systemProgId 0) (n - 17179963544)
  else if n < 17179973888 then u64Byte 9 (n - 17179973880)
  else if n == 17179973888 then 2
  else if n < 17179973897 then u64Byte 1 (n - 17179973889)
  else if n < 17179973929 then pubkeyByte pkIns (n - 17179973897)
  else 0
private def insState (kind : UInt8) : SvmState :=
  { mem := insMem kind, stackSp := STACK_MEM_HI, callerProgramId := pubkeyToBytes pkIns,
    cpiHandler := calleeLinkedProgramCpiHandler pkCore Core.dispatch defaultCpiHandler,
    linkedCalleeProgs := [pubkeyToBytes pkCore] }
private abbrev insAcc (_kind : UInt8) (k : Nat) : AccountView :=
  match k with
  | 0 => 17179869192
  | 1 => 17179879696
  | 2 => 17179890168
  | 3 => 17179900504
  | 4 => 17179910976
  | 5 => 17179921776
  | 6 => 17179932280
  | 7 => 17179942704
  | 8 => 17179953208
  | 9 => 17179963544
  | _ => 17179973880
private abbrev insIx (_kind : UInt8) : LeanSVM.ByteSlice := ⟨17179973888, 9⟩
private abbrev insPid (_kind : UInt8) : Ptr := 17179973897
private def pvMem (addr : Ptr) : UInt8 :=
  let n := addr.toNat
  if n < 17179869184 then 0
  else if n < 17179869192 then u64Byte 11 (n - 17179869184)
  else if n < 17179879832 then fixtureByte (fixtureAcc pkVault pkPv PvOff.size vaultImage) (n - 17179869192)
  else if n < 17179890320 then fixtureByte (fixtureAcc pkReceipt pkPv PvRecOff.size pvReceiptImage) (n - 17179879832)
  else if n < 17179900656 then fixtureByte (fixtureAcc pkOwner systemProgId 0 (fun _ => 0) 1) (n - 17179890320)
  else if n < 17179911160 then
    fixtureByte (fixtureAcc pkDest splTokenProgId 165 (tokImage pkOwner 100)) (n - 17179900656)
  else if n < 17179921632 then fixtureByte (fixtureAcc pkDex pkCore DexOff.size dexImage) (n - 17179911160)
  else if n < 17179932944 then fixtureByte (fixtureAcc pkPortfolio pkCore PflOff.size portfolioImage) (n - 17179921632)
  else if n < 17179943280 then fixtureByte (fixtureAcc pkAuth systemProgId 0) (n - 17179932944)
  else if n < 17179953704 then fixtureByte (fixtureAcc pkMint splTokenProgId 82 mintImage) (n - 17179943280)
  else if n < 17179964208 then
    fixtureByte (fixtureAcc pkTokenVault splTokenProgId 165 (tokImage pkTokenVault 2000)) (n - 17179953704)
  else if n < 17179974544 then fixtureByte (fixtureAcc splTokenProgId systemProgId 0) (n - 17179964208)
  else if n < 17179984880 then fixtureByte (fixtureAcc pkCore systemProgId 0) (n - 17179974544)
  else if n < 17179984888 then u64Byte 9 (n - 17179984880)
  else if n == 17179984888 then 3
  else if n < 17179984897 then u64Byte 1 (n - 17179984889)
  else if n < 17179984929 then pubkeyByte pkPv (n - 17179984897)
  else 0
private def pvState : SvmState :=
  { mem := pvMem, stackSp := STACK_MEM_HI, callerProgramId := pubkeyToBytes pkPv,
    cpiHandler := calleeLinkedProgramCpiHandler pkCore Core.dispatch defaultCpiHandler,
    linkedCalleeProgs := [pubkeyToBytes pkCore] }
private abbrev pvAcc (k : Nat) : AccountView :=
  match k with
  | 0 => 17179869192
  | 1 => 17179879832
  | 2 => 17179890320
  | 3 => 17179900656
  | 4 => 17179911160
  | 5 => 17179921632
  | 6 => 17179932944
  | 7 => 17179943280
  | 8 => 17179953704
  | 9 => 17179964208
  | 10 => 17179974544
  | _ => 17179984880
private abbrev pvIx : LeanSVM.ByteSlice := ⟨17179984888, 9⟩
private abbrev pvPid : Ptr := 17179984897
private def pvAccs : Accs :=
  ⟨pvAcc 0, pvAcc 1, pvAcc 2, pvAcc 3, pvAcc 4, pvAcc 5, pvAcc 6, pvAcc 7, pvAcc 8, pvAcc 9, pvAcc 10⟩
private theorem zero_gt_elim {x : UInt64} {P : Prop} (hz : x = 0) (h : x > 0) : P := by
  rw [hz] at h
  exact (UInt64.not_lt_zero h).elim

private theorem valid_of_fin {s : SvmState} {specs : List SerializedAccSpec} {n : Nat}
    (h2 : ACC_MEM_LO.toNat + 8 + totalAccsBytes specs + 8 + (9 : UInt64).toNat + 32 < 2 ^ 64)
    (h3 : specs.length < 2 ^ 64) (h4 : s.readU64 ACC_MEM_LO = UInt64.ofNat specs.length) (hl : specs.length = n)
    (h5 : ∀ j : Fin n, ValidAccSlot s (accPtr ACC_MEM_LO specs j.val) (specs[j.val]'(hl.symm ▸ j.isLt)))
    (h6 : s.readU64 (afterAccsPtr ACC_MEM_LO specs) = 9) :
    ValidSerializedInput s ACC_MEM_LO specs 9 :=
  ⟨Nat.le_refl _, h2, h3, h4, fun k hk => h5 ⟨k, hl ▸ hk⟩, h6⟩

private theorem ins_valid {k : UInt8} (hk : k = 0 ∨ k = 1) :
    ValidSerializedInput (insState k) ACC_MEM_LO (fixtureSpecs (insAccounts k)) 9 := by
  rcases hk with rfl | rfl
  all_goals
    exact valid_of_fin (n := 10) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      rfl (by decide +kernel) (by decide +kernel)

private theorem pv_valid : ValidSerializedInput pvState ACC_MEM_LO (fixtureSpecs pvAccounts) 9 :=
  valid_of_fin (n := 11) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl (by decide +kernel) (by decide +kernel)

private theorem ins_coreFacts_pda {k : UInt8} (hk : k = 0 ∨ k = 1) :
    pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey (insState k) (insAcc k 3))
      ((insState k).mem ((insAcc k 3).dataPtr + DexOff.vaultBump)))
      (pubkeyToBytes (accKey (insState k) (insAcc k 9))) =
      pubkeyToBytes (accKey (insState k) (insAcc k 7)) ∧
    ConcreteIsOffCurvePda (accKey (insState k) (insAcc k 7)) := by
  rcases hk with rfl | rfl
  all_goals
    exact ⟨by decide +kernel, by decide +kernel⟩

private theorem ins_core_geom (k : UInt8) (hk : k = 0 ∨ k = 1) :
    (insState k).txDataAllocated ≤ MAX_TX_DATA_ALLOC ∧
    (∀ a ∈ [insAcc k 3, insAcc k 4, insAcc k 0, insAcc k 5, insAcc k 6, insAcc k 7, insAcc k 8],
      inAccMem a 88) ∧
    (([insAcc k 3, insAcc k 4, insAcc k 0, insAcc k 5, insAcc k 6, insAcc k 7, insAcc k 8].map
      (accKey (insState k))).Nodup) ∧
    (∀ a ∈ [insAcc k 3, insAcc k 4, insAcc k 0, insAcc k 5, insAcc k 6, insAcc k 7, insAcc k 8],
      a.dataPtr.toNat + ((insState k).readU64 (a + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
      (insState k).readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN) ∧
    ([insAcc k 3, insAcc k 4, insAcc k 0, insAcc k 5, insAcc k 6, insAcc k 7, insAcc k 8].Pairwise
      fun a b => a.toNat + 88 + ((insState k).readU64 (a + ABI.accDataLenOffset)).toNat ≤ b.toNat ∨
        b.toNat + 88 + ((insState k).readU64 (b + ABI.accDataLenOffset)).toNat ≤ a.toNat) := by
  rcases hk with rfl | rfl
  all_goals
    refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel⟩
    all_goals
      simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
      decide +kernel

private abbrev InsCoreDexProp (k : UInt8) : Prop :=
  accOwner (insState k) (insAcc k 3) = accKey (insState k) (insAcc k 9) ∧
  (insState k).readU64 (insAcc k 3 + ABI.accDataLenOffset) = DexOff.size ∧
  (insState k).readU32 ((insAcc k 3).dataPtr + DexOff.magic) = MAGIC_DEX ∧
  accKey (insState k) (insAcc k 6) = readPubkey (insState k) ((insAcc k 3).dataPtr + DexOff.quoteMint) ∧
  accKey (insState k) (insAcc k 7) = readPubkey (insState k) ((insAcc k 3).dataPtr + DexOff.vaultPda) ∧
  accOwner (insState k) (insAcc k 4) = accKey (insState k) (insAcc k 9) ∧
  (insState k).readU64 (insAcc k 4 + ABI.accDataLenOffset) = MktOff.size ∧
  (insState k).readU32 ((insAcc k 4).dataPtr + MktOff.magic) = MAGIC_MARKET ∧
  accKey (insState k) (insAcc k 3) = readPubkey (insState k) ((insAcc k 4).dataPtr + MktOff.dex) ∧
  readPubkey (insState k) ((insAcc k 4).dataPtr + poolAuthOff k) ≠ Pubkey.zero ∧
  accKey (insState k) (insAcc k 0) = readPubkey (insState k) ((insAcc k 4).dataPtr + poolAuthOff k) ∧
  (1 : UInt64) > 0 ∧
  (1 : UInt64).toNat ≤ ((insState k).readU64 ((insAcc k 4).dataPtr + poolCashOff k)).toNat ∧
  (1 : UInt64).toNat ≤ ((insState k).readU64 ((insAcc k 3).dataPtr +
    (if k == 0 then DexOff.totalInsurance else DexOff.totalBuffer))).toNat ∧
  (1 : UInt64).toNat ≤ ((insState k).readU64 ((insAcc k 3).dataPtr + DexOff.vaultBalance)).toNat

private theorem ins_core_dex0 : InsCoreDexProp 0 := by decide +kernel
private theorem ins_core_dex1 : InsCoreDexProp 1 := by decide +kernel
private theorem ins_core_dex (k : UInt8) (hk : k = 0 ∨ k = 1) : InsCoreDexProp k :=
  hk.elim (fun h => h ▸ ins_core_dex0) (fun h => h ▸ ins_core_dex1)

private theorem ins_core_spl (k : UInt8) (hk : k = 0 ∨ k = 1) :
    accKey (insState k) (insAcc k 8) = splTokenProgId ∧
    (insState k).readU64 (insAcc k 7 + ABI.accDataLenOffset) = 165 ∧
    (insState k).readU64 (insAcc k 6 + ABI.accDataLenOffset) = 82 ∧
    (insState k).readU64 (insAcc k 5 + ABI.accDataLenOffset) = 165 ∧
    accOwner (insState k) (insAcc k 7) = splTokenProgId ∧
    accOwner (insState k) (insAcc k 6) = splTokenProgId ∧
    accOwner (insState k) (insAcc k 5) = splTokenProgId ∧
    (insState k).mem ((insAcc k 6).dataPtr + 45) = 1 ∧
    (insState k).mem ((insAcc k 6).dataPtr + 44) = (insState k).mem ((insAcc k 3).dataPtr + DexOff.decimals) ∧
    (insState k).mem ((insAcc k 7).dataPtr + 108) = 1 ∧
    (insState k).mem ((insAcc k 5).dataPtr + 108) = 1 ∧
    readPubkey (insState k) (insAcc k 7).dataPtr = accKey (insState k) (insAcc k 6) ∧
    readPubkey (insState k) (insAcc k 5).dataPtr = accKey (insState k) (insAcc k 6) ∧
    (insState k).readU32 ((insAcc k 7).dataPtr + 109) = 0 ∧
    (insState k).readU32 ((insAcc k 5).dataPtr + 109) = 0 ∧
    readPubkey (insState k) ((insAcc k 7).dataPtr + 32) = accKey (insState k) (insAcc k 7) ∧
    ((insState k).readU32 ((insAcc k 7).dataPtr + 72) ≠ 1 ∨
      readPubkey (insState k) ((insAcc k 7).dataPtr + 76) ≠ accKey (insState k) (insAcc k 7)) ∧
    (1 : UInt64).toNat ≤ (splBalance (insState k) (insAcc k 7)).toNat ∧
    (splBalance (insState k) (insAcc k 5)).toNat + (1 : UInt64).toNat < 2 ^ 64 := by
  rcases hk with rfl | rfl
  all_goals decide +kernel

private theorem ins_coreFacts (k : UInt8) (hk : k = 0 ∨ k = 1) :
    CorePoolCpiPremises k (insState k) (insAcc k 9) (insAcc k 3) (insAcc k 4) (insAcc k 0)
      (insAcc k 5) (insAcc k 6) (insAcc k 7) (insAcc k 8) 1 := by
  have ⟨g1, g2, g3, g4, g5⟩ := ins_core_geom k hk
  have ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15⟩ := ins_core_dex k hk
  have ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19⟩ :=
    ins_core_spl k hk
  have ⟨p1, p2⟩ := ins_coreFacts_pda hk
  exact ⟨g1, g2, g3, g4, g5, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15,
    s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, p1, p2⟩

private theorem pv_coreFacts_pda :
    pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey pvState (pvAcc 4))
      (pvState.mem ((pvAcc 4).dataPtr + DexOff.vaultBump)))
      (pubkeyToBytes (accKey pvState (pvAcc 10))) =
      pubkeyToBytes (accKey pvState (pvAcc 8)) := by
  decide +kernel

private theorem pv_coreFacts_offCurve : ConcreteIsOffCurvePda (accKey pvState (pvAcc 8)) := by
  decide +kernel

private theorem pv_core_geom :
    pvState.txDataAllocated ≤ MAX_TX_DATA_ALLOC ∧
    (∀ a ∈ [pvAcc 4, pvAcc 5, pvAcc 6, pvAcc 3, pvAcc 7, pvAcc 8, pvAcc 9], inAccMem a 88) ∧
    (([pvAcc 4, pvAcc 5, pvAcc 6, pvAcc 3, pvAcc 7, pvAcc 8, pvAcc 9].map (accKey pvState)).Nodup) ∧
    (∀ a ∈ [pvAcc 4, pvAcc 5, pvAcc 6, pvAcc 3, pvAcc 7, pvAcc 8, pvAcc 9],
      a.dataPtr.toNat + (pvState.readU64 (a + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
      pvState.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN) ∧
    ([pvAcc 4, pvAcc 5, pvAcc 6, pvAcc 3, pvAcc 7, pvAcc 8, pvAcc 9].Pairwise fun a b =>
      a.toNat + 88 + (pvState.readU64 (a + ABI.accDataLenOffset)).toNat ≤ b.toNat ∨
      b.toNat + 88 + (pvState.readU64 (b + ABI.accDataLenOffset)).toNat ≤ a.toNat) := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel⟩
  all_goals
    simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
    decide +kernel

private theorem pv_core_dex :
    accOwner pvState (pvAcc 4) = accKey pvState (pvAcc 10) ∧
    pvState.readU64 (pvAcc 4 + ABI.accDataLenOffset) = DexOff.size ∧
    pvState.readU32 ((pvAcc 4).dataPtr + DexOff.magic) = MAGIC_DEX ∧
    accKey pvState (pvAcc 7) = readPubkey pvState ((pvAcc 4).dataPtr + DexOff.quoteMint) ∧
    accKey pvState (pvAcc 8) = readPubkey pvState ((pvAcc 4).dataPtr + DexOff.vaultPda) ∧
    accOwner pvState (pvAcc 5) = accKey pvState (pvAcc 10) ∧
    pvState.readU64 (pvAcc 5 + ABI.accDataLenOffset) = PflOff.size ∧
    pvState.readU32 ((pvAcc 5).dataPtr + PflOff.magic) = MAGIC_PORTFOLIO ∧
    accKey pvState (pvAcc 4) = readPubkey pvState ((pvAcc 5).dataPtr + PflOff.dex) ∧
    accKey pvState (pvAcc 6) = readPubkey pvState ((pvAcc 5).dataPtr + PflOff.owner) ∧
    (1 : UInt64) > 0 ∧
    (1 : UInt64).toNat ≤ (pvState.readU64 ((pvAcc 5).dataPtr + PflOff.capital)).toNat ∧
    (1 : UInt64).toNat ≤ (pvState.readU64 ((pvAcc 4).dataPtr + DexOff.totalCapital)).toNat ∧
    (∀ j : Fin 8, pvState.mem ((pvAcc 5).dataPtr + 144 + UInt64.ofNat j.val * 104) = 0) ∧
    pvState.readU64 ((pvAcc 5).dataPtr + PflOff.totalIm) = 0 ∧
    pvState.readU64 ((pvAcc 5).dataPtr + PflOff.totalLockedMm) = 0 ∧
    (1 : UInt64).toNat ≤ (pvState.readU64 ((pvAcc 4).dataPtr + DexOff.vaultBalance)).toNat := by
  decide +kernel

private theorem pv_core_spl :
    accKey pvState (pvAcc 9) = splTokenProgId ∧
    pvState.readU64 (pvAcc 8 + ABI.accDataLenOffset) = 165 ∧
    pvState.readU64 (pvAcc 7 + ABI.accDataLenOffset) = 82 ∧
    pvState.readU64 (pvAcc 3 + ABI.accDataLenOffset) = 165 ∧
    accOwner pvState (pvAcc 8) = splTokenProgId ∧
    accOwner pvState (pvAcc 7) = splTokenProgId ∧
    accOwner pvState (pvAcc 3) = splTokenProgId ∧
    pvState.mem ((pvAcc 7).dataPtr + 45) = 1 ∧
    pvState.mem ((pvAcc 7).dataPtr + 44) = pvState.mem ((pvAcc 4).dataPtr + DexOff.decimals) ∧
    pvState.mem ((pvAcc 8).dataPtr + 108) = 1 ∧
    pvState.mem ((pvAcc 3).dataPtr + 108) = 1 ∧
    readPubkey pvState (pvAcc 8).dataPtr = accKey pvState (pvAcc 7) ∧
    readPubkey pvState (pvAcc 3).dataPtr = accKey pvState (pvAcc 7) ∧
    pvState.readU32 ((pvAcc 8).dataPtr + 109) = 0 ∧
    pvState.readU32 ((pvAcc 3).dataPtr + 109) = 0 ∧
    readPubkey pvState ((pvAcc 8).dataPtr + 32) = accKey pvState (pvAcc 8) ∧
    (pvState.readU32 ((pvAcc 8).dataPtr + 72) ≠ 1 ∨
      readPubkey pvState ((pvAcc 8).dataPtr + 76) ≠ accKey pvState (pvAcc 8)) ∧
    (1 : UInt64).toNat ≤ (splBalance pvState (pvAcc 8)).toNat ∧
    (splBalance pvState (pvAcc 3)).toNat + (1 : UInt64).toNat < 2 ^ 64 := by
  decide +kernel

private theorem pv_coreFacts : CoreVaultCpiPremises pvState (pvAcc 10) (pvAcc 4) (pvAcc 5) (pvAcc 6)
    (pvAcc 3) (pvAcc 7) (pvAcc 8) (pvAcc 9) 1 := by
  have ⟨g1, g2, g3, g4, g5⟩ := pv_core_geom
  have ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17⟩ := pv_core_dex
  have ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19⟩ :=
    pv_core_spl
  exact ⟨g1, g2, g3, g4, g5, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17,
    s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19,
    pv_coreFacts_pda, pv_coreFacts_offCurve⟩

private theorem ins_parsed {k : UInt8} (hk : k = 0 ∨ k = 1) :
    Parsed10 (insState k) ACC_MEM_LO 10 (insAcc k 0) (insAcc k 1) (insAcc k 2) (insAcc k 3)
      (insAcc k 4) (insAcc k 5) (insAcc k 6) (insAcc k 7) (insAcc k 8) (insAcc k 9)
      (insPid k) (insIx k) := by
  have hv := ins_valid hk
  rcases hk with rfl | rfl
  all_goals
    exact ⟨hv.parseIxOnly_valid, by decide +kernel,
      hv.nextCursor_at (k := 0) (by decide), hv.nextCursor_at (k := 1) (by decide),
      hv.nextCursor_at (k := 2) (by decide), hv.nextCursor_at (k := 3) (by decide),
      hv.nextCursor_at (k := 4) (by decide), hv.nextCursor_at (k := 5) (by decide),
      hv.nextCursor_at (k := 6) (by decide), hv.nextCursor_at (k := 7) (by decide),
      hv.nextCursor_at (k := 8) (by decide)⟩

private theorem ins_guards_nd {k : UInt8} (hk : k = 0 ∨ k = 1) :
    ∀ a ∈ [insAcc k 0, insAcc k 1, insAcc k 2, insAcc k 3, insAcc k 4,
      insAcc k 5, insAcc k 6, insAcc k 7, insAcc k 8, insAcc k 9],
      InsuranceModule.requireNonDup a (insState k) = .ok () (insState k) := by
  rcases hk with rfl | rfl
  all_goals
    intro a ha
    refine (requireNonDup_ok_iff ..).mpr ⟨?_, rfl⟩
    revert a ha
    simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
    decide +kernel

private abbrev InsGuardsProp (k : UInt8) : Prop :=
  ((insState k).readU8 (insAcc k 0 + ABI.accIsWritableOffset) != 0) = true ∧
  ((insState k).readU8 (insAcc k 1 + ABI.accIsWritableOffset) != 0) = true ∧
  ((insState k).readU8 (insAcc k 2 + ABI.accIsSignerOffset) != 0) = true ∧
  readPubkey (insState k) (insAcc k 0).ownerPtr = readPubkey (insState k) (insPid k) ∧
  InsPoolOff.size ≤ (insState k).readU64 (insAcc k 0 + ABI.accDataLenOffset) ∧
  (insState k).readU32 ((insAcc k 0).dataPtr + InsPoolOff.magic) = MAGIC_INS_POOL ∧
  readPubkey (insState k) (insAcc k 9).keyPtr =
    readPubkey (insState k) ((insAcc k 0).dataPtr + InsPoolOff.percolatorProg) ∧
  readPubkey (insState k) (insAcc k 3).keyPtr =
    readPubkey (insState k) ((insAcc k 0).dataPtr + InsPoolOff.dex) ∧
  readPubkey (insState k) (insAcc k 4).keyPtr =
    readPubkey (insState k) ((insAcc k 0).dataPtr + InsPoolOff.market) ∧
  readPubkey (insState k) (insAcc k 6).keyPtr =
    readPubkey (insState k) ((insAcc k 0).dataPtr + InsPoolOff.quoteMint) ∧
  readPubkey (insState k) (insAcc k 1).ownerPtr = readPubkey (insState k) (insPid k) ∧
  (insState k).readU64 (insAcc k 1 + ABI.accDataLenOffset) = InsRecOff.size ∧
  (insState k).readU32 ((insAcc k 1).dataPtr + InsRecOff.magic) = MAGIC_INS_RECPT ∧
  readPubkey (insState k) ((insAcc k 1).dataPtr + InsRecOff.pool) =
    readPubkey (insState k) (insAcc k 0).keyPtr ∧
  readPubkey (insState k) ((insAcc k 1).dataPtr + InsRecOff.owner) =
    readPubkey (insState k) (insAcc k 2).keyPtr ∧
  0 < (insState k).readU64 ((insIx k).ptr + 1) ∧
  (insState k).readU64 ((insAcc k 1).dataPtr + InsRecOff.shares) ≤
    (insState k).readU64 ((insAcc k 0).dataPtr + InsPoolOff.totalShares) ∧
  (insState k).readU64 ((insIx k).ptr + 1) ≤
    (insState k).readU64 ((insAcc k 1).dataPtr + InsRecOff.shares) ∧
  0 < (insState k).readU64 ((insAcc k 0).dataPtr + InsPoolOff.totalShares)

private theorem ins_guards_body0 : InsGuardsProp 0 := by decide +kernel
private theorem ins_guards_body1 : InsGuardsProp 1 := by decide +kernel
private theorem ins_guards_body (k : UInt8) (hk : k = 0 ∨ k = 1) : InsGuardsProp k :=
  hk.elim (fun h => h ▸ ins_guards_body0) (fun h => h ▸ ins_guards_body1)

private theorem ins_guards (k : UInt8) (hk : k = 0 ∨ k = 1) :
    WdGuards (insState k) (insAcc k 0) (insAcc k 1) (insAcc k 2) (insAcc k 3) (insAcc k 4)
      (insAcc k 5) (insAcc k 6) (insAcc k 7) (insAcc k 8) (insAcc k 9) (insPid k) (insIx k) := by
  have ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19⟩ :=
    ins_guards_body k hk
  exact ⟨ins_guards_nd hk, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
    b16, b17, b18, b19⟩

private theorem ins_pool_pda {k : UInt8} (hk : k = 0 ∨ k = 1) :
    pdaDerive (insSeedBytes (poolTag k) (readPubkey (insState k) ((insAcc k 4).keyPtr))
      ((insState k).readU64 ((insAcc k 0).dataPtr + InsPoolOff.cooldownSlots))
      ((insState k).readU64 ((insAcc k 0).dataPtr + InsPoolOff.withdrawDelaySlots))
      ((insState k).readU8 ((insAcc k 0).dataPtr + InsPoolOff.bump))) (insState k).callerProgramId =
      pubkeyToBytes (accKey (insState k) (insAcc k 0)) ∧
    ConcreteIsOffCurvePda (accKey (insState k) (insAcc k 0)) := by
  rcases hk with rfl | rfl
  all_goals exact ⟨by decide +kernel, by decide +kernel⟩

private theorem ins_initial (k : UInt8) (hk : k = 0 ∨ k = 1) :
    EndToEndPoolHyps k (insState k) ACC_MEM_LO 10 (insAcc k 0) (insAcc k 1) (insAcc k 2)
      (insAcc k 3) (insAcc k 4) (insAcc k 5) (insAcc k 6) (insAcc k 7) (insAcc k 8) (insAcc k 9)
      (insPid k) (insIx k) 2000 := by
  have hp := ins_parsed hk
  have hg := ins_guards k hk
  have hcf := ins_coreFacts k hk
  have ⟨hPda, hOff⟩ := ins_pool_pda hk
  have hVal : wdPayNat (insState k) (insIx k) (insAcc k 0).dataPtr (insAcc k 1).dataPtr 2000 = 1 := by
    rcases hk with rfl | rfl
    all_goals decide +kernel
  have hCoreCpi : ∀ payout : UInt64,
      payout.toNat = wdPayNat (insState k) (insIx k) (insAcc k 0).dataPtr (insAcc k 1).dataPtr 2000 →
      payout > 0 → CorePoolCpiPremises k (insState k) (insAcc k 9) (insAcc k 3) (insAcc k 4)
        (insAcc k 0) (insAcc k 5) (insAcc k 6) (insAcc k 7) (insAcc k 8) payout := fun payout hp' _ => by
    have eq : payout = 1 := UInt64.toNat_inj.mp (hp'.trans hVal)
    subst payout
    exact hcf
  rcases hk with rfl | rfl
  all_goals
    refine ⟨hp, hg, wdMinOk_legacy _ _ _ _ _ (by decide), by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, zero_gt_elim (by decide +kernel),
      zero_gt_elim (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, ⟨defaultCpiHandler, rfl⟩, by decide +kernel, by decide +kernel, by decide +kernel,
      ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      hPda, hOff, ?_, ?_, by decide +kernel, hCoreCpi⟩
    all_goals
      simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
      decide +kernel

private theorem avoids_wall {a : Accs} {p len : UInt64}
    (r : spansDisjoint p len a.receipt 240) (o : spansDisjoint p len a.owner 88)
    (t : spansDisjoint p len (a.vault.dataPtr + PvOff.totalShares) 8)
    (q : spansDisjoint p len (a.vault.dataPtr + PvOff.totalPendingShares) 8) :
    CpiBufAuto.Avoids p len (Wall a) := fun x hx hw => by
  rcases hw with ((hr | ho) | ht) | hq
  · exact not_inSpan_of_spansDisjoint r hr hx
  · exact not_inSpan_of_spansDisjoint o ho hx
  · exact not_inSpan_of_spansDisjoint t ht hx
  · exact not_inSpan_of_spansDisjoint q hq hx

private theorem pv_checks_body :
    (decide (11 ≥ 11) && decide (pvIx.len ≥ 9)) = true ∧
    (pvState.readU8 pvAccs.vault == ABI.nonDupMarker) = true ∧
    (pvState.readU8 pvAccs.receipt == ABI.nonDupMarker) = true ∧
    (pvState.readU8 pvAccs.owner == ABI.nonDupMarker) = true ∧
    (pvState.readU8 pvAccs.destTok == ABI.nonDupMarker) = true ∧
    (pvState.readU8 pvAccs.dex == ABI.nonDupMarker) = true ∧
    (pvState.readU8 pvAccs.vaultPfl == ABI.nonDupMarker) = true ∧
    (pvState.readU8 pvAccs.vaultAuthPda == ABI.nonDupMarker) = true ∧
    (pvState.readU8 pvAccs.mint == ABI.nonDupMarker) = true ∧
    (pvState.readU8 pvAccs.dexVault == ABI.nonDupMarker) = true ∧
    (pvState.readU8 pvAccs.tokProg == ABI.nonDupMarker) = true ∧
    (pvState.readU8 pvAccs.percProg == ABI.nonDupMarker) = true ∧
    (pvState.readU8 (pvAccs.owner + ABI.accIsSignerOffset) != 0) = true ∧
    (pvState.readU8 (pvAccs.vault + ABI.accIsWritableOffset) != 0) = true ∧
    (pvState.readU8 (pvAccs.receipt + ABI.accIsWritableOffset) != 0) = true ∧
    (pvState.readU8 (pvAccs.owner + ABI.accIsWritableOffset) != 0) = true ∧
    (!decide (readPubkey pvState pvAccs.receipt.keyPtr = readPubkey pvState pvAccs.owner.keyPtr)) = true ∧
    decide (readPubkey pvState pvAccs.vault.ownerPtr = readPubkey pvState pvPid) = true ∧
    (pvState.readU64 (pvAccs.vault + ABI.accDataLenOffset) == PvOff.size) = true ∧
    (pvState.readU32 (pvAccs.vault.dataPtr + PvOff.magic) == MAGIC_PVAULT) = true ∧
    decide (readPubkey pvState pvAccs.percProg.keyPtr =
      readPubkey pvState (pvAccs.vault.dataPtr + PvOff.percProg)) = true ∧
    decide (readPubkey pvState pvAccs.dex.keyPtr =
      readPubkey pvState (pvAccs.vault.dataPtr + PvOff.dex)) = true ∧
    (pvState.readU64 (pvAccs.tokProg.keyPtr + 0) == SPL_TOK_W0 &&
      pvState.readU64 (pvAccs.tokProg.keyPtr + 8) == SPL_TOK_W1 &&
      pvState.readU64 (pvAccs.tokProg.keyPtr + 16) == SPL_TOK_W2 &&
      pvState.readU64 (pvAccs.tokProg.keyPtr + 24) == SPL_TOK_W3) = true ∧
    decide (readPubkey pvState pvAccs.receipt.ownerPtr = readPubkey pvState pvPid) = true ∧
    (pvState.readU64 (pvAccs.receipt + ABI.accDataLenOffset) == PvRecOff.size) = true ∧
    (pvState.readU32 (pvAccs.receipt.dataPtr + PvRecOff.magic) == MAGIC_PVREC) = true ∧
    decide (readPubkey pvState (pvAccs.receipt.dataPtr + PvRecOff.vault) =
      readPubkey pvState pvAccs.vault.keyPtr) = true ∧
    decide (readPubkey pvState (pvAccs.receipt.dataPtr + PvRecOff.owner) =
      readPubkey pvState pvAccs.owner.keyPtr) = true := by
  decide +kernel

private theorem pv_checks : VaultHeaderChecks pvAccs pvIx pvPid pvState := by
  have ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19,
    g20, g21, g22, g23, g24, g25, g26, g27⟩ := pv_checks_body
  exact ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19,
    g20, g21, g22, g23, g24, g25, g26, g27⟩

private theorem pv_lay : Lay pvAccs pvIx := by
  constructor
  all_goals decide +kernel

private theorem pv_payment : PayHyps pvAccs pvIx pvState := by
  refine ⟨by
      simp only [Hdrs, Seven, List.forall_mem_append, List.forall_mem_cons, List.mem_nil_iff,
        false_implies, implies_true, and_true]
      decide +kernel, by
      simp only [Seven, List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
      decide +kernel, ⟨pv_coreFacts.nodup, by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩,
      by decide +kernel, rfl, ?_, ?_⟩
  · refine ⟨?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
    all_goals
      simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
      decide +kernel
  · have sep : ∀ v ∈ Hdrs pvAccs,
        spansDisjoint v 88 pvAccs.receipt 240 ∧ spansDisjoint v 88 pvAccs.owner 88 ∧
        spansDisjoint v 88 (pvAccs.vault.dataPtr + PvOff.totalShares) 8 ∧
        spansDisjoint v 88 (pvAccs.vault.dataPtr + PvOff.totalPendingShares) 8 := by
      simp only [Hdrs, Seven, List.forall_mem_append, List.forall_mem_cons, List.mem_nil_iff,
        false_implies, implies_true, and_true]
      decide +kernel
    intro v hv
    obtain ⟨r, o, t, q⟩ := sep v hv
    exact avoids_wall r o t q
  · have sep : ∀ v ∈ Seven pvAccs,
        pvAccs.receipt.toNat + 240 ≤ v.toNat ∧ pvAccs.owner.toNat + 88 ≤ v.toNat ∧
        pvAccs.vault.dataPtr.toNat + PvOff.size.toNat ≤ v.toNat := by
      simp only [Seven, List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
      decide +kernel
    intro x ⟨v, hv, lo, _⟩
    obtain ⟨r, o, t⟩ := sep v hv
    exact ⟨fun h => by
        have upper : x.toNat < pvAccs.receipt.toNat + 240 := h.2
        omega,
      fun h => by
        have upper : x.toNat < pvAccs.owner.toNat + 88 := h.2
        omega,
      fun h => by
        have upper : x.toNat < pvAccs.vault.dataPtr.toNat + PvOff.size.toNat := h.2
        omega⟩

private theorem pv_initial : EndToEndVaultHyps ACC_MEM_LO pvAccs pvIx pvPid pvState := by
  refine ⟨⟨fixtureSpecs pvAccounts, pv_valid, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl⟩, pv_checks, by decide +kernel, by decide +kernel, pv_lay,
      ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
        fun j hj => by
          have fin : ∀ k : Fin 8, pvState.readU8 (pvAccs.vaultPfl.dataPtr + PflOff.headerSize +
              UInt64.ofNat k.val * PflOff.legStride + LegOff.active) = 0 := by decide +kernel
          simpa only [UInt64.ofNat_toNat] using fin ⟨j.toNat, hj⟩⟩,
      ⟨by decide +kernel, by decide +kernel, fun _ => by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel,
        avoids_wall (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
        avoids_wall (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
      pv_payment, ?_, ⟨defaultCpiHandler, rfl⟩, fun _ => by
        have pay : payoutOf pvAccs pvIx pvState = 1 := by decide +kernel
        rw [pay]
        exact pv_coreFacts⟩
  have sep : ∀ v ∈ Seven pvAccs ++ [pvAccs.percProg],
      inAccMem v 1064 ∧ spansDisjoint v 1064 pvAccs.receipt 240 ∧ spansDisjoint v 1064 pvAccs.owner 88 ∧
      spansDisjoint v 1064 (pvAccs.vault.dataPtr + PvOff.totalShares) 8 ∧
      spansDisjoint v 1064 (pvAccs.vault.dataPtr + PvOff.totalPendingShares) 8 := by
    simp only [Seven, List.forall_mem_append, List.forall_mem_cons, List.mem_nil_iff, false_implies,
      implies_true, and_true]
    decide +kernel
  intro v hv
  obtain ⟨mem, r, o, t, q⟩ := sep v hv
  exact ⟨mem, avoids_wall r o t q⟩

private theorem ins_witness_of (k : UInt8) (hk : k = 0 ∨ k = 1) :
    ∃ v, InsuranceModule.dispatch ACC_MEM_LO (insState k) = .ok () v ∧
      splBalance v (insAcc k 5) = 101 ∧ splBalance v (insAcc k 7) = 1999 ∧
      v.readU64 ((insAcc k 0).dataPtr + InsPoolOff.totalShares) = 1999 ∧
      v.readU64 ((insAcc k 1).dataPtr + InsRecOff.shares) = 99 := by
  have hInit := ins_initial k hk
  have hKind : (insState k).readU8 ((insAcc k 0).dataPtr + InsPoolOff.poolKind) = k := by
    rcases hk with rfl | rfl
    all_goals decide +kernel
  have hVal : wdPayNat (insState k) (insIx k) (insAcc k 0).dataPtr (insAcc k 1).dataPtr 2000 = 1 := by
    rcases hk with rfl | rfl
    all_goals decide +kernel
  have hOp : (2 : UInt8) = (insState k).readU8 ((insIx k).ptr + 0) := by
    rcases hk with rfl | rfl
    all_goals decide +kernel
  have hOut : splBalance (insState k) (insAcc k 5) + 1 = 101 ∧
      splBalance (insState k) (insAcc k 7) - 1 = 1999 ∧
      (insState k).readU64 ((insAcc k 0).dataPtr + InsPoolOff.totalShares) -
        (insState k).readU64 ((insIx k).ptr + 1) = 1999 ∧
      (insState k).readU64 ((insAcc k 1).dataPtr + InsRecOff.shares) -
        (insState k).readU64 ((insIx k).ptr + 1) = 99 := by
    rcases hk with rfl | rfl
    all_goals decide +kernel
  obtain ⟨v, run, hps, hrs, pay⟩ := handleWithdraw_end_to_end hInit hKind
  obtain ⟨amount, amountEq, db, vb, _⟩ := pay (by
    rw [hVal]
    decide)
  have eq : amount = 1 := UInt64.toNat_inj.mp (amountEq.trans hVal)
  subst amount
  refine ⟨v, ?_, db.trans hOut.1, vb.trans hOut.2.1, hps.trans hOut.2.2.1, hrs.trans hOut.2.2.2⟩
  unfold InsuranceModule.dispatch
  rw [bind_run hInit.parsed.parse]
  refine bind_step (guard (by decide : decide ((9 : UInt64) ≥ 1) = true)) ?_
  refine bind_step ((loadU8_ok_iff (insIx k).ptr 0 2 (insState k) (insState k)).mpr ⟨hOp, rfl⟩) ?_
  exact run

/-- Permanent positive-payout regressions: insurance and buffer each pay exactly one token,
    through module dispatch, the public end-to-end theorem, linked Core, and real SPL. -/
theorem ins_withdraw_end_to_end_witness :
    (∃ v, InsuranceModule.dispatch ACC_MEM_LO (insState 0) = .ok () v ∧
      splBalance v (insAcc 0 5) = 101 ∧ splBalance v (insAcc 0 7) = 1999 ∧
      v.readU64 ((insAcc 0 0).dataPtr + InsPoolOff.totalShares) = 1999 ∧
      v.readU64 ((insAcc 0 1).dataPtr + InsRecOff.shares) = 99) ∧
    (∃ v, InsuranceModule.dispatch ACC_MEM_LO (insState 1) = .ok () v ∧
      splBalance v (insAcc 1 5) = 101 ∧ splBalance v (insAcc 1 7) = 1999 ∧
      v.readU64 ((insAcc 1 0).dataPtr + InsPoolOff.totalShares) = 1999 ∧
      v.readU64 ((insAcc 1 1).dataPtr + InsRecOff.shares) = 99) ∧
    wdPayNat (insState 0) (insIx 0) (insAcc 0 0).dataPtr (insAcc 0 1).dataPtr 2000 = 1 ∧
    wdPayNat (insState 1) (insIx 1) (insAcc 1 0).dataPtr (insAcc 1 1).dataPtr 2000 = 1 ∧
    0 < wdPayNat (insState 0) (insIx 0) (insAcc 0 0).dataPtr (insAcc 0 1).dataPtr 2000 ∧
    0 < wdPayNat (insState 1) (insIx 1) (insAcc 1 0).dataPtr (insAcc 1 1).dataPtr 2000 :=
  ⟨ins_witness_of 0 (Or.inl rfl), ins_witness_of 1 (Or.inr rfl), by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- Permanent positive-payout vault regression: burn one share and pay exactly one token
    through real vault dispatch and `handleWithdrawVault_end_to_end`. -/
theorem vault_withdraw_end_to_end_witness :
    payoutOf pvAccs pvIx pvState = 1 ∧ (payoutOf pvAccs pvIx pvState).toNat > 0 ∧
    ∃ v, PercolatorVault.dispatch ACC_MEM_LO pvState = .ok () v ∧
      splBalance v pvAccs.destTok = 101 ∧ splBalance v pvAccs.dexVault = 1999 ∧
      v.readU64 (pvAccs.vault.dataPtr + PvOff.totalShares) = 1999 ∧
      v.readU64 (pvAccs.receipt.dataPtr + PvRecOff.shares) = 99 := by
  have pay : payoutOf pvAccs pvIx pvState = 1 := by decide +kernel
  obtain ⟨v, run, post⟩ := vault_withdraw_dispatch_end_to_end pv_initial (by decide +kernel)
  obtain ⟨_, total, _, receipt, db, vb, _, _⟩ := post
  have hPos : (payoutOf pvAccs pvIx pvState).toNat > 0 := by
    rw [pay]
    decide
  refine ⟨pay, hPos, v, run, ?_, ?_, ?_, ?_⟩
  · rw [db, pay]
    decide +kernel
  · rw [vb, pay]
    decide +kernel
  · rw [total]
    decide +kernel
  · exact (receipt.1 (by decide +kernel)).trans (by decide +kernel)

end Percolator.Verify.TypedVaultCpiDischarge

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultCpiDischarge."
