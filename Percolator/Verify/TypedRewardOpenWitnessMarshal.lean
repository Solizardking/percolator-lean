import Percolator.Verify.TypedRewardOpenWitnessCore
import Percolator.Verify.TypedRewardLinkedCpiHelpers

/-!
Positional resolution, marshaling existence, and callee slot/data readback for the 7-account
`cpiClaimReward` CPI (`[dex, mkt, rewAuth, qMint, vaultPda, destTok, qTokProg]`).
-/

namespace Percolator.Verify.TypedRewardOpenWitnessMarshal

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.Core Percolator.RewardModule
open Percolator.Verify.TypedCoreCpiDischarge
open Percolator.Verify.TypedRewardFullTrace
open Percolator.Verify.TypedRewardOpenWitnessSpl

/-- Caller-side premises for constructive execution of `cpiClaimReward` through compiled Core. -/
structure ClaimCallerPre (s : SvmState)
    (percProg dex mkt rewAuth qMint vaultPda destTok qTokProg : AccountView) (amount : UInt64) : Prop where
  txAlloc : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC
  mems : ∀ a ∈ [dex, mkt, rewAuth, qMint, vaultPda, destTok, qTokProg], inAccMem a 88
  nodup : ([dex, mkt, rewAuth, qMint, vaultPda, destTok, qTokProg].map (accKey s)).Nodup
  lens : ∀ a ∈ [dex, mkt, rewAuth, qMint, vaultPda, destTok, qTokProg],
    a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
    s.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN
  slotsDisj : ([dex, mkt, rewAuth, qMint, vaultPda, destTok, qTokProg]).Pairwise fun a b =>
    a.toNat + 88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat ≤ b.toNat ∨
    b.toNat + 88 + (s.readU64 (b + ABI.accDataLenOffset)).toNat ≤ a.toNat
  dexOwn : accOwner s dex = accKey s percProg
  dexLen : s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size
  dexMagic : s.readU32 (AccountView.dataPtr dex + DexOff.magic) = MAGIC_DEX
  mktOwn : accOwner s mkt = accKey s percProg
  mktLen : s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size
  mktMagic : s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET
  mktDex : accKey s dex = readPubkey s (AccountView.dataPtr mkt + MktOff.dex)
  authNZ : readPubkey s (AccountView.dataPtr mkt + MktOff.rewardRecipient) ≠ Pubkey.zero
  authEq : accKey s rewAuth = readPubkey s (AccountView.dataPtr mkt + MktOff.rewardRecipient)
  tokKey : accKey s qTokProg = splTokenProgId
  dexMint : accKey s qMint = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint)
  dexVault : accKey s vaultPda = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda)
  mintOwn : accOwner s qMint = splTokenProgId
  vaultOwn : accOwner s vaultPda = splTokenProgId
  destOwn : accOwner s destTok = splTokenProgId
  mintSz : s.readU64 (qMint + ABI.accDataLenOffset) = 82
  vaultSz : s.readU64 (vaultPda + ABI.accDataLenOffset) = 165
  destSz : s.readU64 (destTok + ABI.accDataLenOffset) = 165
  mintInit : s.mem (AccountView.dataPtr qMint + 45) = 1
  mintDec : s.mem (AccountView.dataPtr qMint + 44) = s.mem (AccountView.dataPtr dex + DexOff.decimals)
  vaultInit : s.mem (AccountView.dataPtr vaultPda + 108) = 1
  destInit : s.mem (AccountView.dataPtr destTok + 108) = 1
  vaultMint : readPubkey s (AccountView.dataPtr vaultPda) = accKey s qMint
  destMint : readPubkey s (AccountView.dataPtr destTok) = accKey s qMint
  vaultNN : s.readU32 (AccountView.dataPtr vaultPda + 109) = 0
  destNN : s.readU32 (AccountView.dataPtr destTok + 109) = 0
  vaultAuth : readPubkey s (AccountView.dataPtr vaultPda + 32) = accKey s vaultPda
  noDel : s.readU32 (AccountView.dataPtr vaultPda + 72) ≠ 1 ∨
    readPubkey s (AccountView.dataPtr vaultPda + 76) ≠ accKey s vaultPda
  amtPos : amount > 0
  rewGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr mkt + MktOff.rewardAccrued)).toNat
  totGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)).toNat
  vBalGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat
  debit : amount.toNat ≤ (splBalance s vaultPda).toNat
  credit : (splBalance s destTok).toNat + amount.toNat < 2 ^ 64
  dexVaultPda : pdaDerive
    (pda3SeedsBytes TAG_DEX_VAULT (accKey s dex) (s.mem (AccountView.dataPtr dex + DexOff.vaultBump)))
    (pubkeyToBytes (accKey s percProg)) = pubkeyToBytes (accKey s vaultPda)
  dexVaultOffCurve : ConcreteIsOffCurvePda (accKey s vaultPda)

theorem claim_above_u64 {s u : SvmState} {call : CpiCallArgs} {prog : AccountView}
    {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec s u call prog ix entries views) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {p : Ptr} (hLo : STACK_MEM_HI.toNat ≤ p.toNat) (hNW : p.toNat + 8 ≤ 2 ^ 64) :
    u.readU64 p = s.readU64 p :=
  readU64_eq_of_memEqRange hNW fun x hx => wire.above x (by
    have := hx.1
    omega)

theorem claim_above_pk {s u : SvmState} {call : CpiCallArgs} {prog : AccountView}
    {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec s u call prog ix entries views) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {p : Ptr} (hLo : STACK_MEM_HI.toNat ≤ p.toNat) (hNW : p.toNat + 32 ≤ 2 ^ 64) :
    readPubkey u p = readPubkey s p :=
  readPubkey_eq_of_memEqRange hNW fun x hx => wire.above x (by
    have := hx.1
    omega)

private theorem claim_above_key {s u : SvmState} {call : CpiCallArgs} {prog : AccountView}
    {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec s u call prog ix entries views) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {a : AccountView} (hW : AccWindow a) : readPubkey u a.keyPtr = accKey s a := by
  have h1 := hW.1
  have h2 := hW.2
  have h8 : ABI.accKeyOffset.toNat = 8 := rfl
  have hK : a.keyPtr.toNat = a.toNat + 8 := u64_add_toNat_noWrap (by omega)
  exact claim_above_pk wire hi (by omega) (by omega)

private theorem expInfos_keys {s u : SvmState} {call : CpiCallArgs} {prog : AccountView}
    {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec s u call prog ix entries views) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (p : Ptr) (vs : List AccountView) (wins : ∀ a ∈ vs, AccWindow a) :
    (expectedCpiInfosList s p vs).map (cpiInfoKey u.mem) = vs.map (accKey s) := by
  induction vs generalizing p with
  | nil => rfl
  | cons a rest ih =>
    simp only [expectedCpiInfosList, expectedCpiInfo, List.map_cons, cpiInfoKey]
    rw [memReadPubkey_eq_readPubkey u, claim_above_key wire hi (wins a List.mem_cons_self),
      ih (p + 56) fun b hb => wins b (List.mem_cons_of_mem a hb)]

private theorem expMetas_keys {s u : SvmState} {call : CpiCallArgs} {prog : AccountView}
    {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec s u call prog ix entries views) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (es : List MetaEntry) (wins : ∀ e ∈ es, AccWindow e.1) :
    (expectedCpiMetasList es).map (cpiMetaKey u.mem) = es.map (fun e => accKey s e.1) := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨a, w, sg⟩
    simp only [expectedCpiMetasList, expectedCpiMeta, List.map_cons, cpiMetaKey]
    rw [memReadPubkey_eq_readPubkey u, claim_above_key wire hi (wins (a, w, sg) List.mem_cons_self),
      ih fun b hb => wins b (List.mem_cons_of_mem _ hb)]

theorem claim_resolve {s u : SvmState} {call : CpiCallArgs} {prog : AccountView}
    {ix : LeanSVM.ByteSlice} {dex mkt auth mint vault dest tok : AccountView}
    (wire : CpiInvokeSpec s u call prog ix (claimEntries dex mkt auth mint vault dest tok)
      [dex, mkt, auth, mint, vault, dest, tok])
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (wins : ∀ a ∈ [dex, mkt, auth, mint, vault, dest, tok], AccWindow a)
    (nodup : ([dex, mkt, auth, mint, vault, dest, tok].map (accKey s)).Nodup) :
    let inv := call.inv u
    resolveCpiInfos u.mem inv = some inv.infos ∧
    inv.infos.length = 7 ∧
    cpiCalleeAccSpecs u.mem inv = inv.infos.map (cpiCalleeAccSpec u.mem inv) ∧
    (inv.infos.map (cpiInfoKey u.mem)).Nodup ∧
    inv.infos = expectedCpiInfosList s call.infosPtr [dex, mkt, auth, mint, vault, dest, tok] := by
  intro inv
  have hInfos := wire.infos
  have hLenI : inv.infos.length = 7 := by
    rw [hInfos]
    rfl
  have hMapI : inv.infos.map (cpiInfoKey u.mem) =
      [dex, mkt, auth, mint, vault, dest, tok].map (accKey s) := by
    rw [hInfos]
    exact expInfos_keys wire hi call.infosPtr _ wins
  have hNdI : (inv.infos.map (cpiInfoKey u.mem)).Nodup := hMapI ▸ nodup
  have hMapM : (decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat).map (cpiMetaKey u.mem) =
      inv.infos.map (cpiInfoKey u.mem) := by
    rw [wire.metas, hMapI]
    exact expMetas_keys wire hi _ fun e he => by
      simp only [claimEntries, List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals exact wins _ (by simp)
  have hRes : resolveCpiInfos u.mem inv = some inv.infos := by
    unfold resolveCpiInfos
    rw [hMapM]
    exact cpi_resolveKeys_positional_of_nodup (cpiInfoKey u.mem) inv.infos hNdI
  have hSpecs : cpiCalleeAccSpecs u.mem inv = inv.infos.map (cpiCalleeAccSpec u.mem inv) := by
    unfold cpiCalleeAccSpecs
    rw [hRes]
    exact cpiCalleeAccSpecsOf_eq_map_of_nodup u.mem inv inv.infos hNdI
  exact ⟨hRes, hLenI, hSpecs, hNdI, hInfos⟩

private theorem totBytes_le {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (infos : List CpiAccountInfo) (hMax : ∀ info ∈ infos, info.dataLen ≤ MAX_ACCOUNT_DATA_LEN) :
    totalAccsBytes (infos.map (cpiCalleeAccSpec mem inv)) ≤ infos.length * 10_496_104 ∧
    ∀ info ∈ infos, info.dataLen.toNat + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
  induction infos with
  | nil => exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | cons a rest ih =>
    have ha := hMax a List.mem_cons_self
    have hM : MAX_ACCOUNT_DATA_LEN.toNat = 10_485_760 := rfl
    have hR : ABI.accStrideRoundAdd.toNat = 10343 := by decide
    have hLe := UInt64.le_iff_toNat_le.mp ha
    have hStr := accStride_bounds a.dataLen (by omega)
    have hRec := ih fun x hx => hMax x (List.mem_cons_of_mem a hx)
    refine ⟨?_, fun x hx => ?_⟩
    · simp only [List.map_cons, List.length_cons, Nat.succ_mul]
      change ((a.dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat +
        totalAccsBytes (rest.map (cpiCalleeAccSpec mem inv)) ≤ _
      omega
    · rcases List.mem_cons.mp hx with rfl | htl
      · omega
      · exact hRec.2 x htl

theorem claim_marshal_some {s u : SvmState} {call : CpiCallArgs} {prog : AccountView}
    {ix : LeanSVM.ByteSlice} {dex mkt auth mint vault dest tok : AccountView}
    (wire : CpiInvokeSpec s u call prog ix (claimEntries dex mkt auth mint vault dest tok)
      [dex, mkt, auth, mint, vault, dest, tok])
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (wins : ∀ a ∈ [dex, mkt, auth, mint, vault, dest, tok], AccWindow a)
    (nodup : ([dex, mkt, auth, mint, vault, dest, tok].map (accKey s)).Nodup)
    (hMax : ∀ a ∈ [dex, mkt, auth, mint, vault, dest, tok],
      s.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN)
    (hIx9 : ix.len = 9) (calleeId : Pubkey) :
    ∃ cs, marshalCpiCalleeState calleeId u.mem (call.inv u) = some cs := by
  obtain ⟨hRes, hLenI, hSpecs, -, hInfos⟩ := claim_resolve wire hi wins nodup
  have hInfoMax : ∀ info ∈ (call.inv u).infos, info.dataLen ≤ MAX_ACCOUNT_DATA_LEN := fun info hm => by
    rw [hInfos] at hm
    simp only [expectedCpiInfosList, expectedCpiInfo, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact hMax _ (by simp)
  obtain ⟨hTot, hSm⟩ := totBytes_le (mem := u.mem) (inv := call.inv u) (call.inv u).infos hInfoMax
  have hBnd : CpiCalleeMarshalBounds u.mem (call.inv u) := by
    unfold CpiCalleeMarshalBounds
    rw [hRes]
    dsimp only
    rw [hLenI, hSpecs]
    have hAccLo : ACC_MEM_LO.toNat = 0x4_0000_0000 := rfl
    have hDl : (call.inv u).dataLen.toNat = 9 := by
      rw [wire.dataLen, hIx9]
      rfl
    exact ⟨by omega, hSm, by omega⟩
  unfold marshalCpiCalleeState marshalCpiCalleeStateWith
  rw [(cpiCalleeMarshalBoundsBool_eq_true_iff u.mem (call.inv u)).mpr hBnd]
  exact ⟨_, rfl⟩

theorem claim_slot_info {s u : SvmState} {call : CpiCallArgs} {prog : AccountView}
    {ix : LeanSVM.ByteSlice} {dex mkt auth mint vault dest tok : AccountView}
    (wire : CpiInvokeSpec s u call prog ix (claimEntries dex mkt auth mint vault dest tok)
      [dex, mkt, auth, mint, vault, dest, tok])
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (mems : ∀ a ∈ [dex, mkt, auth, mint, vault, dest, tok], inAccMem a 88)
    (nodup : ([dex, mkt, auth, mint, vault, dest, tok].map (accKey s)).Nodup)
    (k : Nat) (hk : k < 7) {v : AccountView} {pInfo : Ptr}
    (hVk : [dex, mkt, auth, mint, vault, dest, tok][k]? = some v)
    (hIk : (call.inv u).infos[k]? = some (expectedCpiInfo s pInfo v)) :
    let inv := call.inv u
    ∃ (hRes : resolveCpiInfos u.mem inv = some inv.infos) (hkL : k < inv.infos.length),
      ((cpiCalleeAccSpecs u.mem inv)[k]'(by
        rw [cpiCalleeAccSpecs_length hRes]
        exact hkL)).isDup = false ∧
      (inv.infos[k]'hkL).dataLen = s.readU64 (v + ABI.accDataLenOffset) ∧
      (inv.infos[k]'hkL).dataPtr = v.dataPtr ∧
      STACK_MEM_HI.toNat ≤ v.toNat := by
  have wins : ∀ a ∈ [dex, mkt, auth, mint, vault, dest, tok], AccWindow a := fun a ha =>
    AccWindow.of_inAccMem88 (mems a ha)
  obtain ⟨hRes, hLenI, hSpecs, -, -⟩ := claim_resolve wire hi wins nodup
  have hkL : k < (call.inv u).infos.length := hLenI.symm ▸ hk
  have hInfoK : (call.inv u).infos[k]'hkL = expectedCpiInfo s pInfo v :=
    Option.some.inj ((List.getElem?_eq_getElem hkL).symm.trans hIk)
  refine ⟨hRes, hkL, ?_, hInfoK.symm ▸ rfl, hInfoK.symm ▸ rfl, (mems v (List.mem_of_getElem? hVk)).1⟩
  simp only [hSpecs, List.getElem_map]
  rfl

theorem claim_data_u64 {calleeId : Pubkey} {s u cs : SvmState} {call : CpiCallArgs} {prog : AccountView}
    {ix : LeanSVM.ByteSlice} {dex mkt auth mint vault dest tok : AccountView}
    (wire : CpiInvokeSpec s u call prog ix (claimEntries dex mkt auth mint vault dest tok)
      [dex, mkt, auth, mint, vault, dest, tok])
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (mems : ∀ a ∈ [dex, mkt, auth, mint, vault, dest, tok], inAccMem a 88)
    (nodup : ([dex, mkt, auth, mint, vault, dest, tok].map (accKey s)).Nodup)
    (hM : marshalCpiCalleeState calleeId u.mem (call.inv u) = some cs)
    (k : Nat) (hk : k < 7) {v : AccountView} {pInfo : Ptr}
    (hVk : [dex, mkt, auth, mint, vault, dest, tok][k]? = some v)
    (hIk : (call.inv u).infos[k]? = some (expectedCpiInfo s pInfo v))
    {off : UInt64} (hFit : off.toNat + 8 ≤ (s.readU64 (v + ABI.accDataLenOffset)).toNat)
    (hNW : v.dataPtr.toNat + off.toNat + 8 ≤ 2 ^ 64) :
    cs.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k) + off) =
      s.readU64 (v.dataPtr + off) := by
  obtain ⟨hRes, hkL, hND, hDL, hDP, hLo⟩ := claim_slot_info wire hi mems nodup k hk hVk hIk
  have h1 := marshalCpiCalleeState_data_u64 hM hRes hkL hND (hoff := hDL.symm ▸ hFit) (hSrcNW := hDP.symm ▸ hNW)
  rw [UInt64.ofNat_toNat, hDP, memReadU64_eq_readU64 u] at h1
  have hV := mems v (List.mem_of_getElem? hVk)
  have hDPN := dataPtr_toNat_of_lt (a := v) (by
    have := hV.2
    omega)
  have hOffNW : (v.dataPtr + off).toNat = v.dataPtr.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  exact h1.trans (claim_above_u64 wire hi (by omega) (by omega))

theorem claim_data_byte {calleeId : Pubkey} {s u cs : SvmState} {call : CpiCallArgs} {prog : AccountView}
    {ix : LeanSVM.ByteSlice} {dex mkt auth mint vault dest tok : AccountView}
    (wire : CpiInvokeSpec s u call prog ix (claimEntries dex mkt auth mint vault dest tok)
      [dex, mkt, auth, mint, vault, dest, tok])
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (mems : ∀ a ∈ [dex, mkt, auth, mint, vault, dest, tok], inAccMem a 88)
    (nodup : ([dex, mkt, auth, mint, vault, dest, tok].map (accKey s)).Nodup)
    (hM : marshalCpiCalleeState calleeId u.mem (call.inv u) = some cs)
    (k : Nat) (hk : k < 7) {v : AccountView} {pInfo : Ptr}
    (hVk : [dex, mkt, auth, mint, vault, dest, tok][k]? = some v)
    (hIk : (call.inv u).infos[k]? = some (expectedCpiInfo s pInfo v))
    {off : UInt64} (hFit : off.toNat < (s.readU64 (v + ABI.accDataLenOffset)).toNat)
    (hNW : v.dataPtr.toNat + off.toNat < 2 ^ 64) :
    cs.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k) + off) =
      s.mem (v.dataPtr + off) := by
  obtain ⟨hRes, hkL, hND, hDL, hDP, hLo⟩ := claim_slot_info wire hi mems nodup k hk hVk hIk
  have h1 := marshalCpiCalleeState_data_byte hM hRes hkL hND (hoff := hDL.symm ▸ hFit)
  rw [UInt64.ofNat_toNat, hDP] at h1
  have hV := mems v (List.mem_of_getElem? hVk)
  have hDPN := dataPtr_toNat_of_lt (a := v) (by
    have := hV.2
    omega)
  have hOffNW : (v.dataPtr + off).toNat = v.dataPtr.toNat + off.toNat := u64_add_toNat_noWrap hNW
  exact h1.trans (wire.above (v.dataPtr + off) (by omega))

end Percolator.Verify.TypedRewardOpenWitnessMarshal

#print axioms Percolator.Verify.TypedRewardOpenWitnessMarshal.claim_marshal_some
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardOpenWitnessMarshal."
