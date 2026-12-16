import Percolator.Verify.AbstractCoreCpiParse

/-! `CoreBaselineOk` on the marshalled callee state, pool CPI premises and header preservation. -/

namespace Percolator.Verify.AbstractCoreCpiDischarge

open LeanSVM
open LeanSVM.Verify LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto Percolator.InsuranceModule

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
  let specs := cpiCalleeAccSpecs u.mem (call.inv u)
  let sp := fun k => accPtr ACC_MEM_LO specs k
  have hv := marshalCpiCalleeState_valid_input hM
  obtain ⟨hRes, hLenI, hSpecs, _, _⟩ := cpi7_resolve_positional wire hi wins nodup
  have hBase := marshalCpiCalleeStateWith_baseline hM
  have hFields := marshalCpiCalleeState_fields hM
  obtain ⟨hND, _, hOwns, _, hW0, hW1, _, _, _, _, _, _⟩ := cpi7_valid_slot_meta wire hi wins nodup hPriv hM
  obtain ⟨hSLen, _, _, hSlotStr, hDisjSlot, _⟩ := cpi7_slot_str_disj hi wins nodup hM wire
  have hNoW := hv.noWrap
  have hSlotData : ∀ k (hk : k < 7),
      STACK_MEM_HI.toNat ≤ (sp k).toNat ∧
      (sp k).toNat + 88 + (memReadU64 cs.mem (sp k + 80)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
      (sp k).toNat + 88 + (memReadU64 cs.mem (sp k + 80)).toNat ≤
        (sp k).toNat + (specs[k]'(hSLen.symm ▸ hk)).stride.toNat := by
    intro k hk
    have hkS : k < specs.length := hSLen.symm ▸ hk
    have := hv.accPtr_toNat (Nat.le_of_lt hkS)
    have := accOffsetNat_add_stride_le_total hkS
    have hRd80 : memReadU64 cs.mem (sp k + 80) = ((call.inv u).infos[k]'(hLenI.symm ▸ hk)).dataLen :=
      (memReadU64_eq_readU64 cs _).trans ((cpi7_slot_valid hv hkS (hND ⟨k, hk⟩).2).2.2.2.2.2.2.trans
        (by simp [hSpecs, cpiCalleeAccSpec]))
    have := cpi7_stride_ge88 hM hRes hSpecs hkS
    rw [hRd80]
    dsimp only [specs, sp] at *
    exact ⟨by uomega, by uomega, by uomega⟩
  have hSlMem (sl : UInt64 × Bool) (hsl : sl ∈ cs.cpiBaselineSlots) :=
    cpi7_baseline_slot_mem hM hSLen (fun k => (hND k).2) hsl
  intro _
  refine ⟨cs.mem, hBase.1, ?_, ?_⟩
  · rw [hFields.2.2.2.1]
    refine cpiDirectDiffValid_refl cs.mem (pubkeyToBytes calleeId) cs.cpiBaselineSlots fun sl hsl => by
      obtain ⟨k, hK7, rfl⟩ := hSlMem sl hsl
      have := (hSlotData k hK7).2.1
      dsimp only [specs, sp] at *
      omega
  · intro sl hsl
    obtain ⟨k, hK7, rfl⟩ := hSlMem sl hsl
    obtain ⟨hLo, hNW, hLeStr⟩ := hSlotData k hK7
    dsimp only [specs, sp] at *
    refine ⟨hLo, by omega, ?_⟩
    have h0D := hSlotStr 0 (by decide) dex _ rfl hDexLen
    have h1S := hSlotStr 1 (by decide) subj _ rfl hSubjLen
    have hWrOwn : ∀ (j : Nat) (hj : j < 7), (j = 0 ∨ j = 1) →
        cs.mem (sp j + ABI.accIsWritableOffset) ≠ 0 → accOwner cs (sp j) = calleeId →
        ((specs[j]'(hSLen.symm ▸ hj)).isWritable != 0) = true ∧
        (memReadBytes cs.mem (sp j + 40) 32 == cs.callerProgramId) = true ∧
        Avoids (sp j + 80) 8 (coreWriteFoot (sp 0) (sp 1)) := fun j hj h01 hWj hOwj => by
      have hIsWr : ((specs[j]'(hSLen.symm ▸ hj)).isWritable != 0) = true :=
        bne_iff_ne.mpr ((cpi7_slot_valid hv (hSLen.symm ▸ hj) (hND ⟨j, hj⟩).2).2.2.1 ▸ hWj)
      have hOwnB : (memReadBytes cs.mem (sp j + 40) 32 == cs.callerProgramId) = true := by
        rw [hFields.2.2.2.1, memReadBytes_32_eq_pubkeyToBytes]
        exact (show accOwner cs (sp j) = calleeId from hOwj) ▸ beq_self_eq_true _
      have := (hSlotData 0 (by decide)).2.1
      have := (hSlotData 1 (by decide)).2.1
      have := (hSlotData j hj).2.1
      dsimp only [specs, sp] at *
      have := dataPtr_add_toNat (a := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 0)
        (off := 88) (by uomega)
      have := dataPtr_add_toNat (a := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1)
        (off := 88) (by uomega)
      have := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) j)
        (b := 80) (by uomega)
      have hDj01 := hv.slots_disjoint (hSLen.symm ▸ (by decide : 0 < 7))
        (hSLen.symm ▸ (by decide : 1 < 7)) (by decide)
      refine ⟨hIsWr, hOwnB, fun x hx hw => ?_⟩
      unfold inSpan at hx
      unfold coreWriteFoot inSpan at hw
      rcases h01 with rfl | rfl
      all_goals rcases hw with _ | _
      all_goals try uomega
      all_goals rcases hDj01 with _ | _
      all_goals uomega
    rcases (show k = 0 ∨ k = 1 ∨ (k ≠ 0 ∧ k ≠ 1) by omega) with rfl | rfl | ⟨hk0, hk1⟩
    · exact Or.inl (hWrOwn 0 (by decide) (Or.inl rfl) hW0 (hOwns.1.trans hDexOwn))
    · exact Or.inl (hWrOwn 1 (by decide) (Or.inr rfl) hW1 (hOwns.2.1.trans hSubjOwn))
    · exact Or.inr ⟨hDisjSlot hK7 (by decide) hk0 (by omega) h0D, hDisjSlot hK7 (by decide) hk1 (by omega) h1S⟩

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

/-- Generic header keep: a frame whose writes are 8-byte data fields lying inside slot strides preserves the
    lamports, data length and owner of every serialized account slot (shared by the pool and vault callees). -/
theorem cpi7_hdr_keep_of_strides {cs cs' : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    {W : Ptr → Prop} (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) (hFr : MemStackOr cs cs' W)
    (hW : ∀ x, W x → ∃ (j : Nat) (hj : j < specs.length) (off : UInt64),
      88 + off.toNat + 8 ≤ (specs[j]'hj).stride.toNat ∧
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs j) + off) 8 x)
    {k : Nat} (hk : k < specs.length) (hStr : 88 ≤ (specs[k]'hk).stride.toNat) :
    let slot := accPtr ACC_MEM_LO specs k
    cs'.readU64 (slot + ABI.accLamportsOffset) = cs.readU64 (slot + ABI.accLamportsOffset) ∧
    cs'.readU64 (slot + ABI.accDataLenOffset) = cs.readU64 (slot + ABI.accDataLenOffset) ∧
    (∀ m : Nat, m < 32 → cs'.mem (slot + ABI.accOwnerOffset + UInt64.ofNat m) =
      cs.mem (slot + ABI.accOwnerOffset + UInt64.ofNat m)) := by
  have := cpi7_slot_bnd hv hk hStr
  have hByte (base : UInt64) (m : Nat) (hFit : base.toNat + m < 88) :
      cs'.mem (accPtr ACC_MEM_LO specs k + base + UInt64.ofNat m) =
        cs.mem (accPtr ACC_MEM_LO specs k + base + UInt64.ofNat m) := by
    have hx := u64_add_ofNat_toNat_noWrap (a := accPtr ACC_MEM_LO specs k) (k := base.toNat + m) (by uomega)
    rw [ptr_add_ofNat_eq (by uomega)]
    refine hFr _ fun hSR => ?_
    rcases hSR with hStk | hw
    · uomega
    · obtain ⟨j, hj, off, hFit, hIn⟩ := hW _ hw
      have := cpi7_slot_bnd hv hj (by omega)
      have := dataPtr_add_toNat (a := accPtr ACC_MEM_LO specs j) (off := off) (by uomega)
      unfold inSpan at hIn
      by_cases hEq : k = j
      · subst hEq
        uomega
      · rcases hv.slots_disjoint hk hj hEq with hd | hd
        all_goals uomega
  exact ⟨readU64_eq_of_mem_eq fun m hm => hByte ABI.accLamportsOffset m (by uomega),
    readU64_eq_of_mem_eq fun m hm => hByte ABI.accDataLenOffset m (by uomega),
    fun m hm => hByte ABI.accOwnerOffset m (by uomega)⟩

theorem cpi7_pool_hdr_keep {calleeId : Pubkey} {u : SvmState} {inv : CpiInvocation}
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
  have hv := marshalCpiCalleeState_valid_input hM
  have mkIn (a : Nat) (ha : a < 7) :
      88 + ((cpiCalleeAccSpecs u.mem inv)[a]'(hSLen.symm ▸ ha)).dataLen.toNat ≤
        ((cpiCalleeAccSpecs u.mem inv)[a]'(hSLen.symm ▸ ha)).stride.toNat := by
    have hSl := hv.slotsValid a (hSLen.symm ▸ ha)
    unfold ValidAccSlot at hSl
    simp only [hND ⟨a, ha⟩, Bool.false_eq_true, ↓reduceIte] at hSl
    exact LinkedCpiAuto.spec_stride_ge_data (hND ⟨a, ha⟩) hSl.2.2.2.2.2.2.2.2
  have := mkIn 0 (by decide)
  have := mkIn 1 (by decide)
  have := mkIn 3 (by decide)
  have := mkIn 5 (by decide)
  exact fun k hk => cpi7_hdr_keep_of_strides hv hFr (fun x hw => by
    rcases hw with hw | hw | hw | hw | hw
    · exact ⟨1, hSLen.symm ▸ (by decide), _, by omega, hw⟩
    · exact ⟨0, hSLen.symm ▸ (by decide), _, by omega, hw⟩
    · exact ⟨0, hSLen.symm ▸ (by decide), _, by uomega, hw⟩
    · exact ⟨5, hSLen.symm ▸ (by decide), _, by uomega, hw⟩
    · exact ⟨3, hSLen.symm ▸ (by decide), _, by uomega, hw⟩) (hSLen.symm ▸ hk) (hStr88 k hk)

end Percolator.Verify.AbstractCoreCpiDischarge

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreCpiDischarge."
