import Percolator.Verify.AbstractShareLedgerVaultDepositA
namespace Percolator.Verify.AbstractShareLedgerVaultDeposit
open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.Verify.AbstractShareLedgerTrace
open Percolator.Verify.AbstractShareLedgerOps Percolator.Verify.AbstractShareLedgerVault
open Percolator.Verify.AbstractShareLedgerVaultOps LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.LinkedCpiAuto (SwapCpiFree)
/-- Exact unsigned seven-account Core collateral-deposit wire. -/
theorem deposit_cpi_decode {s t : SvmState}
    {program dex pfl owner token mint dexVault tokenProgram : AccountView} {accs amount : UInt64}
    (room : MathSpecs.StackRoom s 1208) (nz : (1208 : UInt64) < s.stackSp)
    (mems : ∀ a ∈ [dex, pfl, owner, token, mint, dexVault, tokenProgram], inAccMem a 88)
    (table : s.readU64 (accs + 0) = dex ∧ s.readU64 (accs + 8) = pfl ∧
      s.readU64 (accs + 16) = owner ∧ s.readU64 (accs + 24) = token ∧
      s.readU64 (accs + 32) = mint ∧ s.readU64 (accs + 40) = dexVault ∧ s.readU64 (accs + 48) = tokenProgram)
    (run : cpiVaultTransfer7 program accs IxOp.depositCollateral amount 0 0 0 0 0 s = .ok () t) :
    let buf := s.stackSp - 1208
    let entries := Percolator.Verify.AbstractVaultWithdrawCpi.vtEntries dex pfl owner token mint dexVault tokenProgram
    let views := [dex, pfl, owner, token, mint, dexVault, tokenProgram]
    let L : CpiBufLayout := ⟨buf, buf + 40, buf + 280, entries, views, 0, 0⟩
    ∃ u, CpiInvokeSpec s u L.call program ⟨buf + 1120, 9⟩ entries views ∧
      SignedCpiCallSpec L.call u t ∧ CpiScratchFrame buf s.stackSp s u ∧
      CpiStaging.CfgKept s u ∧ u.mem (L.call.inv u).dataPtr = IxOp.depositCollateral ∧
      AccountFrameAuto.StepFrame (writableByte L.call u) s.stackSp.toNat s t := by
  intro buf entries views L
  have bg : CpiScratchBudget s 1208 buf := CpiScratchBudget.of_room room nz
  have fits := Percolator.Verify.AbstractVaultWithdrawCpi.vt_fits bg dex pfl owner token mint dexVault tokenProgram
  have fit : L.Fits buf s.stackSp := ⟨fits.ixBounds, fits.metasBounds, fits.infosBounds, fits.stackLimit,
    fits.disjIxMetas, fits.disjIxInfos, fits.disjMetasInfos, fits.metasCount, fits.viewsCount⟩
  obtain ⟨_, _, _, u, hOp, hM, hI, hX, wire, scratch, cfg, _, _, _, bytes, _⟩ :=
    CpiStaging.stageWord (L := L) (km := 40) (ki := 280) (kd := 1120) program IxOp.depositCollateral
      amount bg fit mems rfl rfl rfl (by decide)
      (by
        change 40 + 16 * 7 ≤ 1120
        decide)
      (by
        change 280 + 56 * 7 ≤ 1120
        decide)
      (by decide)
  unfold cpiVaultTransfer7 at run
  have hreq : ∀ (f : Unit → SolanaM Unit) (e : UInt64) (w : SvmState),
      (SolanaM.require ((0 : UInt64) ≤ MAX_LEGS) e >>= f) w = f () w := fun _ _ _ => rfl
  rw [hreq] at run
  iterate 7 rw [Percolator.Verify.AbstractVaultWithdrawCpi.bind_loadU64_eq] at run
  rw [table.1, table.2.1, table.2.2.1, table.2.2.2.1, table.2.2.2.2.1, table.2.2.2.2.2.1, table.2.2.2.2.2.2] at run
  simp only [show ¬ ((0 : UInt64) > 0) from by decide,
    show (7 : UInt64) + 0 = 7 from rfl, show ((0 : UInt8) != 0) = false from rfl, Bool.false_eq_true,
    ↓reduceIte] at run
  obtain ⟨_, _, allocRun, tail⟩ := (bind_ok_iff ..).mp run
  rw [show stackAlloc 1208 s = .ok buf { s with stackSp := buf } from rfl] at allocRun
  cases allocRun
  have grouped : (do
      (storeU8 (buf + 1120) 0 IxOp.depositCollateral >>= fun _ => storeU64 (buf + 1120) 1 amount)
      writeMetasList L.metasPtr L.entries
      writeInfosList L.infosPtr L.views
      CPI.writeInstruction buf program.keyPtr L.metasPtr (UInt64.ofNat L.entries.length) (buf + 1120) 9
      let rc ← sysInvokeSignedC buf (buf + 280) 7 0 0
      SolanaM.require (rc == 0) rc) { s with stackSp := buf } = .ok () t := by
    simpa only [L, entries, views, Percolator.Verify.AbstractVaultWithdrawCpi.vtEntries, writeMetasList,
      writeInfosList, bind_assoc, pure_bind, u64_add_assoc, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceMul, UInt64.reduceOfNat, UInt64.reduceAdd] using tail
  obtain ⟨_, _, before, grouped⟩ := (bind_ok_iff ..).mp grouped
  rw [hOp] at before
  cases before
  obtain ⟨_, _, before, grouped⟩ := (bind_ok_iff ..).mp grouped
  rw [hM] at before
  cases before
  obtain ⟨_, _, before, grouped⟩ := (bind_ok_iff ..).mp grouped
  rw [hI] at before
  cases before
  obtain ⟨_, _, before, checked⟩ := (bind_ok_iff ..).mp grouped
  rw [hX] at before
  cases before
  have signed : SignedCpiCallSpec L.call u t := signedCall_of_checked (err := id) checked
  have payload := wire.bytes_of_ready_len (n := 9) bytes (by simp [u64ToLeBytes])
  change u.mem (L.call.inv u).dataPtr :: _ = IxOp.depositCollateral :: _ at payload
  have low : buf.toNat ≤ s.stackSp.toNat := bg.bNat.symm ▸ Nat.sub_le s.stackSp.toNat 1208
  exact ⟨u, wire, signed, scratch, cfg, (List.cons.inj payload).1,
    ⟨fun x out => (signed.frame.mem x fun h => out (h.imp
      (fun h => Nat.lt_of_lt_of_le (scratch.sp ▸ h) low) id)).trans
        (wire.above x (Nat.le_of_not_gt fun h => out (.inl h))),
      ⟨by omega, Nat.le_trans signed.frame.stack.2 (scratch.sp ▸ low)⟩,
      signed.frame.slotEq.trans scratch.slot⟩⟩
private theorem not_receipt_of_vault_size {progId bound : Pubkey} {c : Chain} {target : Pubkey}
    (hSize : PvOff.size.toNat ≤ (c.acctOrEmpty target).data.size) :
    ¬ VaultRecBound progId bound c target := by
  rintro ⟨a, lookup, _, size, _, _⟩
  rw [AgaveAuto.acctOrEmpty_eq_of_lookup lookup, size] at hSize
  exact (by decide : ¬ PvOff.size.toNat ≤ vaultReceiptLayout.size) hSize
private theorem vault_rec_bound_unique {progId b1 b2 : Pubkey} {c : Chain} {rec : Pubkey}
    (h1 : VaultRecBound progId b1 c rec) (h2 : VaultRecBound progId b2 c rec) : b1 = b2 := by
  obtain ⟨a, l1, _, _, _, r1⟩ := h1
  obtain ⟨b, l2, _, _, _, r2⟩ := h2
  have eq := Option.some.inj (l1.symm.trans l2)
  subst b
  exact r1.symm.trans r2
private theorem fresh_ite_eq {α : Type} {p q : Prop} [Decidable p] [Decidable q]
    (h : p ↔ ¬ q) (a b : α) : (if p then a else b) = (if q then b else a) := by
  by_cases hq : q
  · rw [ite_eq_right (fun hp => h.mp hp hq), ite_eq_left hq]
  · rw [ite_eq_left (h.mpr hq), ite_eq_right hq]
theorem vault_deposit_ledger_cases {progId pool target rec : Pubkey} {c c' : Chain}
    {keys : List Pubkey} {dead minted nav amount : Nat} (inv : VaultShareLedgerInv progId pool keys dead c)
    (oldPoolSize : PvOff.size.toNat ≤ (c.acctOrEmpty target).data.size)
    (poolSize : PvOff.size.toNat ≤ (c'.acctOrEmpty target).data.size)
    (live : target = pool → isLiveVault progId c' target)
    (receiptSize : (c.acctOrEmpty rec).data.size = PvRecOff.size.toNat)
    (oldReceipt : byteArrayReadU32 (c.acctOrEmpty rec).data 0 = 0 ∨ VaultRecBound progId target c rec)
    (created : VaultRecBound progId target c' rec) (identity : ∀ k, k ≠ target → k ≠ rec →
      (VaultRecBound progId pool c' k ↔ VaultRecBound progId pool c k))
    (owned : ∀ k a, k ≠ target → k ≠ rec → c.accts k = some a → a.owner = progId →
      ∃ a', c'.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data) (changed : vaultSharesOf c' rec =
      (if byteArrayReadU32 (c.acctOrEmpty rec).data 0 = 0 then 0 else vaultSharesOf c rec) + minted)
    (pending : vaultPendingOf c' rec =
      if byteArrayReadU32 (c.acctOrEmpty rec).data 0 = 0 then 0 else vaultPendingOf c rec)
    (pendingTotal : vaultTotalPendingShares c' target = vaultTotalPendingShares c target)
    (pricing : (vaultTotalShares c target = 0 ∧ DEAD_PV_SHARES.toNat < amount ∧
        minted = amount - DEAD_PV_SHARES.toNat ∧ vaultTotalShares c' target = nav + amount) ∨
      (0 < vaultTotalShares c target ∧ vaultTotalShares c' target = vaultTotalShares c target + minted)) :
    ∃ keys' dead', VaultShareLedgerInv progId pool keys' dead' c' ∧ (dead = 0 ∨ dead' = dead) ∧
      vaultPendingSum c' keys' = vaultPendingSum c keys ∧
      dead' = if target = pool then
        deadAfterDeposit DEAD_PV_SHARES.toNat (vaultTotalShares c pool) nav dead else dead := by
  have oldNotRec : ∀ {b}, ¬ VaultRecBound progId b c target := not_receipt_of_vault_size oldPoolSize
  have newNotRec : ∀ {b}, ¬ VaultRecBound progId b c' target := not_receipt_of_vault_size poolSize
  have oldBind {b} (r : VaultRecBound progId b c rec) : b = target := by
    rcases oldReceipt with zero | valid
    · obtain ⟨a, old, _, _, magic, _⟩ := r
      rw [AgaveAuto.acctOrEmpty_eq_of_lookup old, magic] at zero
      exact False.elim ((by decide : MAGIC_PVREC ≠ 0) zero)
    · exact vault_rec_bound_unique r valid
  have dataSame {k : Pubkey} (notTarget : k ≠ target) (notRec : k ≠ rec)
      {a} (old : c.accts k = some a) (owner : a.owner = progId) :
      (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
    obtain ⟨a', post, _, data⟩ := owned k a notTarget notRec old owner
    rwa [AgaveAuto.acctOrEmpty_eq_of_lookup old, AgaveAuto.acctOrEmpty_eq_of_lookup post]
  have receiptData {k : Pubkey} (member : k ∈ keys) (notRec : k ≠ rec) :
      (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
    have r := inv.receipts.sound k member
    have ⟨a, old, owner, _⟩ := r
    exact dataSame (fun eq => oldNotRec (eq ▸ r)) notRec old owner
  have shares (k : Pubkey) (member : k ∈ keys) (notRec : k ≠ rec) :=
    congrArg (fun d => (byteArrayReadU64 d PvRecOff.shares.toNat).toNat) (receiptData member notRec)
  have queues (k : Pubkey) (member : k ∈ keys) (notRec : k ≠ rec) :=
    congrArg (fun d => (byteArrayReadU64 d PvRecOff.pendingWithdrawShares.toNat).toNat)
      (receiptData member notRec)
  have receipts (k : Pubkey) (notRec : k ≠ rec) :
      VaultRecBound progId pool c' k ↔ VaultRecBound progId pool c k := by
    by_cases eq : k = target
    · exact eq ▸ iff_of_false newNotRec oldNotRec
    · exact identity k eq notRec
  by_cases tracked : target = pool
  · subst target
    have fresh : byteArrayReadU32 (c.acctOrEmpty rec).data 0 = 0 ↔ rec ∉ keys := by
      constructor
      · intro zero member
        obtain ⟨a, old, _, _, magic, _⟩ := inv.receipts.sound rec member
        rw [AgaveAuto.acctOrEmpty_eq_of_lookup old, magic] at zero
        exact (by decide : MAGIC_PVREC ≠ 0) zero
      · exact fun absent => oldReceipt.resolve_right (fun r => absent (inv.receipts.complete rec r))
    have prior := fresh_ite_eq fresh 0 (vaultSharesOf c rec)
    have queue := fresh_ite_eq fresh 0 (vaultPendingOf c rec)
    obtain ⟨dead', ledger, fixed, exactDead⟩ := vault_deposit_ledger inv (live rfl) created receipts
      (changed.trans (congrArg (· + minted) prior)) shares (pending.trans queue) queues pendingTotal pricing
    exact ⟨depositKeys rec keys, dead', ledger, fixed,
      deposit_pending_sum inv.receipts.nodup (pending.trans queue) queues,
      by simpa only [ite_true] using exactDead⟩
  · have notRec : pool ≠ rec := by
      intro eq
      obtain ⟨a, old, _, size, _⟩ := inv.vaultLive
      rw [← eq, AgaveAuto.acctOrEmpty_eq_of_lookup old] at receiptSize
      have hne : a.data.size ≠ 152 := size ▸ by decide
      exact hne receiptSize
    obtain ⟨a, old, owner, size, magic⟩ := inv.vaultLive
    obtain ⟨a', post, ownerEq, dataEq⟩ := owned pool a (Ne.symm tracked) notRec old owner
    have poolData := dataSame (Ne.symm tracked) notRec old owner
    have allReceipts (k : Pubkey) : VaultRecBound progId pool c' k ↔ VaultRecBound progId pool c k := by
      by_cases eq : k = rec
      · exact eq ▸ iff_of_false (fun r => tracked (vault_rec_bound_unique r created).symm)
          (fun r => tracked (oldBind r).symm)
      · exact receipts k eq
    have listedNotRec (k : Pubkey) (member : k ∈ keys) : k ≠ rec := fun eq =>
      tracked (oldBind (inv.receipts.sound rec (eq ▸ member))).symm
    refine ⟨keys, dead, vault_ledger_of_fields allReceipts
      ⟨a', post, ownerEq.trans owner, dataEq ▸ size, dataEq ▸ magic⟩
      (congrArg (fun d => (byteArrayReadU64 d PvOff.totalShares.toNat).toNat) poolData)
      (congrArg (fun d => (byteArrayReadU64 d PvOff.totalPendingShares.toNat).toNat) poolData)
      (fun k member => shares k member (listedNotRec k member))
      (fun k member => queues k member (listedNotRec k member)) inv, Or.inr rfl,
      sumMap_congr (fun k member => queues k member (listedNotRec k member)), by simp only [tracked, ite_false]⟩
structure DepositAccounts where
  n : UInt64
  vault : AccountView
  receipt : AccountView
  depositor : AccountView
  depositorTok : AccountView
  dex : AccountView
  vaultPfl : AccountView
  mint : AccountView
  dexVault : AccountView
  tokProg : AccountView
  percProg : AccountView
  ix : LeanSVM.ByteSlice
  progId : Ptr
/-- The handler suffix after the pure admission checks, before receipt initialization. -/
def depositBody (a : DepositAccounts) (amount : UInt64) (rMagic : UInt32) : SolanaM Unit := do
  let vData := a.vault.dataPtr
  let rData := a.receipt.dataPtr
  if rMagic == 0 then
    SolanaM.require (← AccountView.isSigner a.receipt) Err.missingRequiredSignature
    CPI.zeroWords rData 0 (PvRecOff.size >>> 3)
    storeU32 rData PvRecOff.magic MAGIC_PVREC
    pubkeyCopy (rData + PvRecOff.vault) (AccountView.keyPtr a.vault)
    pubkeyCopy (rData + PvRecOff.owner) (AccountView.keyPtr a.depositor)
  else
    SolanaM.require (rMagic == MAGIC_PVREC) PErr.invalidMagic
    SolanaM.require (← pubkeyEq (rData + PvRecOff.vault) (AccountView.keyPtr a.vault)) VErr.vaultMismatch
    SolanaM.require (← pubkeyEq (rData + PvRecOff.owner) (AccountView.keyPtr a.depositor)) PErr.ownerMismatch

  let minSharesOut ← OracleAmmMatcher.ammOptIxU64 a.ix 17 9
  let curSlot ← PercolatorVault.getClockSlot
  let nMkts ← pvDepositMktCount vData a.vaultPfl a.n
  let mktStart ← if nMkts > 0 then AccountView.nextCursor a.percProg else pure 0
  let mCtx ← stackAlloc 24
  storeU64 mCtx 0  mktStart
  storeU64 mCtx 8  (AccountView.keyPtr a.percProg)
  storeU64 mCtx 16 nMkts
  let (totCap, navDep) ← loadFreshPvNav vData a.vaultPfl a.percProg mCtx curSlot 1
  pvCheckDepositSpotAligned vData a.vaultPfl a.percProg mCtx
  SolanaM.require (navDep == totCap) PErr.nonzeroState
  let depCap ← loadU64 vData PvOff.depositCap
  let postNav ← checkedAdd64 navDep amount
  if depCap > 0 then SolanaM.require (postNav <= depCap) VErr.capExceeded

  let totSh ← loadU64 vData PvOff.totalShares
  let (mintSh, newTotSh) ← if totSh == 0 then do
      let minDep ← loadU64 vData PvOff.minDeposit
      SolanaM.require (amount >= minDep && amount > DEAD_PV_SHARES) PErr.invalidParams
      let tot ← checkedAdd64 navDep amount
      pure (amount - DEAD_PV_SHARES, tot)
    else do
      SolanaM.require (navDep > 0) PErr.nonzeroState
      let m ← Math.mulDiv64 amount totSh navDep
      SolanaM.require (m > 0) PErr.invalidParams
      let tot ← checkedAdd64 totSh m
      pure (m, tot)

  SolanaM.require (mintSh >= minSharesOut) VErr.minSharesNotMet

  pvApplyDepositReceipt rData vData (rMagic != 0) curSlot amount mintSh newTotSh

  let accs7 ← stackAlloc 56
  storeU64 accs7 0  a.dex
  storeU64 accs7 8  a.vaultPfl
  storeU64 accs7 16 a.depositor
  storeU64 accs7 24 a.depositorTok
  storeU64 accs7 32 a.mint
  storeU64 accs7 40 a.dexVault
  storeU64 accs7 48 a.tokProg
  cpiVaultTransfer7 a.percProg accs7 IxOp.depositCollateral amount 0 0 0
/-- Pure admission facts are all obtained before the first receipt write. -/
structure DepositAdmission (a : DepositAccounts) (input : Ptr) (s : SvmState) : Prop where
  parsed : Input.parseIxOnly input s = .ok (a.n, a.vault, a.ix, a.progId) s
  count : 10 ≤ a.n.toNat
  next0 : AccountView.nextCursor a.vault s = .ok a.receipt s
  next1 : AccountView.nextCursor a.receipt s = .ok a.depositor s
  next2 : AccountView.nextCursor a.depositor s = .ok a.depositorTok s
  next3 : AccountView.nextCursor a.depositorTok s = .ok a.dex s
  next4 : AccountView.nextCursor a.dex s = .ok a.vaultPfl s
  next5 : AccountView.nextCursor a.vaultPfl s = .ok a.mint s
  next6 : AccountView.nextCursor a.mint s = .ok a.dexVault s
  next7 : AccountView.nextCursor a.dexVault s = .ok a.tokProg s
  next8 : AccountView.nextCursor a.tokProg s = .ok a.percProg s
  canonical : ∀ v ∈ [a.vault, a.receipt, a.depositor, a.depositorTok, a.dex,
    a.vaultPfl, a.mint, a.dexVault, a.tokProg, a.percProg], s.readU8 v = ABI.nonDupMarker
  wp : s.readU8 (a.vault + ABI.accIsWritableOffset) ≠ 0
  wr : s.readU8 (a.receipt + ABI.accIsWritableOffset) ≠ 0
  poolOwned : accOwner s a.vault = readPubkey s a.progId
  poolLength : s.readU64 (a.vault + ABI.accDataLenOffset) = PvOff.size
  poolMagic : s.readU32 (a.vault.dataPtr + PvOff.magic) = MAGIC_PVAULT
  recOwned : accOwner s a.receipt = readPubkey s a.progId
  recLength : s.readU64 (a.receipt + ABI.accDataLenOffset) = PvRecOff.size
end Percolator.Verify.AbstractShareLedgerVaultDeposit
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerVaultDeposit."
