/-
  Percolator.Verify.AbstractWithdrawOpenLive -- Issues #110, #171:
  constructive Op 7 collateral withdrawal from a live multi-leg portfolio. Every open leg
  sits on a live trailing market, and the requested amount keeps the post-withdrawal IM gate.
-/
import Percolator.Verify.AbstractWithdrawOpenFresh

namespace Percolator.Verify.AbstractWithdrawOpenMultiLeg

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify TxBuilderAuto TxForward WireAuto TxCommitFrame ConstructiveChainAuto LeanSVM.Verify.ChainLiveness
open Percolator.Verify.AbstractWindDownAndLiveness Percolator.Verify.AbstractWindDownTrace
open Percolator.Verify.TypedOutageExit Percolator.Core.Kernels.Specs Percolator.Verify.AbstractCoreCpiDischarge
open Percolator.Verify.AbstractVaultOpenCore LeanSVM.Verify.WireAuto.CpiBufAuto

/-- Withdrawing excess collateral from a live multi-leg portfolio. For a portfolio
    with arbitrary occupied slots and `k` live trailing markets (`1 ≤ k ≤ 8`),
    matched by key in any order, any amount
    keeping the post-withdrawal IM gate is paid out exactly by Op 7, both through
    `handleWithdrawCollateral` and through `Core.dispatch`, with every leg preserved. -/
theorem op7_withdraw_open_multiLeg_live_constructive (c : Chain) (pid dexKey pflKey ownerKey destKey mintKey
    vaultKey tokKey : Pubkey) (trailKeys : List Pubkey) (d f dst mnt vlt : ChainAcct)
    (mktAcct : Nat → ChainAcct) (ix : ByteArray) (amount : UInt64)
    (bounds : AgaveTxBounds c (withdrawMultiMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey
      trailKeys) [ownerKey] ix)
    (distinct : (dexKey :: pflKey :: ownerKey :: destKey :: mintKey :: vaultKey :: tokKey :: trailKeys).Nodup)
    (hd : c.accts dexKey = some d) (hf : c.accts pflKey = some f) (hdst : c.accts destKey = some dst)
    (hmnt : c.accts mintKey = some mnt) (hvlt : c.accts vaultKey = some vlt)
    (hmkt : ∀ r (hr : r < trailKeys.length), c.accts trailKeys[r] = some (mktAcct r))
    (ixOp : byteArrayRead ix 0 = IxOp.withdrawCollateral) (ixLen : 9 ≤ ix.size)
    (ixAmt : byteArrayReadU64 ix 1 = amount) (amtPos : 0 < amount.toNat)
    (owner : d.owner = pid ∧ f.owner = pid)
    (mktOwn : ∀ r, r < trailKeys.length → (mktAcct r).owner = pid)
    (mktSz : ∀ r, r < trailKeys.length → (mktAcct r).data.size = Market.size.toNat)
    (mktMagic : ∀ r, r < trailKeys.length → (Market.readBytes (mktAcct r).data).magic = MAGIC_MARKET)
    (hk1 : 1 ≤ trailKeys.length) (hk8 : trailKeys.length ≤ 8)
    (size : d.data.size = Dex.size.toNat ∧ f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (PortfolioHeader.readBytes f.data).magic =
      MAGIC_PORTFOLIO)
    (linked : (PortfolioHeader.readBytes f.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).owner =
      ownerKey)
    (tokId : tokKey = splTokenProgId) (dexMint : (Dex.readBytes d.data).quoteMint = mintKey)
    (dexVault : (Dex.readBytes d.data).vaultPda = vaultKey)
    (openLegs : ∀ i : Fin 8,
      let l := portfolioLayout.readSlotBytes f.data i.val
      l.active = 0 ∨ l.side = SIDE_FLAT ∨ ∃ r : Fin trailKeys.length,
      let M := Market.readBytes (mktAcct r.val).data
      l.active ≠ 0 ∧ l.side ≠ SIDE_FLAT ∧ l.market = trailKeys[r.val] ∧ l.lastRefreshSlot = c.slot ∧
      l.bankruptMark = 0 ∧ l.cachedMm.toNat ≤ l.lockedMm.toNat ∧ l.cachedMm.toNat = newMarginNat l M M.mmBps ∧
      l.cachedIm.toNat = newMarginNat l M M.imBps ∧ l.entryK = (if l.side = SIDE_LONG then M.kLong else M.kShort) ∧
      (M.lastOracleSlot ≠ c.slot ∨ l.postOracle = 1) ∧ 0 < l.rawBasis.toNat ∧
      LiveMarginFits l M ∧
      (if c.slot ≥ M.lastOracleSlot then c.slot - M.lastOracleSlot else 0) ≤ M.maxStaleness ∧
      M.status = STATUS_ACTIVE)
    (capGe : amount.toNat ≤ (PortfolioHeader.readBytes f.data).capital.toNat)
    (noOv : ((PortfolioHeader.readBytes f.data).capital.toNat - amount.toNat) +
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat < 2 ^ 64)
    (imOk : (PortfolioHeader.readBytes f.data).totalIm.toNat ≤
      ((PortfolioHeader.readBytes f.data).capital.toNat - amount.toNat) +
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat)
    (totCapGe : amount.toNat ≤ (Dex.readBytes d.data).totalCapital.toNat)
    (vaultBalGe : amount.toNat ≤ (Dex.readBytes d.data).vaultBalance.toNat)
    (splOwn : vlt.owner = splTokenProgId ∧ mnt.owner = splTokenProgId ∧ dst.owner = splTokenProgId)
    (splSz : vlt.data.size = 165 ∧ mnt.data.size = 82 ∧ dst.data.size = 165)
    (mintInit : byteArrayRead mnt.data 45 = 1)
    (mintDec : byteArrayRead mnt.data 44 = (Dex.readBytes d.data).decimals)
    (vaultSt : byteArrayRead vlt.data 108 = 1) (destSt : byteArrayRead dst.data 108 = 1)
    (vaultMint : byteArrayReadPubkey vlt.data 0 = mintKey)
    (destMint : byteArrayReadPubkey dst.data 0 = mintKey)
    (vaultNN : byteArrayReadU32 vlt.data 109 = 0) (destNN : byteArrayReadU32 dst.data 109 = 0)
    (vaultAuth : byteArrayReadPubkey vlt.data 32 = vaultKey)
    (splBal : amount.toNat ≤ vlt.splAmount.toNat)
    (splNoOv : dst.splAmount.toNat + amount.toNat < 2 ^ 64)
    (pda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT dexKey (Dex.readBytes d.data).vaultBump)
      (pubkeyToBytes pid) = pubkeyToBytes vaultKey)
    (offCurve : ConcreteIsOffCurvePda vaultKey)
    (vaultDelegate : byteArrayReadU32 vlt.data 72 = 1 → byteArrayReadPubkey vlt.data 76 ≠ vaultKey) :
    ∃ t, Core.dispatch ACC_MEM_LO (serializeTx c (withdrawMultiMetas dexKey pflKey ownerKey destKey mintKey
      vaultKey tokKey trailKeys) [ownerKey] ix pid) = .ok () t ∧
    Core.VaultOps.handleWithdrawCollateral ACC_MEM_LO (serializeTx c (withdrawMultiMetas dexKey pflKey
      ownerKey destKey mintKey vaultKey tokKey trailKeys) [ownerKey] ix pid) = .ok () t ∧
    (∀ (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
      (matcherIxGuard : ByteArray → Prop), allowedSigners ownerKey ∧ ¬ isOffCurve ownerKey →
      ProgramAgaveStep pid Core.dispatch isOffCurve isProgPda allowedSigners allowedInboundPdas
      matcherIxGuard c (commitTx c (withdrawMultiMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey
        trailKeys) [ownerKey] t) [ownerKey]) ∧
    (∀ key, key ≠ dexKey → key ≠ pflKey → key ≠ destKey → key ≠ vaultKey →
      (commitTx c (withdrawMultiMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey trailKeys)
        [ownerKey] t).accts key = c.accts key) ∧
    (let post := commitTx c (withdrawMultiMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey
      trailKeys) [ownerKey] t
    ∃ d' f' vlt' dst', post.accts dexKey = some d' ∧ post.accts pflKey = some f' ∧
      post.accts vaultKey = some vlt' ∧ post.accts destKey = some dst' ∧ d'.owner = pid ∧
      f'.owner = pid ∧ vlt'.owner = vlt.owner ∧ dst'.owner = dst.owner ∧ d'.data.size = d.data.size ∧
      f'.data.size = f.data.size ∧ vlt'.data.size = vlt.data.size ∧ dst'.data.size = dst.data.size ∧
      (Dex.readBytes d'.data).totalCapital = (Dex.readBytes d.data).totalCapital - amount ∧
      (Dex.readBytes d'.data).vaultBalance = (Dex.readBytes d.data).vaultBalance - amount ∧
      (PortfolioHeader.readBytes f'.data).capital = (PortfolioHeader.readBytes f.data).capital - amount ∧
      vlt'.splAmount = vlt.splAmount - amount ∧ dst'.splAmount = dst.splAmount + amount ∧
      (∀ j : UInt64, j.toNat < 8 → portfolioLayout.readSlotBytes f'.data j.toNat =
        portfolioLayout.readSlotBytes f.data j.toNat)) := by
  let metas := withdrawMultiMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey trailKeys
  have hLenM : metas.length = 7 + trailKeys.length := withdrawMultiMetas_length ..
  have hl {k : Nat} (hk : k < 7 + trailKeys.length) : k < metas.length := hLenM.symm ▸ hk
  let b : TxSlotBundle c metas [ownerKey] ix pid (7 + trailKeys.length) :=
    ⟨bounds, Nat.le_of_eq hLenM.symm, fun _ => true, fun i _ =>
      ChainLiveness.txAccSpecs_all_nonDup_of_nodup c metas [ownerKey] (by
        simpa [metas, withdrawMultiMetas, withdrawMetas, List.map_map, Function.comp_def] using distinct)
        i.val (hl i.isLt)⟩
  have nd (i : Fin (7 + trailKeys.length)) : b.nonDup i = true := rfl
  have fF (i : Fin (7 + trailKeys.length)) := slotFacts b i.isLt rfl
  have hKeyM (r : Nat) (hr : r < trailKeys.length) : b.key ⟨7 + r, by omega⟩ = trailKeys[r]'hr :=
    congrArg TxAccMeta.key (withdrawMultiMetas_trail hr (hl (by omega)))
  have hAcctM (r : Nat) (hr : r < trailKeys.length) : b.acct ⟨7 + r, by omega⟩ = mktAcct r :=
    slot_acct b (by simpa [hKeyM r hr] using hmkt r hr)
  have lt7 {i : Nat} (h : i < 7) : i < 7 + trailKeys.length := Nat.lt_add_right _ h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ : b.acct ⟨0, lt7 (by decide)⟩ = d ∧ b.acct ⟨1, lt7 (by decide)⟩ = f ∧
      b.acct ⟨3, lt7 (by decide)⟩ = dst ∧ b.acct ⟨4, lt7 (by decide)⟩ = mnt ∧
      b.acct ⟨5, lt7 (by decide)⟩ = vlt :=
    ⟨slot_acct b hd, slot_acct b hf, slot_acct b hdst, slot_acct b hmnt, slot_acct b hvlt⟩
  obtain ⟨g0, g1, g3, g4, g5⟩ : 136 ≤ (b.acct ⟨0, by omega⟩).data.size ∧
      976 ≤ (b.acct ⟨1, by omega⟩).data.size ∧ 165 ≤ (b.acct ⟨3, by omega⟩).data.size ∧
      82 ≤ (b.acct ⟨4, by omega⟩).data.size ∧ 165 ≤ (b.acct ⟨5, by omega⟩).data.size :=
    ⟨Nat.le_of_eq size.1.symm, Nat.le_of_eq size.2.symm, Nat.le_of_eq splSz.2.2.symm, Nat.le_of_eq splSz.2.1.symm,
      Nat.le_of_eq splSz.1.symm⟩
  have wr (i : Fin (7 + trailKeys.length)) (hi : (metas[i.val]'(hl i.isLt)).isWritable = true := by rfl) :
      metaIsWritable metas (b.key i) = true := metaIsWritable_of_getElem metas (hl i.isLt) hi
  have preD := Dex.readBytes_eq_read_pre b (nd ⟨0, by omega⟩) g0
  obtain ⟨preH, preL, -⟩ := portfolioLayout.readBytes_pre b (nd ⟨1, by omega⟩) g1
  change PortfolioHeader.readBytes (b.acct ⟨1, by omega⟩).data = PortfolioHeader.read b.sPre (b.dataPtr 1) at preH
  have k0 : accKey b.sPre (b.slotPtr 0) = dexKey := (fF ⟨0, by omega⟩).key
  have k5 : accKey b.sPre (b.slotPtr 5) = vaultKey := (fF ⟨5, by omega⟩).key
  simp only [preD, preH] at magic linked dexMint dexVault capGe noOv imOk totCapGe vaultBalGe
  simp only [preD, dex_decimals_eq, dex_bump_eq] at mintDec pda
  rw [← k0, ← k5] at pda
  have hb := bounds.2.2
  have hIx : (ixSlice b).len.toNat = ix.size := Nat.mod_eq_of_lt (by omega)
  have hnd := distinct
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  let b7 : TxSlotBundle c metas [ownerKey] ix pid 7 :=
    ⟨bounds, by omega, fun _ => true, fun i _ => b.hNonDup ⟨i.val, by omega⟩ rfl⟩
  have hparse : parseStrict7Trail ACC_MEM_LO PErr.aliasedAccounts b.sPre = .ok (b.slotPtr 0, b.slotPtr 1,
      b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, b.slotPtr 6, b.slotPtr 7,
      UInt64.ofNat trailKeys.length, ixSlice b, b.progIdPtr) b.sPre := by
    have hp := parse7_exists b7 (fun _ => rfl)
    rwa [show UInt64.ofNat (metas.length - 7) = UInt64.ofNat trailKeys.length by simp [hLenM]] at hp
  have fitOf {k n m : Nat} (h2 : n ≤ m) (h1 : k ≤ n := by decide) : k ≤ m := Nat.le_trans h1 h2
  have dis (i j : Nat) (hi : i < 7 + trailKeys.length) (hj : j < 7 + trailKeys.length) (hne : i ≠ j)
      (u v : UInt64) (hu : u.toNat ≤ (b.acct ⟨i, hi⟩).data.size) (hv : v.toNat ≤ (b.acct ⟨j, hj⟩).data.size) :=
    slot_disj88 b (fun e => hne (congrArg Fin.val e)) (nd _) (nd _) hu hv
  have acc (i : Nat) (hi : i < 7 + trailKeys.length) (w : Nat) {n : Nat} (hw : w ≤ (b.acct ⟨i, hi⟩).data.size)
      (hn : n = 88 + w := by rfl) : inAccMem (b.slotPtr i) n := by
    have fit : (b.slotPtr i).toNat + 88 + (b.acct ⟨i, hi⟩).data.size + _ < 2 ^ 64 := (fF ⟨i, hi⟩).fits
    exact ⟨(fF ⟨i, hi⟩).above, by omega⟩
  have hSp : b.sPre.stackSp = 0x300000000 := rfl
  have hCA (i : Fin (7 + trailKeys.length)) := op7_callerAccount b (nd i)
  have hCW (i : Fin (7 + trailKeys.length)) (h : metaIsWritable metas (b.key i) = true) :=
    op7_callerWritable b (nd i) h
  have spl : CoreSplFacts b.sPre (b.slotPtr 0) (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4) (b.slotPtr 3) amount :=
    ⟨rfl, (show (0 : UInt64) ≤ MAX_TX_DATA_ALLOC by decide), Bool.false_ne_true,
      (show (pubkeyToBytes pid).length = 32 by simp [pubkeyToBytes, u64ToLeBytes]),
      acc 0 (by omega) 136 g0, acc 6 (by omega) 0 (Nat.zero_le _), acc 5 (by omega) 165 g5,
      acc 4 (by omega) 82 g4, acc 3 (by omega) 165 g3,
      dis 0 5 (by omega) (by omega) (by decide) 136 165 g0 g5,
      dis 0 4 (by omega) (by omega) (by decide) 136 82 g0 g4,
      dis 0 3 (by omega) (by omega) (by decide) 136 165 g0 g3,
      dis 0 6 (by omega) (by omega) (by decide) 136 0 g0 (Nat.zero_le _),
      dis 5 3 (by omega) (by omega) (by decide) 165 165 g5 g3,
      dis 5 4 (by omega) (by omega) (by decide) 165 82 g5 g4,
      dis 3 4 (by omega) (by omega) (by decide) 165 82 g3 g4,
      data_field_disj b (i := ⟨5, by omega⟩) (j := ⟨3, by omega⟩)
        (fun e => (by decide : (5 : Nat) ≠ 3) (congrArg Fin.val e)) (nd _) (nd _) (fitOf g5) (fitOf g3),
      (fF ⟨6, by omega⟩).marker, (fF ⟨4, by omega⟩).marker, (fF ⟨5, by omega⟩).marker,
      (fF ⟨6, by omega⟩).key.trans tokId, (fF ⟨4, by omega⟩).key.trans dexMint.symm, k5.trans dexVault.symm,
      fun e => hnd.2.2.2.1.2.1 ((fF ⟨3, by omega⟩).key.symm.trans (e.trans k5)),
      fun e => hnd.2.2.2.1.1 ((fF ⟨3, by omega⟩).key.symm.trans (e.symm.trans (fF ⟨4, by omega⟩).key)),
      fun e => hnd.2.2.2.2.1.1 ((fF ⟨4, by omega⟩).key.symm.trans (e.symm.trans k5)),
      (fF ⟨5, by omega⟩).owner.trans splOwn.1, (fF ⟨4, by omega⟩).owner.trans splOwn.2.1,
      (fF ⟨3, by omega⟩).owner.trans splOwn.2.2, (fF ⟨5, by omega⟩).dataLen.trans (congrArg _ splSz.1),
      (fF ⟨4, by omega⟩).dataLen.trans (congrArg _ splSz.2.1),
      (fF ⟨3, by omega⟩).dataLen.trans (congrArg _ splSz.2.2),
      hCW ⟨5, by omega⟩ (wr ⟨5, by omega⟩), hCW ⟨3, by omega⟩ (wr ⟨3, by omega⟩),
      ((fF ⟨4, by omega⟩).readU8 45 (fitOf g4)).trans mintInit,
      ((fF ⟨4, by omega⟩).readU8 44 (fitOf g4)).trans mintDec,
      ((fF ⟨5, by omega⟩).readU8 108 (fitOf g5)).trans vaultSt,
      ((fF ⟨3, by omega⟩).readU8 108 (fitOf g3)).trans destSt,
      (by
        simpa only [u64_add_0] using ((fF ⟨5, by omega⟩).readPubkey 0 (fitOf g5)).trans
          (vaultMint.trans (fF ⟨4, by omega⟩).key.symm)),
      (by
        simpa only [u64_add_0] using ((fF ⟨3, by omega⟩).readPubkey 0 (fitOf g3)).trans
          (destMint.trans (fF ⟨4, by omega⟩).key.symm)),
      ((fF ⟨5, by omega⟩).readU32 109 (fitOf g5)).trans vaultNN,
      ((fF ⟨3, by omega⟩).readU32 109 (fitOf g3)).trans destNN,
      ((fF ⟨5, by omega⟩).readPubkey 32 (fitOf g5)).trans (vaultAuth.trans k5.symm),
      Decidable.not_or_of_imp fun tag eq => vaultDelegate
        (((fF ⟨5, by omega⟩).readU32 72 (fitOf g5)).symm.trans tag)
        (((fF ⟨5, by omega⟩).readPubkey 76 (fitOf g5)).symm.trans (eq.trans k5)),
      (fF ⟨5, by omega⟩).splAmount (fitOf g5) ▸ splBal, (fF ⟨3, by omega⟩).splAmount (fitOf g3) ▸ splNoOv,
      fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl
        · exact hCA ⟨5, by omega⟩
        · exact hCA ⟨4, by omega⟩
        · exact hCA ⟨3, by omega⟩,
      pda, k5 ▸ offCurve⟩
  obtain ⟨t, run, capOut, totalOut, vaultOut, srcOut, dstOut, frame, -⟩ := core_withdraw_open_exists
    (s := b.sPre) (start := b.slotPtr 7)
    ⟨spl, hparse, acc 1 (by omega) 976 g1, dis 0 1 (by omega) (by omega) (by decide) 136 976 g0 g1,
      dis 1 5 (by omega) (by omega) (by decide) 976 165 g1 g5, dis 1 4 (by omega) (by omega) (by decide) 976 82 g1 g4,
      dis 1 3 (by omega) (by omega) (by decide) 976 165 g1 g3,
      dis 1 6 (by omega) (by omega) (by decide) 976 0 g1 (Nat.zero_le _),
      UInt64.le_iff_toNat_le.mpr (hIx ▸ ixLen), (readIxWord b 1 ixLen).trans ixAmt,
      UInt64.lt_iff_toNat_lt.mpr amtPos, (fF ⟨2, by omega⟩).signer_ne (List.mem_singleton_self _),
      (fF ⟨0, by omega⟩).writable_ne (wr ⟨0, by omega⟩), (fF ⟨1, by omega⟩).writable_ne (wr ⟨1, by omega⟩),
      (fF ⟨0, by omega⟩).owned owner.1, (fF ⟨0, by omega⟩).dataLen.trans (congrArg _ size.1), magic.1,
      (fF ⟨1, by omega⟩).owned owner.2, (fF ⟨1, by omega⟩).dataLen.trans (congrArg _ size.2), magic.2,
      k0.trans linked.1.symm, (fF ⟨2, by omega⟩).key.trans linked.2.symm,
      spl.tokNonDup, spl.mintNonDup, spl.vaultNonDup, spl.tokKey, spl.dexMint, spl.dexVault, spl.destNeVault,
      capGe, noOv, imOk, totCapGe, vaultBalGe, ⟨hSp ▸ by decide, hSp ▸ by decide⟩, hSp ▸ by decide,
      fun h => Bool.noConfusion h⟩
    _ (openFresh_serialized b mktAcct hLenM nd size.2 hAcctM hKeyM hnd.2.2.2.2.2.2.2 hk1 mktOwn mktSz mktMagic
      openLegs) ⟨hSp ▸ by decide, hSp ▸ by decide⟩
  have disp : Core.dispatch ACC_MEM_LO b.sPre = .ok () t :=
    (route_serialized bounds (by omega)).trans (ixOp ▸ run)
  have dIn {i : Fin (7 + trailKeys.length)}
      (hi : i ∈ ([⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩] : List (Fin (7 + trailKeys.length))))
      {o w : UInt64} (fit : o.toNat + w.toNat ≤ (b.acct i).data.size) {x : UInt64}
      (hx : inSpan (b.dataPtr i.val + o) w x) : dirtyData b _ x :=
    in_dirtyData_padded hi rfl (Nat.le_trans fit (Nat.le_add_right _ _)) hx
  have mem := frame.weaken fun x h => by
      rcases h with h | h | h | h | h
      · exact dIn (i := ⟨1, by omega⟩) (by simp) (fitOf g1) h
      · exact dIn (i := ⟨0, by omega⟩) (by simp) (fitOf g0) h
      · exact dIn (i := ⟨0, by omega⟩) (by simp) (fitOf g0) h
      · exact dIn (i := ⟨5, by omega⟩) (by simp) (fitOf g5) h
      · exact dIn (i := ⟨3, by omega⟩) (by simp) (fitOf g3) h
  have rb (i : Fin (7 + trailKeys.length)) (h : metaIsWritable metas (b.key i) = true) :
      SlotReadback b t i := fwd_commitTx_readback mem ⟨rfl, h⟩
  have rb0 := rb ⟨0, by omega⟩ (wr ⟨0, by omega⟩)
  have rb1 := rb ⟨1, by omega⟩ (wr ⟨1, by omega⟩)
  have rb3 := rb ⟨3, by omega⟩ (wr ⟨3, by omega⟩)
  have rb5 := rb ⟨5, by omega⟩ (wr ⟨5, by omega⟩)
  refine ⟨t, disp, run, fun _ _ _ _ _ h => AgaveConstructiveStep.target_of_ok b
      (fun _ hk => (List.mem_singleton.mp hk) ▸ h) disp,
    fun k h0 h1 h3 h5 => commitTx_not_writable_eq _ _ _ _ (by
      simp [withdrawMultiMetas, withdrawMetas, metaIsWritable, beq_false_of_ne h0.symm,
        beq_false_of_ne h1.symm, beq_false_of_ne h3.symm, beq_false_of_ne h5.symm]),
    _, _, _, _, rb0.lookup, rb1.lookup, rb5.lookup, rb3.lookup, rb0.owner_eq.trans owner.1,
    rb1.owner_eq.trans owner.2, rb5.owner_eq, rb3.owner_eq, rb0.data_size_eq, rb1.data_size_eq, rb5.data_size_eq,
    rb3.data_size_eq,
    (congrArg Dex.totalCapital (rb0.readStruct (svm_codec Dex) g0)).trans (totalOut.trans
      (congrArg (· - amount) (congrArg Dex.totalCapital preD.symm))),
    (congrArg Dex.vaultBalance (rb0.readStruct (svm_codec Dex) g0)).trans (vaultOut.trans
      (congrArg (· - amount) (congrArg Dex.vaultBalance preD.symm))),
    (congrArg PortfolioHeader.capital (rb1.readStruct (svm_codec PortfolioHeader) (fitOf g1))).trans
      (capOut.trans (congrArg (· - amount) (congrArg PortfolioHeader.capital preH.symm))),
    (commitSlot_readU64 (off := 64) rb5 (fitOf g5)).trans (srcOut.trans
      (congrArg (· - amount) ((fF ⟨5, by omega⟩).splAmount (fitOf g5)))),
    (commitSlot_readU64 (off := 64) rb3 (fitOf g3)).trans (dstOut.trans
      (congrArg (· + amount) ((fF ⟨3, by omega⟩).splAmount (fitOf g3)))), fun j hj => ?_⟩
  have rd := (rb1.readArray portfolioLayout g1).2 j.toNat hj
  have pl := preL j.toNat hj
  rw [UInt64.ofNat_toNat] at rd pl
  exact rd.trans ((legs_kept_serialized b (by omega) nd g0 g1 g3 g5 frame hj).trans pl.symm)

end Percolator.Verify.AbstractWithdrawOpenMultiLeg

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWithdrawOpenMultiLeg."
