import Percolator.Verify.AbstractCoreRelWireVaultFrame
import LeanSVM.Verify.Hygiene

/-!
# Relational sum transport through lifecycle commits (`AbstractCoreRelWire*`)

Measure-generic commit lemmas for the lifecycle handlers: `InitDex` (a fresh DEX and vault, no live
market moves), one rewritten market whose identity and value are kept (`one_market`), a DEX plus one
market with a caller-supplied balance (`two_update`), and the all-zero guard prefix of the market
branch of `closeAccount` (`CloseZero`), which a law turns into a zero market value.
-/

namespace Percolator.Verify.AbstractCoreRelWireCommit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open TypedChainSums.Transport hiding KeyPres CreditFrame preserve nonlive_key sized framed pair credit_lookup
  avoid_frame
open Classical AbstractSimpleSpecs AbstractVaultSpecs AgaveAuto TxCommitFrame TypedSimpleWire
open Core.SimpleOps Percolator.TypedAccounts PeelFrameAuto WireAuto.CpiBufAuto SymExec SvmPeel FrameAuto
open AbstractCoreRelWireBase AbstractCoreRelWireVaultFrame

variable {L : Meas} {w : TypedWorld} {c post : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler}

theorem initDex_sums (inv : w.Inv c) (h : Sums L w.progId c w.dexKey)
    (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (run : LiveOp.initDex.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    Sums L w.progId (commitTx c metas signers sPost) w.dexKey := by
  obtain ⟨b, _, _, _, old, mid, hd, sd, mg, wd, wv, vsz, len, mem, header, tail⟩ :=
    initDex_effect bounds policy (Or.inr ⟨w.hProgNe2022, h22⟩) (fun h => initDex_unpack_default h) run
  have nd := b.allNonDup
  have tailHead : AccMemUnchanged mid sPost (b.tx.slotPtr 0) 88 := by
    apply tail.accMemUnchanged ((WireAuto.CpiBufAuto.inAccMem_slot (nd 0)).spanValid (by
      change 88 ≤ 88 + _ + _
      omega))
    intro x hx hit
    exact (Nat.not_le_of_lt hx.2)
      (dataPtr_toNat_of_lt (FrameAuto.header_end_lt (b := b.tx) (nd 0)) ▸ hit.1)
  have read : SlotReadback b.tx sPost 0 := (readback_of_header ⟨nd 0, wd⟩ (header.trans tailHead)).1
  have full := (tail.weaken (span_dirty b.tx 0 (nd 0) hd sd)).weaken
    fun _ => b.tx.inDirtyDataSlots_sub_inDirtySlots
  have same := (b.tx.slot_unchanged_of_memStackOr full (nd 3) (by decide)).1.readU64
    (off := ABI.accDataLenOffset) (b.tx.slot_spanValid (nd 3)).2 (vsz ▸ by decide)
  have len' : (sPost.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset)).toNat ≤ 165 := by
    change mid.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset) =
      sPost.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset) at same
    have h165 : (165 : UInt64).toNat = 165 := rfl
    have hLe := UInt64.le_iff_toNat_le.mp len
    rw [← same]
    omega
  have vp : (commitTx c metas signers sPost).accts b.vaultPdaKey = some
      (readChainAcctFromSlot sPost b.vaultPdaKey (b.tx.slotPtr 3) (b.tx.acct 3).executable) :=
    commitTx_writable_at_slot c metas signers sPost wv
      (Nat.lt_of_lt_of_le (3 : Fin 6).isLt b.tx.hLen) rfl (b.tx.hNonDup 3 (nd 3))
  have vpost : (readChainAcctFromSlot sPost b.vaultPdaKey (b.tx.slotPtr 3)
      (b.tx.acct 3).executable).data.size ≤ 165 := by
    rw [readChainAcctFromSlot_size]
    exact len'
  let D k := k = b.dexKey ∨ k = b.vaultPdaKey
  have inside : FrameAuto.WithinSlot b.tx 3 (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 :=
    FrameAuto.slot_subspan (nd 3)
      (by simp [FrameAuto.slotSize, ABI.accOwnerOffset, ABI.maxPermittedDataIncrease])
  have avoidD : SlotsAvoid c metas signers D (inSpan b.dexData Dex.size) :=
    (SlotsAvoid.of_dirtyDataSlots (b := b.tx) (slots := [0]) fun i hi =>
      Or.inl (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi)))).mono
        (span_dirty b.tx 0 (nd 0) hd sd)
  have avoidV : SlotsAvoid c metas signers D (inSpan (AccountView.ownerPtr (b.tx.slotPtr 3)) 213) :=
    (SlotsAvoid.of_dirtySlots (b := b.tx) (slots := [3]) fun i hi =>
      Or.inr (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi)))).mono fun _ hit =>
        ⟨3, by decide, nd 3, slot_contains_span inside hit⟩
  have fr := avoid_frame bounds (mem.trans tail)
    (((lamports_avoid b.tx (nd 1)).union avoidV).union avoidD)
  have neD : w.dexKey ≠ b.dexKey := by
    obtain ⟨d, _, hd', live, _⟩ := inv
    intro eq
    cases Option.some.inj (hd.symm.trans (eq ▸ hd'))
    exact (by decide : MAGIC_DEX ≠ 0) (live.2.2.symm.trans mg)
  have neV : w.dexKey ≠ b.vaultPdaKey := by
    obtain ⟨d, _, hd', live, _⟩ := inv
    intro eq
    have hv : c.accts b.vaultPdaKey = some d := eq ▸ hd'
    have rd : b.tx.acct 3 = d := AgaveAuto.acctOrEmpty_eq_of_lookup hv
    exact (by decide : (0 : Nat) ≠ Dex.size.toNat) (vsz.symm.trans (rd ▸ live.2.1))
  apply preserve h
  · intro k
    by_cases eqD : k = b.dexKey
    · subst k
      have rd : b.tx.acct 0 = old := AgaveAuto.acctOrEmpty_eq_of_lookup hd
      exact sized hd read.lookup sd (read.data_size_eq.trans (rd ▸ sd)) (by decide)
    by_cases eqV : k = b.vaultPdaKey
    · subst k
      apply nonlive_key
      · intro a ha hl
        have rd : b.tx.acct 3 = a := AgaveAuto.acctOrEmpty_eq_of_lookup ha
        exact (by decide : (0 : Nat) ≠ Market.size.toNat) (vsz.symm.trans (rd ▸ hl.2.1))
      · intro a ha hl
        have hSz : 165 < Market.size.toNat := by decide
        cases Option.some.inj (vp.symm.trans ha)
        have := hl.2.1
        omega
    · exact framed fr (not_or.mpr ⟨eqD, eqV⟩)
  · obtain ⟨d, _, hd', _⟩ := inv
    obtain ⟨d', hp, _, bytes⟩ := fr.present _ _ (not_or.mpr ⟨neD, neV⟩) hd'
    simp only [Chain.acctOrEmpty, hp, hd', dexOf, bytes]

theorem two_update {n : Nat} (b : TxSlotBundle c metas signers ix w.progId n)
    (i j : Fin n) {d m : ChainAcct} (ni : b.nonDup i = true) (nj : b.nonDup j = true)
    (wi : metaIsWritable metas (b.key i) = true) (wj : metaIsWritable metas (b.key j) = true)
    (hd : c.accts (b.key i) = some d) (hm : c.accts (b.key j) = some m)
    (dl : IsDexAcct w.progId d) (sm : m.data.size = Market.size.toNat)
    (inv : w.Inv c) (h : Sums L w.progId c w.dexKey)
    (mem : MemStackOr b.sPre sPost (fun x =>
      inSpan (b.dataPtr i.val) Dex.size x ∨ inSpan (b.dataPtr j.val) Market.size x))
    (balance : ∀ a, (commitTx c metas signers sPost).accts (b.key j) = some a →
      a.owner = m.owner → a.data.size = m.data.size → mktOf a = Market.read sPost (b.dataPtr j.val) →
      (if w.dexKey = b.key i then L.dv (Dex.read sPost (b.dataPtr i.val))
        else L.dv (dexOf (c.acctOrEmpty w.dexKey))) + L.creditAt w.progId w.dexKey c (b.key j) =
      L.dv (dexOf (c.acctOrEmpty w.dexKey)) +
        (if IsMktAcct w.progId a ∧ (mktOf a).dex = w.dexKey then L.credit a else 0)) :
    Sums L w.progId (commitTx c metas signers sPost) w.dexKey := by
  have fr := avoid_frame b.hB (mem.weaken fun x hx => hx.elim
    (in_slot_dirty ni (by simp : i.val ∈ [i.val, j.val]) hd dl.2.1)
    (in_slot_dirty nj (by simp : j.val ∈ [i.val, j.val]) hm sm))
    (SlotsAvoid.of_dirtyDataSlots (b := b) (slots := [i.val, j.val])
      (dirty := fun k => k = b.key i ∨ k = b.key j) fun k hk => by
        rcases List.mem_cons.mp hk with hk | hk
        · exact Or.inl (congrArg b.key (Fin.ext hk))
        · exact Or.inr (congrArg b.key (Fin.ext (List.mem_singleton.mp hk))))
  have frame := mem.weaken fun x hx => hx.elim
    (in_slot_dirty ni (by simp : i.val ∈ [i.val, j.val]) hd dl.2.1)
    (in_slot_dirty nj (by simp : j.val ∈ [i.val, j.val]) hm sm)
  have rd := (readback_of_header (b := b) ⟨ni, wi⟩ (b.hdr_unchanged_of_inDirtyDataSlots frame ni)).1
  have rm := (readback_of_header (b := b) ⟨nj, wj⟩ (b.hdr_unchanged_of_inDirtyDataSlots frame nj)).1
  have oldD : b.acct i = d := AgaveAuto.acctOrEmpty_eq_of_lookup hd
  have oldM : b.acct j = m := AgaveAuto.acctOrEmpty_eq_of_lookup hm
  apply h.of_single_update (key := b.key j)
  · intro k a live
    by_cases eq : k = b.key j
    · exact .inl eq
    · by_cases eqD : k = b.key i
      · subst k
        exact .inr ((sized (L := L) hd rd.lookup dl.2.1 (rd.data_size_eq.trans (oldD ▸ dl.2.1)) (by decide)).2 a live)
      · exact .inr ((framed (L := L) fr (not_or.mpr ⟨eqD, eq⟩)).2 a live)
  · intro k ne
    by_cases eqD : k = b.key i
    · subst k
      exact (sized (L := L) hd rd.lookup dl.2.1 (rd.data_size_eq.trans (oldD ▸ dl.2.1)) (by decide)).1
    · exact (framed (L := L) fr (not_or.mpr ⟨eqD, ne⟩)).1
  · have localBalance := balance _ rm.lookup (rm.owner_eq.trans (congrArg ChainAcct.owner oldM))
      (rm.data_size_eq.trans (congrArg (fun a : ChainAcct => a.data.size) oldM))
      (rm.readStruct (svm_codec Market) (by simpa only [oldM, sm] using Nat.le_refl Market.size.toNat))
    rw [credit_lookup rm.lookup]
    have readD : dexOf ((commitTx c metas signers sPost).acctOrEmpty (b.key i)) =
        Dex.read sPost (b.dataPtr i.val) := rd.readStruct (svm_codec Dex)
          (by simpa only [oldD, dl.2.1] using Nat.le_refl Dex.size.toNat)
    by_cases eq : w.dexKey = b.key i
    · simpa only [eq, ite_true, readD]
        using localBalance
    · have ne := key_ne_dex b j inv hm (sm ▸ by decide)
      obtain ⟨da, _, hda, live, _⟩ := inv
      obtain ⟨da', hp, _, bytes⟩ := fr.present _ _ (not_or.mpr ⟨eq, ne⟩) hda
      simp only [eq, ite_false] at localBalance
      simpa only [Chain.acctOrEmpty, hp, hda, dexOf, bytes] using localBalance

theorem one_market {n : Nat} (b : TxSlotBundle c metas signers ix w.progId n)
    (i : Fin n) {a : ChainAcct} (nd : b.nonDup i = true) (wr : metaIsWritable metas (b.key i) = true)
    (ha : c.accts (b.key i) = some a) (sz : a.data.size = Market.size.toNat)
    (inv : w.Inv c) (h : Sums L w.progId c w.dexKey)
    (mem : MemStackOr b.sPre sPost (inSpan (b.dataPtr i.val) Market.size))
    (magic : (Market.read sPost (b.dataPtr i.val)).magic = (mktOf a).magic)
    (dex : (Market.read sPost (b.dataPtr i.val)).dex = (mktOf a).dex)
    (value : L.mv (Market.read sPost (b.dataPtr i.val)) = L.mv (mktOf a)) :
    Sums L w.progId (commitTx c metas signers sPost) w.dexKey := by
  have frame := mem.weaken (span_dirty b i nd ha sz)
  have rd := (readback_of_header (b := b) ⟨nd, wr⟩ (b.hdr_unchanged_of_inDirtyDataSlots frame nd)).1
  have old : b.acct i = a := AgaveAuto.acctOrEmpty_eq_of_lookup ha
  have read : mktOf ((commitTx c metas signers sPost).acctOrEmpty (b.key i)) =
      Market.read sPost (b.dataPtr i.val) := rd.readStruct (svm_codec Market)
        (by simpa only [old, sz] using Nat.le_refl Market.size.toNat)
  apply one_pres inv h (avoid_frame b.hB frame
    (SlotsAvoid.of_dirtyDataSlots (b := b) (slots := [i.val]) fun j hj =>
      congrArg b.key (Fin.ext (List.mem_singleton.mp hj)))) (key_ne_dex b i inv ha (sz ▸ by decide))
  apply (pair ha rd.lookup ?_ ?_).1
  · simp only [IsMktAcct, rd.owner_eq, rd.data_size_eq, old, read, magic, dex]
  · simp only [Meas.credit, read, value]

def closeMarketChecks (data : Ptr) (dlen : UInt64) : SolanaM UInt64 := do
  SolanaM.require (dlen == Market.size) Err.invalidAccountData
  SolanaM.require ((← Market.get_status data) == STATUS_RESOLVED) PErr.invalidStatus
  SolanaM.require ((← Market.get_oiLong data) == 0 && (← Market.get_oiShort data) == 0 &&
                   (← Market.get_rawBasisLong data) == 0 && (← Market.get_rawBasisShort data) == 0 &&
                   (← Market.get_insurance data) == 0 && (← Market.get_insFronted data) == 0 &&
                   (← Market.get_buffer data) == 0 &&
                   (← Market.get_realizedPool data) == 0 && (← Market.get_rewardAccrued data) == 0 &&
                   (← Market.get_activeLegs data) == 0 && (← Market.get_totalPosPnl data) == 0) PErr.nonzeroState
  pure (Market.size >>> 3)

/-- The eleven zero guards `closeAccount` checks on a market, as reads at the market pointer. -/
def CloseZero (s : SvmState) (data : Ptr) : Prop :=
  ((((((((((s.readU64 (data + Market.oiLongOff) = 0 ∧
    s.readU64 (data + Market.oiShortOff) = 0) ∧
    s.readU64 (data + Market.rawBasisLongOff) = 0) ∧
    s.readU64 (data + Market.rawBasisShortOff) = 0) ∧
    s.readU64 (data + Market.insuranceOff) = 0) ∧
    s.readU64 (data + Market.insFrontedOff) = 0) ∧
    s.readU64 (data + Market.bufferOff) = 0) ∧
    s.readU64 (data + Market.realizedPoolOff) = 0) ∧
    s.readU64 (data + Market.rewardAccruedOff) = 0) ∧
    s.readU64 (data + Market.activeLegsOff) = 0) ∧
    s.readU64 (data + Market.totalPosPnlOff) = 0)

theorem closeMarketChecks_zero {data dlen v : UInt64} {s t : SvmState}
    (run : closeMarketChecks data dlen s = .ok v t) : CloseZero s data := by
  unfold closeMarketChecks at run
  svm_peel_all run
  unfold CloseZero
  assumption

theorem close_market_guards
    (b : Core.SimpleOps.CloseAccountAccs.Bundle c metas signers ix w.progId)
    (bounds : AgaveTxBounds c metas signers ix)
    (run : handleCloseAccount ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () sPost)
    (magic : (serializeTx c metas signers ix w.progId).readU32
      (AccountView.dataPtr (b.tx.slotPtr 0)) = MAGIC_MARKET) :
    CloseZero b.tx.sPre (b.tx.dataPtr 0) := by
  obtain ⟨⟨_, _, _, _, _⟩, _, unpack, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, bx, rfl, rfl, rfl, rfl, rfl⟩ := Core.SimpleOps.CloseAccountAccs.unpack_sound bounds unpack
  change (serializeTx c metas signers ix w.progId).readU32
    (AccountView.dataPtr (bx.tx.slotPtr 0)) = MAGIC_MARKET at magic
  dsimp only at run
  iterate 3 svm_peel_step run
  obtain ⟨⟨⟩, _, hk, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, rfl⟩ := (requireKeyNe_ok_iff ..).mp hk
  svm_peel_all run
  simp only [PortfolioHeader.magicOff, u64_add_0] at run
  rw [magic] at run
  simp only [show (MAGIC_MARKET == MAGIC_PORTFOLIO) = false from rfl, beq_self_eq_true,
    Bool.false_eq_true, ↓reduceIte] at run
  have factored : (closeMarketChecks (AccountView.dataPtr (bx.tx.slotPtr 0))
    (bx.tx.sPre.readU64 (bx.tx.slotPtr 0 + ABI.accDataLenOffset)) >>= fun words => do
      zeroWordsRun (AccountView.dataPtr (bx.tx.slotPtr 0)) words
      PortfolioHeader.set_magic (AccountView.dataPtr (bx.tx.slotPtr 0)) MAGIC_CLOSED
      let al ← AccountView.lamports (bx.tx.slotPtr 0)
      let dl ← AccountView.lamports bx.destPtr
      AccountView.setLamports bx.destPtr (← checkedAdd64 dl al)
      AccountView.setLamports (bx.tx.slotPtr 0) 0) bx.tx.sPre = .ok () sPost := by
    simpa only [closeMarketChecks, bind_assoc, TxSlotBundle.sPre] using run
  obtain ⟨_, _, checked, _⟩ := (bind_ok_iff ..).mp factored
  exact closeMarketChecks_zero checked

/-- A market closed by `closeAccount` has zero value under any measure that vanishes on `CloseZero`. -/
theorem close_zero_market
    (zero : ∀ {s : SvmState} {data : Ptr}, CloseZero s data → L.mv (Market.read s data) = 0)
    (b : Core.SimpleOps.CloseAccountAccs.Bundle c metas signers ix w.progId) (bounds : AgaveTxBounds c metas signers ix)
    (run : handleCloseAccount ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () sPost)
    {a : ChainAcct} (ha : c.accts b.accKey = some a) (live : IsMktAcct w.progId a) : L.credit a = 0 := by
  have old : b.tx.acct 0 = a := AgaveAuto.acctOrEmpty_eq_of_lookup ha
  subst old
  have slot := ConstructiveChainAuto.slotFacts b.tx (k := 0) (by decide) b.acc_nonDup
  have size : (b.tx.acct 0).data.size = Market.size.toNat := live.2.1
  have magic := (slot.readU32 0
    (show (0 : UInt64).toNat + 4 ≤ (b.tx.acct 0).data.size from size ▸ by decide)).trans
      (show byteArrayReadU32 (b.tx.acct 0).data 0 = MAGIC_MARKET from live.2.2)
  simp only [u64_add_0] at magic
  have hp := Market.readBytes_eq_read_pre b.tx b.acc_nonDup
    (show Market.size.toNat ≤ (b.tx.acct 0).data.size by simpa only [live.2.1] using Nat.le_refl _)
  have z := zero (close_market_guards b bounds run magic)
  exact (congrArg L.mv hp).trans z

end Percolator.Verify.AbstractCoreRelWireCommit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreRelWireCommit."
