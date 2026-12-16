import Percolator.Verify.AbstractPortfolioSumsLiqFee
import LeanSVM.Verify.Hygiene
/-!
# `PortfolioSums` liquidation: commit frames and mode 0 (percolator-lean#78)
Commit readback of the victim portfolio and the DEX after the fee stage, the frame of every other key,
and the mode-0 liquidation commit.
-/
namespace Percolator.Verify.AbstractPortfolioSumsT2
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.MathSpecs Percolator
open LeanSVM.Math
open TypedChainComposition TypedChainSums AbstractTradeWire1 TypedLiqPhases
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs AbstractKernelInvPfl
open AbstractTradeWire2 AbstractLiqMode1Base TypedLiqId TypedLiqEnv4
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.AgaveAuto
open TypedChainSums.Transport
theorem commit_frames {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {u t : SvmState} {ds ex : List Nat}
    (_hnd : ∀ i, b.nonDup i = true) (fee : FeeAccounting b hCpi u ds)
    (tail : MemStackOr u t (DirtyData b ([0, 1, 2] ++ ex))) (_ex7 : ∀ j ∈ ex, j = 7) :
    (∀ j (hj : j < metas.length), NdSlot c metas signers j hj → j < 3 ∨ j = 7 →
      AccMemUnchanged b.sPre t (b.slotPtr j) 88) ∧
    CreditFrame c (commitTx c metas signers t)
      (fun k => ∃ j, ∃ hj : j < metas.length, j ∈ [0, 1, 2] ++ ex ++ ds ∧ (metas[j]'hj).key = k) := by
  have first3 {j : Nat} (mem : j ∈ [0, 1, 2]) : j < 3 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    omega
  constructor
  · intro j hj ndj small
    have feeHdr : AccMemUnchanged b.sPre u (b.slotPtr j) 88 := fun _ hx =>
      (mem_clean fee.foot hj ndj (fun hit => by
        rcases fee.slots j hit with h | h
        all_goals omega) (Or.inr rfl) (Nat.le_add_right _ _) hx).symm
    exact feeHdr.trans fun _ hx =>
      (mem_clean (ds1 := []) (tail.weaken fun _ => Or.inl ∘ Or.inl) hj ndj nofun
        (Or.inr rfl) (Nat.le_add_right _ _) hx).symm
  · have avoid : SlotsAvoid c metas signers
        (fun k => ∃ j, ∃ hj : j < metas.length,
          j ∈ [0, 1, 2] ++ ex ++ ds ∧ (metas[j]'hj).key = k)
        (fun x => (DirtyData b ([0, 1, 2] ++ ex) x ∨ b.inDirtySlots ds x) ∨
          x.toNat < ACC_MEM_LO.toNat) := by
      intro j hj ndj clean x hx
      exact slot_avoid b hj ndj
        (fun hit => clean ⟨j, hj, List.mem_append_right _ hit, rfl⟩)
        (inSlotHeaderOrData_sub_inSlotFull
          (serializeTx_slot_info c metas signers ix w.progId b.hB hj ndj).2.1 hx)
        (Or.inl fun hit => clean ⟨j, hj, List.mem_append_left _ hit, rfl⟩)
    have frame := accountFrame_of_avoid (pid := w.progId) (s := b.sPreCpi hCpi) b.hB rfl
      ((fee.foot.trans tail).weaken fun _ hit => hit.elim
        (Or.imp_left (Or.imp_left fun ⟨j, hj, mem, ndj, span⟩ =>
          ⟨j, hj, List.mem_append_left _ mem, ndj, span⟩)) (Or.inl ∘ Or.inl)) avoid
    exact ⟨fun k a clean ha => by
      obtain ⟨a', ha', owner, bytes, _⟩ := frame.present k a clean ha
      exact ⟨a', ha', owner, bytes⟩, frame.absent⟩
theorem portfolio_commit {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {n : Nat} {b : TxSlotBundle c metas signers ix w.progId n}
    {t : SvmState} {i : Fin n} {a : ChainAcct} {pre post : PortfolioHeader}
    (old : c.accts (b.key i) = some a) (live : IsPflAcct w.progId a)
    (read : TxCommitFrame.SlotReadback b t i) (before : pflOf a = pre)
    (after : PortfolioHeader.read t (b.dataPtr i.val) = post)
    (magic : post.magic = pre.magic) (dex : post.dex = pre.dex) :
    (∀ a', PortfolioAt w.progId w.dexKey (commitTx c metas signers t) (b.key i) a' →
      ∃ old, PortfolioAt w.progId w.dexKey c (b.key i) old) ∧
    portfolioCreditAt w.progId w.dexKey c (b.key i) =
      (if pre.dex = w.dexKey then pre.capital.toNat + pre.totalLockedMm.toNat else 0) ∧
    portfolioCreditAt w.progId w.dexKey (commitTx c metas signers t) (b.key i) =
      (if pre.dex = w.dexKey then post.capital.toNat + post.totalLockedMm.toNat else 0) := by
  have sz : (b.acct i).data.size = portfolioLayout.totalSize.toNat :=
    (congrArg (·.data.size) (acctOrEmpty_eq_of_lookup old)).trans live.2.1
  have rd : pflOf ((commitTx c metas signers t).acctOrEmpty (b.key i)) = post :=
    (read.readStruct (svm_codec PortfolioHeader) (by rw [sz]
                                                     decide)).trans after
  have lookup := read.lookup
  have eq : (commitTx c metas signers t).acctOrEmpty (b.key i) = _ := acctOrEmpty_eq_of_lookup lookup
  rw [eq] at rd
  have typed : IsPflAcct w.progId _ :=
    ⟨read.owner_eq.trans ((congrArg ChainAcct.owner (acctOrEmpty_eq_of_lookup old)).trans live.1),
      read.data_size_eq.trans sz, (congrArg PortfolioHeader.magic rd).trans
        (magic.trans ((congrArg PortfolioHeader.magic before).symm.trans live.2.2))⟩
  refine ⟨?_, ?_, ?_⟩
  · intro a' ha
    cases Option.some.inj (lookup.symm.trans ha.1)
    exact ⟨a, old, live, before ▸ dex ▸ rd ▸ ha.2.2⟩
  · simp only [credit_lookup old, live, true_and, portfolioCredit, before]
  · simp only [credit_lookup lookup, typed, true_and, portfolioCredit, rd, dex]
theorem commit_other {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {u t : SvmState} {ds ex : List Nat} {q : Pubkey}
    (P : DMPCtx c metas signers ix w.progId) (hnd : ∀ i, b.nonDup i = true)
    (fee : FeeAccounting b hCpi u ds)
    (tail : MemStackOr u t (DirtyData b ([0, 1, 2] ++ ex))) (ex7 : ∀ j ∈ ex, j = 7)
    (exQ : ∀ j (hj : j < metas.length), j ∈ ex → (metas[j]'hj).key = q) :
    ∀ k, k ≠ b.key 2 → k ≠ q →
      KeyPres w.progId w.dexKey c (commitTx c metas signers t) k := by
  obtain ⟨header, frame⟩ := commit_frames hnd fee tail ex7
  have read (i : Fin 7) (small : i.val < 3) (wr : metaIsWritable metas (b.key i) = true) :=
    (TxCommitFrame.readback_of_header (b := b) ⟨hnd i, wr⟩
      (header i.val (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i (hnd i)) (.inl small))).1
  intro k victim takeover
  by_cases dx : k = b.key 0
  · subst k
    exact sized P.hD (read 0 (by decide) P.wD).lookup P.szD
      ((read 0 (by decide) P.wD).data_size_eq.trans
        ((congrArg (·.data.size) (acctOrEmpty_eq_of_lookup P.hD)).trans P.szD)) (by decide)
  by_cases mk : k = b.key 1
  · subst k
    exact sized P.hM (read 1 (by decide) P.wM).lookup P.szM
      ((read 1 (by decide) P.wM).data_size_eq.trans
        ((congrArg (·.data.size) (acctOrEmpty_eq_of_lookup P.hM)).trans P.szM)) (by decide)
  by_cases dirty : ∃ j, ∃ hj : j < metas.length,
      j ∈ [0, 1, 2] ++ ex ++ ds ∧ (metas[j]'hj).key = k
  · obtain ⟨j, hj, mem, key⟩ := dirty
    rcases List.mem_append.mp mem with body | token
    · rcases List.mem_append.mp body with small | extra
      · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by simpa using small
        · exact (dx key.symm).elim
        · exact (mk key.symm).elim
        · exact (victim key.symm).elim
      · exact (takeover (key.symm.trans (exQ j hj extra))).elim
    · have slots : ∀ j ∈ [0, 1, 2] ++ ex, j < 3 ∨ j = 7 := by
        intro j hit
        rcases List.mem_append.mp hit with h | h
        · apply Or.inl
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          omega
        · exact Or.inr (ex7 j h)
      exact key ▸ fee.tokens tail slots j hj token
  · exact framed frame dirty
theorem commit_capital {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {u t : SvmState} {ds ex : List Nat} {q : Pubkey}
    (P : DMPCtx c metas signers ix w.progId) (hnd : ∀ i, b.nonDup i = true) (inv : w.Inv c)
    (fee : FeeAccounting b hCpi u ds)
    (tail : MemStackOr u t (DirtyData b ([0, 1, 2] ++ ex))) (ex7 : ∀ j ∈ ex, j = 7)
    (exQ : ∀ j (hj : j < metas.length), j ∈ ex → (metas[j]'hj).key = q)
    (qNe : q ≠ w.dexKey) :
    (dexOf ((commitTx c metas signers t).acctOrEmpty w.dexKey)).totalCapital =
      if b.key 0 = w.dexKey then (Dex.read t (b.dataPtr 0)).totalCapital
      else (dexOf (c.acctOrEmpty w.dexKey)).totalCapital := by
  obtain ⟨header, frame⟩ := commit_frames hnd fee tail ex7
  by_cases same : b.key 0 = w.dexKey
  · simp only [same, ite_true]
    have read := (TxCommitFrame.readback_of_header (b := b) (i := 0) ⟨hnd 0, P.wD⟩
      (header 0 (Nat.lt_of_lt_of_le (by decide) b.hLen) (b.hNonDup 0 (hnd 0)) (.inl (by decide)))).1
    exact congrArg Dex.totalCapital (same ▸ read.readStruct (svm_codec Dex) (size_le P.hD P.szD))
  · simp only [same, ite_false]
    rcases fee.dexNe same tail (fun j h => (List.mem_append.mp h).elim (fun h => .inl (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        omega)) fun e => .inr (ex7 j e)) with hDexNe | hDexKeep
    · have md := key_ne_dex b 1 inv P.hM (P.szM ▸ by decide)
      have pd := key_ne_dex b 2 inv P.hP (P.szP ▸ by decide)
      obtain ⟨d, _, hd, typed, _⟩ := inv
      obtain ⟨d', hd', _, bytes⟩ := frame.present w.dexKey d (by
        rintro ⟨j, hj, mem, key⟩
        rcases List.mem_append.mp mem with body | token
        · rcases List.mem_append.mp body with small | extra
          · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by simpa using small
            · exact same key
            · exact md key.symm
            · exact pd key.symm
          · exact qNe ((exQ j hj extra).symm.trans key)
        · exact hDexNe j hj token key) hd
      simp only [Chain.acctOrEmpty, hd', hd, dexOf, bytes]
    · obtain ⟨d, _, hd, _⟩ := inv
      obtain ⟨d', hd', bytes⟩ := hDexKeep d hd
      simp only [Chain.acctOrEmpty, hd', hd, dexOf, bytes]
/-- Commit mode-0 liquidation after the settlement and fee prefix. -/
theorem liquidate_mode0_preserves_portfolioSums {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {u t : SvmState} {ds feeDS : List Nat} {fee : Nat} {i : UInt64}
    (P : DMPCtx c metas signers ix w.progId) (hnd : ∀ i, b.nonDup i = true)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)) (hi : i.toNat < 8)
    (inv : w.Inv c) (sums : PortfolioSums w.progId c w.dexKey)
    (FS : FeeStage w b hCpi u i feeDS fee) (FA : FeeAccounting b hCpi u ds)
    (creditPre : CreditDelta (b.dataPtr 0) (b.dataPtr 2) (b.sPreCpi hCpi) u)
    {side : UInt8} {raw cur : UInt64}
    (run : mode0Phase (b.dataPtr 1) (b.dataPtr 2) i side raw cur u = .ok () t) :
    PortfolioSums w.progId (commitTx c metas signers t) w.dexKey := by
  obtain ⟨ident, dex, mem, _, _⟩ := mode0_id_frame_gsum pf hi side raw cur
    (FS.room.mono (by omega)) run
  have tail : MemStackOr u t (DirtyData b ([0, 1, 2] ++ [])) :=
    mem.weaken fun _ hit => dirty_lift (pflFoot_inDirty b hnd P hit)
  have credit := liq_mode0_phase_credit pf hi side raw cur (FS.room.mono (by omega)) run
  have id := FS.id.trans ident
  obtain ⟨hdr, _⟩ := commit_frames hnd FA tail nofun
  have read := (TxCommitFrame.readback_of_header (b := b) (i := 2) ⟨hnd 2, P.wP⟩
    (hdr 2 (Nat.lt_of_lt_of_le (by decide) b.hLen) (b.hNonDup 2 (hnd 2)) (.inl (by decide)))).1
  have oldHdr : pflOf P.oP = PortfolioHeader.read (b.sPreCpi hCpi) (b.dataPtr 2) :=
    chain_hdr_eq_read pf.vp P.agP
  obtain ⟨cover, before, after⟩ := portfolio_commit (b := b) (i := 2) P.hP
    ⟨P.ownP, portfolioLayout_totalSize ▸ P.szP, P.magP⟩ read oldHdr rfl id.2.2.2.1 id.2.2.2.2
  have other := commit_other (q := b.key 2) P hnd FA tail nofun nofun
  have cap := commit_capital (q := b.key 2) P hnd inv FA tail nofun nofun
    (Ne.symm (key_ne_dex b 2 inv P.hP (P.szP ▸ by decide)))
  apply sums.of_single_update (key := b.key 2)
  · intro k a live
    by_cases same : k = b.key 2
    · exact Or.inl same
    · exact Or.inr ((other k same same).2 a live)
  · exact fun k ne => (other k ne ne).1
  · rw [before, after, cap]
    have link : (PortfolioHeader.read (b.sPreCpi hCpi) (b.dataPtr 2)).dex = b.key 0 :=
      (congrArg PortfolioHeader.dex (dmp_hdr_mem (b.sPreCpi_mem hCpi) (b.dataPtr 2))).trans P.pflDex
    simp only [link]
    by_cases same : b.key 0 = w.dexKey
    · simp only [same, ite_true]
      have preDex : dexOf (c.acctOrEmpty w.dexKey) = Dex.read (b.sPreCpi hCpi) (b.dataPtr 0) := by
        have old : c.accts (b.key 0) = some P.oD := P.hD
        rw [← same, acctOrEmpty_eq_of_lookup old]
        exact P.rdD.trans (dmp_dex_mem (b.sPreCpi_mem hCpi) (b.dataPtr 0)).symm
      rw [preDex]
      unfold CreditDelta at creditPre
      have dexCredit := congrArg (fun d : Dex => d.totalCapital.toNat) dex
      change (Dex.read t (b.dataPtr 0)).totalCapital.toNat +
          ((PortfolioHeader.read (b.sPreCpi hCpi) (b.dataPtr 2)).capital.toNat +
            (PortfolioHeader.read (b.sPreCpi hCpi) (b.dataPtr 2)).totalLockedMm.toNat) =
        (Dex.read (b.sPreCpi hCpi) (b.dataPtr 0)).totalCapital.toNat +
          ((PortfolioHeader.read t (b.dataPtr 2)).capital.toNat +
            (PortfolioHeader.read t (b.dataPtr 2)).totalLockedMm.toNat)
      omega
    · simp only [same, ite_false, Nat.add_zero]
end Percolator.Verify.AbstractPortfolioSumsT2
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractPortfolioSumsT2."
