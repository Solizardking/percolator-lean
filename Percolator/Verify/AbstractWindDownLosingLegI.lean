import Percolator.Verify.AbstractWindDownLosingLegH

namespace Percolator.Verify.AbstractWindDownLosingLeg
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify HandlerAuto ExecAuto SymExec TxBuilderAuto WireAuto WireAuto.CpiBufAuto ChainLiveness
open TxCommitFrame TxForward FrameAuto ConstructiveChainAuto Percolator.TypedAccounts LeanSVM.Verify.DoStep
open LeanSVM.Verify.MathSpecs AbstractWindDownAndLiveness AbstractWindDownTrace TypedOutageExit
open AbstractWindDownComplete AbstractWindDownMulti TypedGeneralLiveness TypedMultiMarketOutageExit
open AbstractLiqForwardHelpers Percolator.Core.Kernels.Specs
/-! ### 6. Req 2: Constructive `ClearDeadLeg` (`Op 13`) for Losing / Bankrupt Legs (`sf > 0`, `OI > 0`) -/

/-- Transaction account metas for `ClearDeadLeg` with read-only trailing sibling market accounts. -/
def trailMetas (dexKey mktKey pflKey : Pubkey) (trailing : List Pubkey) : List TxAccMeta :=
  op17Metas dexKey mktKey pflKey ++ trailing.map (fun k => ⟨k, false⟩)

@[simp] theorem trailMetas_length (dexKey mktKey pflKey : Pubkey) (trailing : List Pubkey) :
    (trailMetas dexKey mktKey pflKey trailing).length = 3 + trailing.length := by
  simp [trailMetas, op17Metas]
  omega

/-- Constructive transaction setup with trailing read-only market accounts (`trailing.length ≤ 8`). -/
theorem trailExitSetup {c : Chain} {dexKey mktKey pflKey : Pubkey} {trailing : List Pubkey}
    {ix : ByteArray} {d m f : ChainAcct} (pid : Pubkey) (packet : ix.size ≤ PACKET_DATA_SIZE)
    (htrLen : trailing.length ≤ 8) (keys : (dexKey :: mktKey :: pflKey :: trailing).Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (hf : c.accts pflKey = some f)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (hTr : ∀ k ∈ trailing, ∃ a, c.accts k = some a ∧ a.data.size = Market.size.toNat) :
    LocalTxSetup c (trailMetas dexKey mktKey pflKey trailing) [] ix pid := by
  have hBound : (trailMetas dexKey mktKey pflKey trailing).length ≤ MAX_TX_ACCOUNTS :=
    Nat.le_trans (by
      simp [trailMetas_length]
      omega) (by decide : 11 ≤ MAX_TX_ACCOUNTS)
  refine LocalTxSetup.ofLookups (fun mMeta hmem a ha => ?_) hBound packet
    (by simpa [trailMetas, op17Metas, List.map_map, Function.comp_def] using keys)
  simp only [trailMetas, op17Metas, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false,
    List.mem_map] at hmem
  rcases hmem with ((rfl | rfl | rfl) | ⟨k, hk, rfl⟩)
  · cases hd.symm.trans ha
    exact size.1 ▸ by decide
  · cases hm.symm.trans ha
    exact size.2.1 ▸ by decide
  · cases hf.symm.trans ha
    exact size.2.2 ▸ by decide
  · obtain ⟨_, ha', hsa⟩ := hTr k hk
    cases ha'.symm.trans ha
    exact hsa ▸ by decide

theorem trail_wall_slots {c : Chain} {metas : List TxAccMeta} {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas [] ix pid n) (hn : 3 ≤ n)
    (ndD : b.nonDup ⟨0, by omega⟩ = true) (ndM : b.nonDup ⟨1, by omega⟩ = true)
    (ndF : b.nonDup ⟨2, by omega⟩ = true)
    (ds : Dex.size.toNat ≤ (b.acct ⟨0, by omega⟩).data.size)
    (ms : Market.size.toNat ≤ (b.acct ⟨1, by omega⟩).data.size)
    (fs : portfolioLayout.totalSize.toNat ≤ (b.acct ⟨2, by omega⟩).data.size)
    {idx : UInt64} (idxLt : idx.toNat < 8) (fspan : SpanValid (b.dataPtr 2) portfolioLayout.totalSize)
    {x : UInt64} (hx : Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
      (Core.Kernels.legPtrAt (b.dataPtr 2) idx) x) :
    b.inDirtyDataSlots [0, 1, 2] x := by
  let d012 : List (Fin n) := [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩]
  have hd : dirtyData b d012 x := by
    rcases hx with h | h | h | h
    · exact in_dirtyData_base (by simp [d012]) ndD (Nat.le_trans ds (Nat.le_add_right ..)) h
    · exact in_dirtyData_base (by simp [d012]) ndM (Nat.le_trans ms (Nat.le_add_right ..)) h
    · exact in_dirtyData_base (by simp [d012]) ndF (Nat.le_trans (by decide) (Nat.le_trans fs (Nat.le_add_right ..))) h
    · exact in_dirtyData_base (by simp [d012]) ndF (Nat.le_trans fs (Nat.le_add_right ..)) (leg_in_pfl fspan idxLt h)
  rcases hd with ⟨i, hi, ndI, hxI⟩
  exact ⟨i, by simpa only [d012, List.map_cons, List.map_nil] using hi, ndI, hxI⟩

/-- Trailing market metadata for `trailExitFacts`. -/
structure TrailMktInfo (pid : Pubkey) (c : Chain) (k : Pubkey) : Prop where
  acct : ∃ a, c.accts k = some a ∧ a.owner = pid ∧ a.data.size = Market.size.toNat ∧
    (Market.readBytes a.data).magic = MAGIC_MARKET

theorem parseNumAccounts_of_bundle {c : Chain} {metas : List TxAccMeta} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} (b : TxSlotBundle c metas [] ix pid n) (hn : metas.length = n) :
    b.sPre.readU64 ACC_MEM_LO = UInt64.ofNat n := by
  have hP := TxBuilderAuto.parseIxOnly_ok b
  obtain ⟨_, _, h1, h2⟩ := (bind_ok_iff ..).mp hP
  obtain ⟨hr, rfl⟩ := (rawLoadU64_ok_iff ..).mp h1
  obtain ⟨_, _, -, b2⟩ := (bind_ok_iff ..).mp h2
  obtain ⟨_, _, -, c4⟩ := (bind_ok_iff ..).mp b2
  rw [← hr, (Prod.mk.inj ((pure_ok_iff ..).mp c4).1).1.symm, hn]

theorem accMem_readU64_outside_dirty012 {c : Chain} {metas : List TxAccMeta} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} (b : TxSlotBundle c metas [] ix pid n) (hn : 3 ≤ n)
    (ndD : b.nonDup ⟨0, by omega⟩ = true) (ndM : b.nonDup ⟨1, by omega⟩ = true)
    (ndF : b.nonDup ⟨2, by omega⟩ = true)
    {s : SvmState} (fr : MemStackOr b.sPre s (b.inDirtyDataSlots [0, 1, 2])) :
    s.readU64 ACC_MEM_LO = b.sPre.readU64 ACC_MEM_LO := by
  simpa only [u64_add_0] using fr.readU64_outside (⟨by decide, by decide⟩ : SpanValid ACC_MEM_LO 8) (off := 0)
    (by decide) fun x hx ⟨i, hi, _, hxI⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      have hInfo := b.slot_info (i := i) (by
        rcases hi with h | h | h
        · exact (Fin.ext h : i = ⟨0, by omega⟩) ▸ ndD
        · exact (Fin.ext h : i = ⟨1, by omega⟩) ▸ ndM
        · exact (Fin.ext h : i = ⟨2, by omega⟩) ▸ ndF)
      have hDa : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 :=
        dataPtr_toNat_of_lt (a := b.slotPtr i.val) (Nat.lt_of_le_of_lt (by omega) hInfo.2.1)
      have := hxI.1
      have : x.toNat < ACC_MEM_LO.toNat + 8 := hx.2
      omega

theorem trail_key_at {c : Chain} {dexKey mktKey pflKey : Pubkey} {trailing : List Pubkey}
    {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c (trailMetas dexKey mktKey pflKey trailing) [] ix pid
      (trailMetas dexKey mktKey pflKey trailing).length)
    (r : Fin trailing.length) : b.key ⟨3 + r.val, by simp⟩ = trailing[r.val] := by
  change ((op17Metas dexKey mktKey pflKey ++
    trailing.map (fun k => ({ key := k, isWritable := false } : TxAccMeta)))[3 + r.val]'(by
      simp [op17Metas]
      omega)).key = trailing[r.val]
  rw [List.getElem_append_right (by simp [op17Metas])]
  simp [op17Metas]

theorem trail_commit_readOnly (c : Chain) (dexKey mktKey pflKey : Pubkey) (trailing : List Pubkey)
    (t : SvmState) {key : Pubkey} (h1 : key ≠ dexKey) (h2 : key ≠ mktKey) (h3 : key ≠ pflKey) :
    (commitTx c (trailMetas dexKey mktKey pflKey trailing) [] t).accts key = c.accts key :=
  commitTx_readOnly_eq _ _ _ _ (by
    simp [trailMetas, op17Metas, metaIsWritable, beq_false_of_ne (Ne.symm h1),
      beq_false_of_ne (Ne.symm h2), beq_false_of_ne (Ne.symm h3)])
end Percolator.Verify.AbstractWindDownLosingLeg
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWindDownLosingLeg."
