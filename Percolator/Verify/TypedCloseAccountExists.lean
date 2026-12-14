import Percolator.Core.Dispatch
import Percolator.Verify.TypedSimpleSpecs
import Percolator.Verify.TypedReduceOnlyForward
import Percolator.Verify.TypedChainComposition
import LeanSVM.Verify.TxForward

/-!
Typed close-account guard specification and constructive existence (op 19).

`handleCloseAccount_guard_spec` strengthens `handleCloseAccount_spec` on the
portfolio branch with every guard the handler enforces before reclaiming rent:
`capital = 0`, `totalLockedMm = 0`, `totalMm = 0`, `totalIm = 0`, every leg
inactive and flat (so the active-leg count is zero), the portfolio zeroed with
closed magic on the final state, and the exact rent lamport transfer to the
destination, together with the exact `WritesWithin` footprint of the tail
program (portfolio data span plus the two lamport spans), writability,
program ownership, and size facts.
`handleCloseAccount_exists` and `op19_closeAccount_dispatch_exists` prove the
converse direction constructively for an emptied flat portfolio with a
distinct writable recipient, while `handleCloseAccount_owner_exists` and
`op19_closeAccount_owner_dispatch_exists` prove the owner-as-recipient case
(raw destination duplicate marker `1` resolving to the authority).
`closeAccount_concrete_witness` and `closeAccount_owner_concrete_witness`
instantiate both directions on concrete kernel-checked memory.
-/

namespace Percolator.Verify.TypedCloseAccountExists

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.SymExec LeanSVM.Verify.SvmPeel
open LeanSVM.Verify.TxForward Percolator Percolator.Core.SimpleOps Percolator.Core.Kernels
open Percolator.Verify.TypedSimpleSpecs Percolator.Verify.TypedReduceOnlyForward
open Percolator.Verify.TypedReduceOnlyForwardStep
open PeelFrameAuto WireAuto.CpiBufAuto LeanSVM.Verify.FrameAuto

/-- Number of leg slots whose `active` byte is nonzero. -/
def activeLegCount (s : SvmState) (p : Ptr) : Nat :=
  (List.range 8).countP fun j => (Leg.read s (legPtrAt p (UInt64.ofNat j))).active != 0

/-- Every leg slot is inactive and flat. -/
def legFlatAll (s : SvmState) (p : Ptr) : Prop :=
  ∀ j : UInt64, j.toNat < 8 →
    (Leg.read s (legPtrAt p j)).active = 0 ∧ (Leg.read s (legPtrAt p j)).side = SIDE_FLAT

theorem activeLegCount_eq_zero {s : SvmState} {p : Ptr} (h : legFlatAll s p) :
    activeLegCount s p = 0 := by
  unfold activeLegCount
  rw [List.countP_eq_zero]
  intro j hj
  rw [List.mem_range] at hj
  have hj8 : (UInt64.ofNat j).toNat < 8 := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
    exact hj
  have ha := (h (UInt64.ofNat j) hj8).1
  simp [ha]

private theorem legPtrAt_toNat {p j : Ptr} (hp : p.toNat + PflOff.size.toNat < 2 ^ 64)
    (hj : j.toNat < 8) : (legPtrAt p j).toNat = p.toNat + 144 + j.toNat * 104 := by
  have hsz : PflOff.size.toNat = 976 := rfl
  change (p + 144 + j * 104).toNat = _
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat]
  omega

theorem legFlatAll_of_mem_zero {s : SvmState} {p : Ptr} (hp : p.toNat + PflOff.size.toNat < 2 ^ 64)
    (hzero : ∀ x : UInt64, inSpan p PflOff.size x → p.toNat + 4 ≤ x.toNat → s.mem x = 0)
    (hfit : ∀ j : UInt64, j.toNat < 8 →
      inSpan p PflOff.size (legPtrAt p j) ∧ inSpan p PflOff.size (legPtrAt p j + 1) ∧
        p.toNat + 4 ≤ (legPtrAt p j).toNat) :
    legFlatAll s p := by
  intro j hj
  obtain ⟨h0, h1, h4⟩ := hfit j hj
  have hsz : PflOff.size.toNat = 976 := rfl
  have hleg := legPtrAt_toNat hp hj
  refine ⟨?_, ?_⟩
  · have e : (Leg.read s (legPtrAt p j)).active = s.readU8 (legPtrAt p j) := by simp [Leg.read]
    exact e ▸ hzero (legPtrAt p j) h0 h4
  · have e : (Leg.read s (legPtrAt p j)).side = s.readU8 (legPtrAt p j + 1) := by simp [Leg.read]
    have h1n : (1 : UInt64).toNat = 1 := rfl
    have hb : (legPtrAt p j).toNat + (1 : UInt64).toNat < 2 ^ 64 := by omega
    rw [e]
    exact hzero (legPtrAt p j + 1) h1 (by
      rw [u64_add_toNat_noWrap hb, h1n, hleg]
      omega)

private theorem via {α β : Type} {act : SolanaM α} {f : α → SolanaM β} {s t : SvmState} {r : β}
    {P : α → SvmState → Prop} (run : (act >>= f) s = .ok r t)
    (spec : ∀ {v u}, act s = .ok v u → P v u) :
    ∃ v u, P v u ∧ f v u = .ok r t :=
  let ⟨v, u, ok, next⟩ := (bind_ok_iff ..).mp run
  ⟨v, u, spec ok, next⟩

private theorem zero_and_magic_post {data size : Ptr} {s s0 s1 : SvmState}
    (hv : SpanValid data size) (fit : (0 : UInt64).toNat + 4 ≤ size.toNat)
    (hdiv : (size >>> 3).toNat * 8 = size.toNat)
    (hzero : zeroWordsRun data (size >>> 3) s = .ok () s0)
    (hmagic : PortfolioHeader.set_magic data MAGIC_CLOSED s0 = .ok () s1) :
    MemStackOr s s1 (inSpan data size) ∧ s1.readU32 data = MAGIC_CLOSED ∧
    (∀ x : UInt64, inSpan data size x → data.toNat + 4 ≤ x.toNat → s1.mem x = 0) := by
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have h0 : (0 : UInt64).toNat = 0 := rfl
  have hv2 := hv.2
  have hDiv : (0 : UInt64).toNat + (size >>> 3).toNat * 8 ≤ size.toNat := by
    rw [h0, Nat.zero_add, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_mul_le_self _ 8
  have hnw4 : (data + 0).toNat + 4 ≤ 2 ^ 64 := by
    rw [u64_add_0]
    omega
  have hs1 : s1 = s0.writeU32 (data + 0) MAGIC_CLOSED := (storeU32_ok_iff ..).mp hmagic
  have f0 := zeroWords_memStackOr_span hv hDiv hzero
  have f1 : MemStackOr s0 s1 (inSpan data size) := hs1 ▸ (memStackOr_writeU32 MAGIC_CLOSED hnw4).weaken
    fun x hx => by
      unfold inSpan at hx ⊢
      rw [u64_add_0] at hx
      omega
  have hZ := (CPI.zeroWords_exact data 0 (size >>> 3) s s0 (by omega) hzero).2.1
  refine ⟨f0.trans_same f1, hs1 ▸ by simpa only [u64_add_0] using readU32_writeU32_same s0 (data + 0) MAGIC_CLOSED,
    fun x hx hx4 => ?_⟩
  rw [hs1, mem_writeU32_outside _ _ _ _ hnw4 (by
    intro hin
    unfold inSpan at hin
    rw [u64_add_0] at hin
    omega)]
  exact hZ x (by omega) (by
    rw [h0, hdiv]
    exact hx.2)

private theorem close_two_lams_post {data size lamD lamA vD vA : Ptr} {s s1 t2 t : SvmState}
    (hv : SpanValid data size) (fit : (0 : UInt64).toNat + 4 ≤ size.toNat)
    (hpre : MemStackOr s s1 (inSpan data size) ∧ s1.readU32 data = MAGIC_CLOSED ∧
      (∀ x : UInt64, inSpan data size x → data.toNat + 4 ≤ x.toNat → s1.mem x = 0))
    (hnwD : lamD.toNat + 8 ≤ 2 ^ 64) (hnwA : lamA.toNat + 8 ≤ 2 ^ 64)
    (hdD : ∀ x : UInt64, inSpan data size x → ¬ inSpan lamD 8 x)
    (hdA : ∀ x : UInt64, inSpan data size x → ¬ inSpan lamA 8 x)
    (ht2 : t2 = s1.writeU64 lamD vD) (ht : t = t2.writeU64 lamA vA) :
    MemStackOr s t (fun x => inSpan data size x ∨ inSpan lamD 8 x ∨ inSpan lamA 8 x) ∧
    t.readU32 data = MAGIC_CLOSED ∧
    (∀ x : UInt64, inSpan data size x → data.toNat + 4 ≤ x.toNat → t.mem x = 0) := by
  have hlam : MemStackOr s1 t (fun x => inSpan lamD 8 x ∨ inSpan lamA 8 x) :=
    (ht2 ▸ memStackOr_writeU64 vD hnwD).trans_union (ht ▸ memStackOr_writeU64 vA hnwA)
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have hdisj4 : ∀ x : UInt64, inSpan (data + 0) 4 x → ¬ (inSpan lamD 8 x ∨ inSpan lamA 8 x) := by
    intro x hx hw
    rw [u64_add_0] at hx
    have hx' : inSpan data size x := by
      unfold inSpan at hx ⊢
      omega
    exact hw.elim (hdD x hx') (hdA x hx')
  have hmag : t.readU32 data = MAGIC_CLOSED := by
    have h := hlam.readU32_outside hv fit hdisj4
    rw [u64_add_0] at h
    exact h.trans hpre.2.1
  have hzero : ∀ x : UInt64, inSpan data size x → data.toNat + 4 ≤ x.toNat → t.mem x = 0 := by
    intro x hx hx4
    rw [← hlam.accMemUnchanged hv (fun x hx hw => hw.elim (hdD x hx) (hdA x hx)) x hx]
    exact hpre.2.2 x hx hx4
  exact ⟨hpre.1.trans_union hlam, hmag, hzero⟩

private theorem bundle_slot_span {c metas sg ix p k} (b : TxSlotBundle c metas sg ix p k)
    {n : Fin k} (nd : b.nonDup n = true) : SpanValid (b.slotPtr n.val) 88 :=
  FrameAuto.slot_spanValid
    (FrameAuto.slot_base_span (by simp [FrameAuto.slotSize, ABI.maxPermittedDataIncrease])) nd

private theorem bundle_lam_disj_data {c metas sg ix p k} (b : TxSlotBundle c metas sg ix p k)
    {i j : Fin k} (ni : b.nonDup i = true) (nj : b.nonDup j = true) (hne : i ≠ j)
    {size : UInt64} (hsize : size.toNat ≤ (b.acct i).data.size) :
    (∀ x : UInt64, inSpan (b.dataPtr i.val) size x →
      ¬ inSpan (b.slotPtr j.val + ABI.accLamportsOffset) 8 x) ∧
    (∀ x : UInt64, inSpan (b.dataPtr i.val) size x →
      ¬ inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8 x) := by
  have hlam {n : Fin k} (nd : b.nonDup n = true) :
      (b.slotPtr n.val + ABI.accLamportsOffset).toNat = (b.slotPtr n.val).toNat + 72 := by
    have h := ((bundle_slot_span b nd).field_noWrap
      (show ABI.accLamportsOffset.toNat + 8 ≤ (88 : UInt64).toNat by decide)).1
    have he : ABI.accLamportsOffset.toNat = 72 := rfl
    rw [he] at h
    exact h
  have hiInfo := b.slot_info ni
  have hdataI : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 :=
    dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  have hlenI : (UInt64.ofNat (b.acct i).data.size + ABI.maxPermittedDataIncrease).toNat =
      (b.acct i).data.size + 10240 := by
    have hM : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    rw [u64_add_toNat_noWrap (by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hM]
      omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hM]
  have hdisjJ := (b.disj_hdr (i := j) (j := i) (fun h => hne h.symm) nj ni).2
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  refine ⟨fun x hx hjx => ?_, fun x hx hix => ?_⟩
  · unfold spansDisjoint at hdisjJ
    rw [h88, hlenI] at hdisjJ
    unfold inSpan at hx hjx
    rw [hlam nj, h8] at hjx
    rcases hdisjJ with h | h
    · omega
    · omega
  · unfold inSpan at hx hix
    rw [hlam ni, h8] at hix
    omega

/-- Tail of op 19 with the zeroed-portfolio bytes exposed (`closeTail` plus
the fact that every byte past the magic word is zero after the close). -/
theorem closeTailGuard {c metas sg ix p k} (b : TxSlotBundle c metas sg ix p k) {i j : Fin k}
    (ni : b.nonDup i = true) (nj : b.nonDup j = true) (hne : i ≠ j)
    (wi : metaIsWritable metas (b.key i) = true)
    (wj : metaIsWritable metas (b.key j) = true) {size : UInt64}
    (sz : b.sPre.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = size)
    (hsize : size.toNat ≤ (b.acct i).data.size) (fit : (0 : UInt64).toNat + 4 ≤ size.toNat)
    (hdiv : (size >>> 3).toNat * 8 = size.toNat) {t : SvmState}
    {destKey : Pubkey} (hkj : b.key j = destKey) (run : closeProgram b i j size b.sPre = .ok () t) :
    (∃ src dst, (commitTx c metas sg t).accts (b.key i) = some src ∧
      (commitTx c metas sg t).accts destKey = some dst ∧ src.lamports = 0 ∧
      dst.lamports.toNat = (c.acctOrEmpty (b.key i)).lamports.toNat +
        (c.acctOrEmpty destKey).lamports.toNat) ∧
    MemStackOr b.sPre t (fun x => inSpan (b.dataPtr i.val) size x ∨
      inSpan (b.slotPtr j.val + ABI.accLamportsOffset) 8 x ∨
      inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8 x) ∧
    t.readU32 (b.dataPtr i.val) = MAGIC_CLOSED ∧
    ∀ x : UInt64, inSpan (b.dataPtr i.val) size x →
      (b.dataPtr i.val).toNat + 4 ≤ x.toNat → t.mem x = 0 := by
  have hlam := (closeTail b ni nj hne wi wj sz hsize fit hkj run).1
  have hv := b.slot_dataSpanValid_of_eq ni sz
  have ⟨hnotLamJ, hnotLamI⟩ := bundle_lam_disj_data b ni nj hne hsize
  obtain ⟨⟨⟩, s0, hzero, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, s1, hmagic, run⟩ := (bind_ok_iff ..).mp run
  have hpre := zero_and_magic_post hv fit hdiv hzero hmagic
  svm_symexec run
  have hpost := close_two_lams_post hv fit hpre
    ((bundle_slot_span b nj).field_noWrap (by decide)).2.1
    ((bundle_slot_span b ni).field_noWrap (by decide)).2.1
    hnotLamJ hnotLamI hs1₁ hs1₂
  exact ⟨hlam, hpost⟩

/-- Exact write footprint of the op 19 tail program `closeProgram`: only the
portfolio data span and the two lamport spans are ever written. -/
theorem closeProgram_writesWithin {c metas sg ix p k} (b : TxSlotBundle c metas sg ix p k)
    {i j : Fin k} (ni : b.nonDup i = true) (nj : b.nonDup j = true)
    {size : UInt64} (sz : b.sPre.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = size)
    (hsize : size.toNat ≤ (b.acct i).data.size) (fit : (0 : UInt64).toNat + 4 ≤ size.toNat) :
    WritesWithin (fun x => inSpan (b.dataPtr i.val) size x ∨
      inSpan (b.slotPtr j.val + ABI.accLamportsOffset) 8 x ∨
      inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8 x) (closeProgram b i j size) := by
  have hv := b.slot_dataSpanValid_of_eq ni sz
  have hlamNW {n : Fin k} (nd : b.nonDup n = true) :
      (b.slotPtr n.val + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 :=
    ((bundle_slot_span b nd).field_noWrap (by decide)).2.1
  have hdivle : (size >>> 3).toNat * 8 ≤ size.toNat := by
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_mul_le_self _ 8
  have hz : WritesWithin (fun x => inSpan (b.dataPtr i.val) size x ∨
        inSpan (b.slotPtr j.val + ABI.accLamportsOffset) 8 x ∨
        inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8 x)
      (zeroWordsRun (b.dataPtr i.val) (size >>> 3)) :=
    (WritesWithin.zeroWords (b.dataPtr i.val) 0 (size >>> 3)
      (by
        rw [u64_add_0]
        have hv2 := hv.2
        omega)
      (by
        have hv2 := hv.2
        have h0 : (0 : UInt64).toNat = 0 := rfl
        omega)).weaken fun x hx => Or.inl (by
      unfold inSpanNat at hx
      unfold inSpan
      rw [u64_add_0] at hx
      omega)
  have hiInfo := b.slot_info ni
  have hdataI : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 :=
    dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  have hszHdr : PortfolioHeader.size.toNat = 144 := rfl
  have hM : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hm : WritesWithin (fun x => inSpan (b.dataPtr i.val) size x ∨
        inSpan (b.slotPtr j.val + ABI.accLamportsOffset) 8 x ∨
        inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8 x)
      (PortfolioHeader.set_magic (b.dataPtr i.val) MAGIC_CLOSED) :=
    (PortfolioHeader.set_magic_writesWithin_field (b.dataPtr i.val)
      MAGIC_CLOSED ⟨hv.1, by omega⟩).weaken fun x hx => Or.inl (by
        unfold inSpan at hx ⊢
        rw [show (b.dataPtr i.val + PortfolioHeader.magicOff).toNat = (b.dataPtr i.val).toNat from by
          rw [show PortfolioHeader.magicOff = 0 from rfl, u64_add_0]] at hx
        have h4 : (4 : UInt64).toNat = 4 := rfl
        omega)
  unfold closeProgram
  refine WritesWithin.bind hz fun _ => WritesWithin.bind hm fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.lamports _)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.lamports _)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.checkedAdd64 _ _)) fun sum =>
    WritesWithin.bind ((WritesWithin.setLamports _ sum (hlamNW nj)).weaken fun _ hx => Or.inr (Or.inl hx))
      fun _ => (WritesWithin.setLamports _ 0 (hlamNW ni)).weaken fun _ hx => Or.inr (Or.inr hx)

private theorem closeAccount_effect_guards {c metas signers ix p t}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : handleCloseAccount ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Percolator.Core.SimpleOps.CloseAccountAccs.Bundle c metas signers ix p,
      b.authorityKey ∈ signers ∧ b.accKey ≠ b.destKey ∧
      (let old := c.acctOrEmpty b.accKey
       ((PortfolioHeader.readBytes old.data).magic = MAGIC_PORTFOLIO ∧
        (PortfolioHeader.readBytes old.data).owner = b.authorityKey ∧
        (PortfolioHeader.readBytes old.data).capital = 0 ∧
        (PortfolioHeader.readBytes old.data).totalLockedMm = 0 ∧
        (PortfolioHeader.readBytes old.data).totalMm = 0 ∧
        (PortfolioHeader.readBytes old.data).totalIm = 0 ∧
        activeLegCount b.tx.sPre (b.tx.dataPtr 0) = 0 ∧
        legFlatAll b.tx.sPre (b.tx.dataPtr 0)) ∨
       ((Market.readBytes old.data).magic = MAGIC_MARKET ∧
        (Market.readBytes old.data).status = STATUS_RESOLVED)) ∧
      metaIsWritable metas b.accKey = true ∧ metaIsWritable metas (b.tx.key b.destCanon) = true ∧
      (b.tx.acct 0).owner = p ∧ ∃ size, (size = PflOff.size ∨ size = Market.size) ∧
        b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset) = size ∧
        size.toNat ≤ (b.tx.acct 0).data.size ∧
        closeProgram b.tx 0 b.destCanon size b.tx.sPre = .ok () t := by
  obtain ⟨⟨_, _, _, _, _⟩, _, unpack, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl, rfl⟩ :=
    Percolator.Core.SimpleOps.CloseAccountAccs.unpack_sound bounds unpack
  dsimp only at run
  have ⟨ni, na, nj⟩ := (⟨b.acc_nonDup, b.authority_nonDup, b.dest_canon_nonDup⟩ : _ ∧ _ ∧ _)
  iterate 3 svm_peel_step run
  obtain ⟨⟨⟩, _, ⟨hNe, rfl⟩, run⟩ := via run (requireKeyNe_ok_iff _ _ _ _ _).mp
  obtain ⟨ownerKey, run⟩ := bind_requireKeyEq_ok run
  svm_peel_all run
  have distinct : b.accKey ≠ b.destKey := fun h => hNe ((b.tx.lift_read_keyPtr ni).trans
    (h.trans (b.dest_canon_key.symm.trans (b.tx.lift_read_keyPtr nj).symm)))
  have hle : (b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset)).toNat ≤
      (b.tx.acct ⟨0, by decide⟩).data.size :=
    (b.tx.slot_info ni).2.2.2.2.2.2.1 ▸ Nat.mod_le _ _
  have info := ConstructiveChainAuto.slotFacts b.tx (k := 0) (by decide) ni
  refine ⟨b, (b.tx.slot_info na).2.2.2.2.2.2.2.1.mp ‹_›, distinct, ?_⟩
  split at run
  · rename_i isPfl
    svm_peel_step run
    have sz : b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset) = PflOff.size := ‹_›
    obtain ⟨⟨⟩, _, ⟨owner, rfl⟩, run⟩ := via run
      (Percolator.PortfolioHeader.require_owner_ok_iff _ _ _ _ _).mp
    svm_peel_all run
    obtain ⟨⟨⟨hCap, hLock⟩, hMm⟩, hIm⟩ := hg
    obtain ⟨⟨⟩, _, fl, run⟩ := (bind_ok_iff ..).mp run
    have hflat := (Percolator.Core.Kernels.Specs.checkAllLegsFlatLoop_spec _ 0 _ _ fl).2
    rw [(Percolator.Core.Kernels.Specs.checkAllLegsFlatLoop_spec _ 0 _ _ fl).1] at run
    have rPfl := PortfolioHeader.readBytes_eq_read_pre b.tx ni (Nat.le_trans (by decide) (sz ▸ hle))
    have hFlatAll : legFlatAll b.tx.sPre (b.tx.dataPtr 0) :=
      fun j hj => hflat j (Nat.zero_le _) hj
    refine ⟨Or.inl ⟨(congrArg PortfolioHeader.magic rPfl).trans (beq_iff_eq.mp isPfl),
      (congrArg PortfolioHeader.owner rPfl).trans
        (owner.trans (b.tx.lift_read_keyPtr (i := ⟨1, by decide⟩) na)),
      (congrArg PortfolioHeader.capital rPfl).trans hCap,
      (congrArg PortfolioHeader.totalLockedMm rPfl).trans hLock,
      (congrArg PortfolioHeader.totalMm rPfl).trans hMm,
      (congrArg PortfolioHeader.totalIm rPfl).trans hIm,
      activeLegCount_eq_zero hFlatAll, hFlatAll⟩,
      info.writable.mp ‹_›, (b.tx.slot_info nj).2.2.2.2.2.2.2.2.1.mp ‹_›,
      info.owner.symm.trans (ownerKey.trans b.tx.lift_progId), _, .inl rfl, sz, sz ▸ hle,
      bind_pure_ok run⟩
  · split at run
    · rename_i isMkt
      obtain ⟨szEq, run⟩ := Verify.bind_require_ok run
      have sz : b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset) = Market.size :=
        beq_iff_eq.mp szEq
      obtain ⟨stRes, run⟩ := Verify.bind_require_ok run
      svm_peel_all run
      obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp
        (‹_› : (Pure.pure (Market.size >>> 3) : SolanaM UInt64) b.tx.sPre = _)
      have rMkt := Market.readBytes_eq_read_pre b.tx ni (Nat.le_trans (by decide) (sz ▸ hle))
      exact ⟨Or.inr ⟨(congrArg Market.magic rMkt).trans (beq_iff_eq.mp isMkt),
        (congrArg Market.status rMkt).trans (beq_iff_eq.mp stRes)⟩,
        info.writable.mp ‹_›, (b.tx.slot_info nj).2.2.2.2.2.2.2.2.1.mp ‹_›,
        info.owner.symm.trans (ownerKey.trans b.tx.lift_progId), _, .inr rfl, sz, sz ▸ hle, run⟩
    · cases run

/-- Op 19 on a portfolio state enforces the flat zero guard, zeroes and closes
the portfolio, and credits the destination with the exact rent sum. -/
theorem handleCloseAccount_guard_spec {c metas signers ix p t}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : handleCloseAccount ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Percolator.Core.SimpleOps.CloseAccountAccs.Bundle c metas signers ix p,
      b.authorityKey ∈ signers ∧ b.accKey ≠ b.destKey ∧
      (∃ src dst, (commitTx c metas signers t).accts b.accKey = some src ∧
        (commitTx c metas signers t).accts b.destKey = some dst ∧ src.lamports = 0 ∧
        dst.lamports.toNat = (c.acctOrEmpty b.accKey).lamports.toNat +
          (c.acctOrEmpty b.destKey).lamports.toNat) ∧
      (let old := c.acctOrEmpty b.accKey
       ((PortfolioHeader.readBytes old.data).magic = MAGIC_PORTFOLIO ∧
        (PortfolioHeader.readBytes old.data).owner = b.authorityKey ∧
        (PortfolioHeader.readBytes old.data).capital = 0 ∧
        (PortfolioHeader.readBytes old.data).totalLockedMm = 0 ∧
        (PortfolioHeader.readBytes old.data).totalMm = 0 ∧
        (PortfolioHeader.readBytes old.data).totalIm = 0 ∧
        activeLegCount b.tx.sPre (b.tx.dataPtr 0) = 0 ∧
        legFlatAll b.tx.sPre (b.tx.dataPtr 0)) ∨
       ((Market.readBytes old.data).magic = MAGIC_MARKET ∧
        (Market.readBytes old.data).status = STATUS_RESOLVED)) ∧
      ∃ size, (size = PflOff.size ∨ size = Market.size) ∧
        b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset) = size ∧
        size.toNat ≤ (b.tx.acct 0).data.size ∧
        metaIsWritable metas b.accKey = true ∧ metaIsWritable metas b.destKey = true ∧
        (b.tx.acct 0).owner = p ∧
        WritesWithin (fun x => inSpan (b.tx.dataPtr 0) size x ∨
          inSpan (b.tx.slotPtr b.destCanon.val + ABI.accLamportsOffset) 8 x ∨
          inSpan (b.tx.slotPtr 0 + ABI.accLamportsOffset) 8 x)
          (closeProgram b.tx 0 b.destCanon size) ∧
        MemStackOr b.tx.sPre t (fun x => inSpan (b.tx.dataPtr 0) size x ∨
          inSpan (b.tx.slotPtr b.destCanon.val + ABI.accLamportsOffset) 8 x ∨
          inSpan (b.tx.slotPtr 0 + ABI.accLamportsOffset) 8 x) ∧
        t.readU32 (b.tx.dataPtr 0) = MAGIC_CLOSED ∧
        ∀ x : UInt64, inSpan (b.tx.dataPtr 0) size x →
          (b.tx.dataPtr 0).toNat + 4 ≤ x.toNat → t.mem x = 0 := by
  obtain ⟨b, sig, ne, guards, wi, wj, own, sz, kind, len, fits, tail⟩ :=
    closeAccount_effect_guards bounds run
  have distinct : (0 : Fin 3) ≠ b.destCanon :=
    fun eq => ne ((congrArg b.tx.key eq).trans b.dest_canon_key)
  obtain ⟨lam, frameT, magicT, zeroT⟩ := closeTailGuard b.tx b.acc_nonDup
    b.dest_canon_nonDup distinct wi wj len fits
    (kind.elim (· ▸ by decide) (· ▸ by decide))
    (kind.elim (· ▸ by decide) (· ▸ by decide)) b.dest_canon_key tail
  have wjDest : metaIsWritable metas b.destKey = true := by
    have h := wj
    rw [b.dest_canon_key] at h
    exact h
  have hww : WritesWithin (fun x => inSpan (b.tx.dataPtr 0) sz x ∨
        inSpan (b.tx.slotPtr b.destCanon.val + ABI.accLamportsOffset) 8 x ∨
        inSpan (b.tx.slotPtr 0 + ABI.accLamportsOffset) 8 x)
      (closeProgram b.tx 0 b.destCanon sz) :=
    closeProgram_writesWithin b.tx b.acc_nonDup b.dest_canon_nonDup len fits
      (kind.elim (· ▸ by decide) (· ▸ by decide))
  exact ⟨b, sig, ne, lam, guards, sz, kind, len, fits, wi, wjDest, own, hww, frameT,
    magicT, zeroT⟩

/-- Every read the op 19 portfolio branch performs, in header form. -/
structure CloseHdr (s : SvmState) (input : Ptr) (acc authority dest : AccountView) (progId : Ptr)
    (ix : LeanSVM.ByteSlice) :
    Prop where
  parse3ok : Input.parse3 input s = .ok (acc, authority, dest, ix, progId) s
  ndAcc : s.mem acc = ABI.nonDupMarker
  ndAuth : s.mem authority = ABI.nonDupMarker
  ndDest : s.mem dest = ABI.nonDupMarker
  signer : s.readU8 (authority + ABI.accIsSignerOffset) ≠ 0
  wAcc : s.readU8 (acc + ABI.accIsWritableOffset) ≠ 0
  wDest : s.readU8 (dest + ABI.accIsWritableOffset) ≠ 0
  keyNe : readPubkey s (acc + ABI.accKeyOffset) ≠ readPubkey s (dest + ABI.accKeyOffset)
  ownerEq : readPubkey s (acc + ABI.accOwnerOffset) = readPubkey s progId
  dlen : s.readU64 (acc + ABI.accDataLenOffset) = PflOff.size
  magic : s.readU32 (acc.dataPtr + PortfolioHeader.magicOff) = MAGIC_PORTFOLIO
  owner : readPubkey s (acc.dataPtr + PortfolioHeader.ownerOff) =
    readPubkey s (authority + ABI.accKeyOffset)
  cap : s.readU64 (acc.dataPtr + PortfolioHeader.capitalOff) = 0
  lock : s.readU64 (acc.dataPtr + PortfolioHeader.totalLockedMmOff) = 0
  mm : s.readU64 (acc.dataPtr + PortfolioHeader.totalMmOff) = 0
  im : s.readU64 (acc.dataPtr + PortfolioHeader.totalImOff) = 0
  flat : legFlatAll s acc.dataPtr
  noOverflow : (s.readU64 (dest + ABI.accLamportsOffset)).toNat +
    (s.readU64 (acc + ABI.accLamportsOffset)).toNat < 2 ^ 64

/-- Header facts for op 19 when the destination is the portfolio owner
reclaiming rent to their own wallet. The raw third cursor `destStub` then
carries duplicate marker `1` (pointing at canonical writable signer authority
slot 1), so `CloseAccountAccs.unpack` resolves `dest` to `authority`. -/
structure CloseOwnerHdr (s : SvmState) (input : Ptr) (acc authority destStub : AccountView)
    (progId : Ptr) (ix : LeanSVM.ByteSlice) :
    Prop where
  parse3ok : Input.parse3 input s = .ok (acc, authority, destStub, ix, progId) s
  ndAcc : s.mem acc = ABI.nonDupMarker
  ndAuth : s.mem authority = ABI.nonDupMarker
  dupDest : s.mem destStub = UInt8.ofNat 1
  signer : s.readU8 (authority + ABI.accIsSignerOffset) ≠ 0
  wAcc : s.readU8 (acc + ABI.accIsWritableOffset) ≠ 0
  wAuth : s.readU8 (authority + ABI.accIsWritableOffset) ≠ 0
  keyNe : readPubkey s (acc + ABI.accKeyOffset) ≠ readPubkey s (authority + ABI.accKeyOffset)
  ownerEq : readPubkey s (acc + ABI.accOwnerOffset) = readPubkey s progId
  dlen : s.readU64 (acc + ABI.accDataLenOffset) = PflOff.size
  magic : s.readU32 (acc.dataPtr + PortfolioHeader.magicOff) = MAGIC_PORTFOLIO
  owner : readPubkey s (acc.dataPtr + PortfolioHeader.ownerOff) =
    readPubkey s (authority + ABI.accKeyOffset)
  cap : s.readU64 (acc.dataPtr + PortfolioHeader.capitalOff) = 0
  lock : s.readU64 (acc.dataPtr + PortfolioHeader.totalLockedMmOff) = 0
  mm : s.readU64 (acc.dataPtr + PortfolioHeader.totalMmOff) = 0
  im : s.readU64 (acc.dataPtr + PortfolioHeader.totalImOff) = 0
  flat : legFlatAll s acc.dataPtr
  noOverflow : (s.readU64 (authority + ABI.accLamportsOffset)).toNat +
    (s.readU64 (acc + ABI.accLamportsOffset)).toNat < 2 ^ 64

/-- Span validity and disjointness the op 19 writes need. -/
structure CloseLay (acc dest : AccountView) : Prop where
  dataSpan : SpanValid acc.dataPtr PflOff.size
  accSpan : SpanValid acc 88
  destSpan : SpanValid dest 88
  disjAccLam : spansDisjoint (acc + ABI.accLamportsOffset) 8 acc.dataPtr PflOff.size
  disjDestLam : spansDisjoint (dest + ABI.accLamportsOffset) 8 acc.dataPtr PflOff.size
  disjLams : spansDisjoint (acc + ABI.accLamportsOffset) 8 (dest + ABI.accLamportsOffset) 8

/-- Postconditions of a successful op 19 close of an emptied flat portfolio. -/
def ClosePost (s u : SvmState) (acc dest : AccountView) : Prop :=
  MemStackOr s u (fun x => inSpan acc.dataPtr PflOff.size x ∨
    inSpan (dest + ABI.accLamportsOffset) 8 x ∨ inSpan (acc + ABI.accLamportsOffset) 8 x) ∧
  u.readU32 acc.dataPtr = MAGIC_CLOSED ∧
  (∀ x : UInt64, inSpan acc.dataPtr PflOff.size x → acc.dataPtr.toNat + 4 ≤ x.toNat →
    u.mem x = 0) ∧
  u.readU64 (dest + ABI.accLamportsOffset) =
    s.readU64 (dest + ABI.accLamportsOffset) + s.readU64 (acc + ABI.accLamportsOffset) ∧
  u.readU64 (acc + ABI.accLamportsOffset) = 0 ∧
  u.readU64 (acc.dataPtr + PortfolioHeader.capitalOff) = 0 ∧
  u.readU64 (acc.dataPtr + PortfolioHeader.totalLockedMmOff) = 0 ∧
  u.readU64 (acc.dataPtr + PortfolioHeader.totalMmOff) = 0 ∧
  u.readU64 (acc.dataPtr + PortfolioHeader.totalImOff) = 0 ∧
  legFlatAll u acc.dataPtr

theorem legFlatAll_of_span_zero {u : SvmState} {p : Ptr} (hv : SpanValid p PflOff.size)
    (hz : ∀ x : UInt64, inSpan p PflOff.size x → p.toNat + 4 ≤ x.toNat → u.mem x = 0) :
    legFlatAll u p := by
  have hsz : PflOff.size.toNat = 976 := rfl
  have hv2 := hv.2
  refine legFlatAll_of_mem_zero hv2 hz fun j hj => ?_
  have hleg := legPtrAt_toNat hv2 hj
  have h1n : (1 : UInt64).toNat = 1 := rfl
  have hb : (legPtrAt p j).toNat + (1 : UInt64).toNat < 2 ^ 64 := by omega
  refine ⟨?_, ?_, by omega⟩
  · unfold inSpan
    omega
  · unfold inSpan
    rw [u64_add_toNat_noWrap hb, h1n, hleg]
    omega


theorem readU64_zero_of_off {u : SvmState} {p : Ptr} (hv : SpanValid p PflOff.size)
    (hz : ∀ x : UInt64, inSpan p PflOff.size x → p.toNat + 4 ≤ x.toNat → u.mem x = 0)
    {off : UInt64} (hfit : off.toNat + 8 ≤ PflOff.size.toNat) (h4 : 4 ≤ off.toNat) :
    u.readU64 (p + off) = 0 := by
  have hf := hv.field_noWrap hfit
  have e8n : (8 : UInt64).toNat = 8 := rfl
  have hv8 : SpanValid (p + off) 8 := hv.subspan hfit
  have h := readU64_zero_of_span hv8 (show (0 : UInt64).toNat + 8 ≤ (8 : UInt64).toNat by decide)
    (fun x hx => hz x (by
      unfold inSpan at hx ⊢
      rw [hf.1] at hx
      omega) (by
      unfold inSpan at hx
      rw [hf.1] at hx
      omega))
  simpa only [u64_add_0] using h

/-- The write tail of op 19 after every guard has passed. -/
def closeTailProg (acc dest : AccountView) : SolanaM Unit := do
  zeroWordsRun acc.dataPtr (PflOff.size >>> 3)
  PortfolioHeader.set_magic acc.dataPtr MAGIC_CLOSED
  let accLam ← acc.lamports
  let destLam ← dest.lamports
  dest.setLamports (← checkedAdd64 destLam accLam)
  acc.setLamports 0

private theorem lay_lam_disj_data {acc p : AccountView} (hacc : SpanValid acc 88)
    (hp : SpanValid p 88)
    (hdisj : spansDisjoint (p + ABI.accLamportsOffset) 8 acc.dataPtr PflOff.size) :
    ∀ x : UInt64, inSpan acc.dataPtr PflOff.size x → ¬ inSpan (p + ABI.accLamportsOffset) 8 x := by
  intro x hx hw
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have eSz : PflOff.size.toNat = 976 := rfl
  have e88 : (88 : UInt64).toNat = 88 := rfl
  have eLam : ABI.accLamportsOffset.toNat = 72 := rfl
  have eData : ABI.accDataOffset.toNat = 88 := rfl
  have hacc2 := hacc.2
  have e1 := (hp.field_noWrap (by decide : ABI.accLamportsOffset.toNat + 8 ≤ 88)).1
  have ed := FrameAuto.dataPtr_noWrap (a := acc) (by omega)
  unfold inSpan at hx hw
  rw [e1, e8, eLam] at hw
  rw [eSz] at hx
  rcases hdisj with h | h
  · omega
  · omega

theorem closeTail_exists (acc dest : AccountView) (s : SvmState) (lay : CloseLay acc dest)
    (hno : (s.readU64 (dest + ABI.accLamportsOffset)).toNat +
      (s.readU64 (acc + ABI.accLamportsOffset)).toNat < 2 ^ 64) :
    ∃ u, closeTailProg acc dest s = .ok () u ∧ ClosePost s u acc dest := by
  have hsz : PflOff.size.toNat = 976 := rfl
  have hdat := lay.dataSpan
  have hacc := lay.accSpan
  have hde := lay.destSpan
  have hdat2 := hdat.2
  have hfit : ABI.accLamportsOffset.toNat + 8 ≤ 88 := by decide
  have hnwAcc := (hacc.field_noWrap hfit).2.1
  have hnwDest := (hde.field_noWrap hfit).2.1
  have hnwData4 : (acc.dataPtr + PortfolioHeader.magicOff).toNat + 4 ≤ 2 ^ 64 :=
    (hdat.field_noWrap (by decide)).2.1
  have hnotAcc := lay_lam_disj_data hacc hacc lay.disjAccLam
  have hnotDest := lay_lam_disj_data hacc hde lay.disjDestLam
  have h0n : (0 : UInt64).toNat = 0 := rfl
  have h3n : (PflOff.size >>> 3).toNat = 122 := rfl
  obtain ⟨⟨⟩, t1, c1, _⟩ := fwd_zeroWords acc.dataPtr 0 (PflOff.size >>> 3) s (by omega)
  have c2 := fwd_storeU32 acc.dataPtr PortfolioHeader.magicOff MAGIC_CLOSED t1 hnwData4
  let t2 := t1.writeU32 (acc.dataPtr + PortfolioHeader.magicOff) MAGIC_CLOSED
  have hpre := zero_and_magic_post hdat (by decide) (by decide) c1.run c2.run
  have eAcc : t2.readU64 (acc + ABI.accLamportsOffset) = s.readU64 (acc + ABI.accLamportsOffset) :=
    hpre.1.readU64_disjoint (hacc.subspan hfit) fun x hx hw => hnotAcc x hw hx
  have eDest : t2.readU64 (dest + ABI.accLamportsOffset) =
      s.readU64 (dest + ABI.accLamportsOffset) :=
    hpre.1.readU64_disjoint (hde.subspan hfit) fun x hx hw => hnotDest x hw hx
  unfold closeTailProg
  refine seq_u (Q := fun t => t = t1) ⟨t1, c1.run, rfl⟩ fun _ ht1 => ?_
  subst ht1
  refine seq_u (Q := fun t => t = t2) ⟨t2, c2.run, rfl⟩ fun _ ht2 => ?_
  subst ht2
  refine seq_ld rfl ?_
  rw [eAcc]
  refine seq_ld rfl ?_
  rw [eDest]
  refine seq_add hno ?_
  let vD := s.readU64 (dest + ABI.accLamportsOffset) + s.readU64 (acc + ABI.accLamportsOffset)
  have c3 := fwd_rawStoreU64 (dest + ABI.accLamportsOffset) vD t2 hnwDest
  let t3 := t2.writeU64 (dest + ABI.accLamportsOffset) vD
  have c4 := fwd_rawStoreU64 (acc + ABI.accLamportsOffset) 0 t3 hnwAcc
  let t4 := t3.writeU64 (acc + ABI.accLamportsOffset) 0
  have hpost := close_two_lams_post hdat (by decide) hpre hnwDest hnwAcc hnotDest hnotAcc
    (s1 := t2) (t2 := t3) (t := t4) rfl rfl
  have hd4 : t4.readU64 (dest + ABI.accLamportsOffset) = vD :=
    (readU64_writeU64_disjoint_span t3 _ _ 0 hnwAcc hnwDest lay.disjLams).trans
      (SvmState.readU64_writeU64_same _ _ _)
  exact ⟨t4, (bind_ok_iff ..).mpr ⟨(), t3, c3.run, c4.run⟩,
    hpost.1, hpost.2.1, hpost.2.2, hd4, SvmState.readU64_writeU64_same _ _ _,
    readU64_zero_of_off hdat hpost.2.2 (by decide) (by decide),
    readU64_zero_of_off hdat hpost.2.2 (by decide) (by decide),
    readU64_zero_of_off hdat hpost.2.2 (by decide) (by decide),
    readU64_zero_of_off hdat hpost.2.2 (by decide) (by decide),
    legFlatAll_of_span_zero hdat hpost.2.2⟩

private theorem unpack_close_ok {input progId : Ptr} {acc authority destStub dest : AccountView}
    {ix : LeanSVM.ByteSlice} {s : SvmState}
    (hp : Input.parse3 input s = .ok (acc, authority, destStub, ix, progId) s)
    (ndA : s.mem acc = ABI.nonDupMarker) (ndAu : s.mem authority = ABI.nonDupMarker)
    (hres : destStub.resolveDup (UInt8.ofNat 1) authority PErr.aliasedAccounts s = .ok dest s) :
    CloseAccountAccs.unpack input s = .ok (acc, authority, dest, ix, progId) s := by
  unfold CloseAccountAccs.unpack
  refine (bind_ok_iff ..).mpr ⟨(acc, authority, destStub, ix, progId), s, hp, ?_⟩
  show (do
    acc.requireNonDup PErr.aliasedAccounts
    authority.requireNonDup PErr.aliasedAccounts
    let a2 ← destStub.resolveDup (UInt8.ofNat 1) authority PErr.aliasedAccounts
    pure (acc, authority, a2, ix, progId) : SolanaM _) s =
      .ok (acc, authority, dest, ix, progId) s
  refine (bind_ok_iff ..).mpr ⟨(), s, (AccountView.requireNonDup_ok_iff ..).mpr ⟨ndA, rfl⟩, ?_⟩
  refine (bind_ok_iff ..).mpr ⟨(), s, (AccountView.requireNonDup_ok_iff ..).mpr ⟨ndAu, rfl⟩, ?_⟩
  exact (bind_ok_iff ..).mpr ⟨dest, s, hres, rfl⟩

private theorem closeAccount_exists_core (input progId : Ptr) (acc authority dest : AccountView)
    (ix : LeanSVM.ByteSlice) (s : SvmState)
    (hunpack : CloseAccountAccs.unpack input s = .ok (acc, authority, dest, ix, progId) s)
    (signer : s.readU8 (authority + ABI.accIsSignerOffset) ≠ 0)
    (wAcc : s.readU8 (acc + ABI.accIsWritableOffset) ≠ 0)
    (wDest : s.readU8 (dest + ABI.accIsWritableOffset) ≠ 0)
    (keyNe : readPubkey s (acc + ABI.accKeyOffset) ≠ readPubkey s (dest + ABI.accKeyOffset))
    (ownerEq : readPubkey s (acc + ABI.accOwnerOffset) = readPubkey s progId)
    (dlen : s.readU64 (acc + ABI.accDataLenOffset) = PflOff.size)
    (magic : s.readU32 (acc.dataPtr + PortfolioHeader.magicOff) = MAGIC_PORTFOLIO)
    (owner : readPubkey s (acc.dataPtr + PortfolioHeader.ownerOff) =
      readPubkey s (authority + ABI.accKeyOffset))
    (cap : s.readU64 (acc.dataPtr + PortfolioHeader.capitalOff) = 0)
    (lock : s.readU64 (acc.dataPtr + PortfolioHeader.totalLockedMmOff) = 0)
    (mm : s.readU64 (acc.dataPtr + PortfolioHeader.totalMmOff) = 0)
    (im : s.readU64 (acc.dataPtr + PortfolioHeader.totalImOff) = 0)
    (flat : legFlatAll s acc.dataPtr) (lay : CloseLay acc dest)
    (noOverflow : (s.readU64 (dest + ABI.accLamportsOffset)).toNat +
      (s.readU64 (acc + ABI.accLamportsOffset)).toNat < 2 ^ 64) :
    ∃ u, handleCloseAccount input s = .ok () u ∧ ClosePost s u acc dest := by
  unfold handleCloseAccount
  refine seq (Q := fun r t => r = (acc, authority, dest, ix, progId) ∧ t = s)
    ⟨_, s, hunpack, rfl, rfl⟩ fun r t hr => ?_
  rw [hr.1, hr.2]
  refine seq_u (Q := fun t => t = s) ⟨s, (requireSigner_ok_iff ..).mpr ⟨signer, rfl⟩, rfl⟩ fun _ ht => ?_
  cases ht
  refine seq_u (Q := fun t => t = s) ⟨s, (requireWritable_ok_iff ..).mpr ⟨wAcc, rfl⟩, rfl⟩ fun _ ht => ?_
  cases ht
  refine seq_u (Q := fun t => t = s) ⟨s, (requireWritable_ok_iff ..).mpr ⟨wDest, rfl⟩, rfl⟩ fun _ ht => ?_
  cases ht
  refine seq_u (Q := fun t => t = s) ⟨s, (requireKeyNe_ok_iff ..).mpr ⟨keyNe, rfl⟩, rfl⟩ fun _ ht => ?_
  cases ht
  refine seq_u (Q := fun t => t = s) ⟨s, (requireKeyEq_ok_iff ..).mpr ⟨ownerEq, rfl⟩, rfl⟩ fun _ ht => ?_
  cases ht
  refine seq_ld rfl ?_
  refine seq_ld rfl ?_
  rw [dlen, magic]
  simp only [beq_self_eq_true, ↓reduceIte]
  refine seq_req rfl ?_
  refine seq_u (Q := fun t => t = s)
    ⟨s, (PortfolioHeader.require_owner_ok_iff ..).mpr ⟨owner, rfl⟩, rfl⟩ fun _ ht => ?_
  cases ht
  refine seq_ld rfl ?_
  refine seq_ld rfl ?_
  refine seq_ld rfl ?_
  refine seq_ld rfl ?_
  refine seq_req (by simp [cap, lock, mm, im]) ?_
  refine seq_u (Q := fun t => t = s)
    ⟨s, Percolator.Core.Kernels.Specs.checkAllLegsFlatLoop_succeeds _ _ _
      (fun j _ hj => flat j hj), rfl⟩ fun _ ht => ?_
  cases ht
  refine seq_ld rfl ?_
  exact closeTail_exists acc dest s lay noOverflow

/-- Constructive execution of `handleCloseAccount` on an emptied flat portfolio. -/
theorem handleCloseAccount_exists (input progId : Ptr) (acc authority dest : AccountView)
    (ix : LeanSVM.ByteSlice) (s : SvmState)
    (hdr : CloseHdr s input acc authority dest progId ix) (lay : CloseLay acc dest) :
    ∃ u, handleCloseAccount input s = .ok () u ∧ ClosePost s u acc dest :=
  closeAccount_exists_core input progId acc authority dest ix s
    (unpack_close_ok hdr.parse3ok hdr.ndAcc hdr.ndAuth
      ((AccountView.resolveDup_ok_iff ..).mpr ⟨rfl, Or.inl ⟨hdr.ndDest, rfl⟩⟩))
    hdr.signer hdr.wAcc hdr.wDest hdr.keyNe hdr.ownerEq hdr.dlen hdr.magic hdr.owner
    hdr.cap hdr.lock hdr.mm hdr.im hdr.flat lay hdr.noOverflow

/-- Constructive execution of `handleCloseAccount` when the owner reclaims rent
to their own wallet: the raw destination cursor is a duplicate stub with
marker `1`, so the unpacked (and credited) destination is the authority. -/
theorem handleCloseAccount_owner_exists (input progId : Ptr)
    (acc authority destStub : AccountView) (ix : LeanSVM.ByteSlice) (s : SvmState)
    (hdr : CloseOwnerHdr s input acc authority destStub progId ix)
    (lay : CloseLay acc authority) :
    ∃ u, handleCloseAccount input s = .ok () u ∧ ClosePost s u acc authority :=
  closeAccount_exists_core input progId acc authority authority ix s
    (unpack_close_ok hdr.parse3ok hdr.ndAcc hdr.ndAuth
      ((AccountView.resolveDup_ok_iff ..).mpr
        ⟨rfl, Or.inr ⟨hdr.dupDest ▸ by decide, hdr.dupDest, rfl⟩⟩))
    hdr.signer hdr.wAcc hdr.wAuth hdr.keyNe hdr.ownerEq hdr.dlen hdr.magic hdr.owner
    hdr.cap hdr.lock hdr.mm hdr.im hdr.flat lay hdr.noOverflow

/-- Op 19 dispatch succeeds on an emptied flat portfolio, crediting the destination. -/
theorem op19_closeAccount_dispatch_exists (input progId : Ptr) (acc authority dest : AccountView)
    (ix : LeanSVM.ByteSlice) (n : UInt64) (s : SvmState)
    (hdr : CloseHdr s input acc authority dest progId ix) (lay : CloseLay acc dest)
    (hparseIx : Input.parseIxOnly input s = .ok (n, acc, ix, progId) s)
    (hlen : 1 ≤ ix.len.toNat) (hop : s.readU8 ix.ptr = 19) :
    ∃ u, Core.dispatch input s = .ok () u ∧ ClosePost s u acc dest := by
  obtain ⟨u, hu, hp⟩ := handleCloseAccount_exists input progId acc authority dest ix s hdr lay
  refine ⟨u, ?_, hp⟩
  rw [Percolator.Verify.TypedChainComposition.dispatch_eq_route hparseIx hlen, hop]
  exact hu

/-- Op 19 dispatch succeeds on an emptied flat portfolio when the owner is the
recipient (duplicate marker `1` on the raw destination cursor), crediting the
owner authority directly. -/
theorem op19_closeAccount_owner_dispatch_exists (input progId : Ptr)
    (acc authority destStub : AccountView) (ix : LeanSVM.ByteSlice) (n : UInt64)
    (s : SvmState) (hdr : CloseOwnerHdr s input acc authority destStub progId ix)
    (lay : CloseLay acc authority)
    (hparseIx : Input.parseIxOnly input s = .ok (n, acc, ix, progId) s)
    (hlen : 1 ≤ ix.len.toNat) (hop : s.readU8 ix.ptr = 19) :
    ∃ u, Core.dispatch input s = .ok () u ∧ ClosePost s u acc authority := by
  obtain ⟨u, hu, hp⟩ := handleCloseAccount_owner_exists input progId acc authority
    destStub ix s hdr lay
  refine ⟨u, ?_, hp⟩
  rw [Percolator.Verify.TypedChainComposition.dispatch_eq_route hparseIx hlen, hop]
  exact hu


/-! ## Concrete non-vacuity witness -/

private def witPk (n : UInt64) : Pubkey := ⟨n, 0, 0, 0⟩

private def witBase : Ptr := ACC_MEM_LO

private def witAcc : AccountView := witBase + 8

private def witAuth : AccountView := witAcc + 11312

private def witDest : AccountView := witAuth + 10336

private def witAfter : Ptr := witDest + 10336

private def witIx : LeanSVM.ByteSlice := { ptr := witAfter + 8, len := 1 }

private def witProg : Ptr := witAfter + 8 + 1

private def witHdrByte (sgn wr : UInt8) (lam dlen : UInt64) (key owner : Pubkey)
    (off : Nat) : UInt8 :=
  if off = 0 then ABI.nonDupMarker
  else if off = 1 then sgn
  else if off = 2 then wr
  else if off < 8 then 0
  else if off < 40 then pubkeyByte key (off - 8)
  else if off < 72 then pubkeyByte owner (off - 40)
  else if off < 80 then u64Byte lam (off - 72)
  else if off < 88 then u64Byte dlen (off - 80)
  else 0

private def witDataByte (rel : Nat) : UInt8 :=
  if rel < 4 then u64Byte (UInt64.ofNat MAGIC_PORTFOLIO.toNat) rel
  else if rel < 56 then 0
  else if rel < 88 then pubkeyByte (witPk 777) (rel - 56)
  else 0

private def witAccByte (off : Nat) : UInt8 :=
  if off < 88 then witHdrByte 0 1 1000 976 (witPk 11) (witPk 99) off
  else witDataByte (off - 88)

private def witMem (x : UInt64) : UInt8 :=
  let o := x.toNat - witBase.toNat
  if o < 8 then u64Byte 3 o
  else if o < 11320 then witAccByte (o - 8)
  else if o < 21656 then witHdrByte 1 0 0 0 (witPk 777) (witPk 0) (o - 11320)
  else if o < 31992 then witHdrByte 0 1 5 0 (witPk 22) (witPk 0) (o - 21656)
  else if o < 32000 then u64Byte 1 (o - 31992)
  else if o = 32000 then 19
  else if o < 32033 then pubkeyByte (witPk 99) (o - 32001)
  else 0

private def witState : SvmState := { mem := witMem }

private theorem wit_nc_nd {s : SvmState} {p next : Ptr} (dlen : UInt64)
    (hnd : s.mem p = ABI.nonDupMarker)
    (hlen : s.readU64 (p + ABI.accDataLenOffset) = dlen)
    (hstep : p + ((dlen + ABI.accStrideRoundAdd) &&& ABI.align8Mask) = next) :
    AccountView.nextCursor p s = .ok next s := by
  rw [AccountView.nextCursor_exact, hnd, ite_eq_left rfl, hlen, hstep]

private theorem wit_nc_dup {s : SvmState} {p : Ptr} (hdup : s.mem p ≠ ABI.nonDupMarker) :
    AccountView.nextCursor p s = .ok (p + 8) s := by
  rw [AccountView.nextCursor_exact, ite_eq_right hdup]

private theorem wit_parse_pair {s : SvmState} {a1 a2 after : Ptr}
    {ix : LeanSVM.ByteSlice} {prog : Ptr}
    (hn3 : s.readU64 witBase = 3)
    (nc0 : AccountView.nextCursor witAcc s = .ok a1 s)
    (nc1 : AccountView.nextCursor a1 s = .ok a2 s)
    (nc2 : AccountView.nextCursor a2 s = .ok after s)
    (hlen : s.readU64 after = ix.len)
    (hix : ix.ptr = after + 8) (hprog : prog = ix.ptr + ix.len) :
    Input.parse3 witBase s = .ok (witAcc, a1, a2, ix, prog) s ∧
    Input.parseIxOnly witBase s = .ok (3, witAcc, ix, prog) s := by
  cases ix with | mk ixPtr ixLen =>
  dsimp only at hix hprog hlen
  subst hix hprog
  have hfirst : Input.firstAccount witBase = witAcc := rfl
  have hskip0 : Input.skipAccounts after 0 s = .ok after s := by
    unfold Input.skipAccounts
    simp only [↓reduceDIte]
    rfl
  have hskip3 : Input.skipAccounts witAcc 3 s = .ok after s := by
    unfold Input.skipAccounts
    rw [dite_eq_right (by decide : ¬ ((3 : UInt64) = 0))]
    refine (bind_ok_iff ..).mpr ⟨a1, s, nc0, ?_⟩
    unfold Input.skipAccounts
    rw [dite_eq_right (by decide : ¬ (((3 : UInt64) - 1) = 0))]
    refine (bind_ok_iff ..).mpr ⟨a2, s, nc1, ?_⟩
    unfold Input.skipAccounts
    rw [dite_eq_right (by decide : ¬ (((3 : UInt64) - 1 - 1) = 0))]
    exact (bind_ok_iff ..).mpr ⟨after, s, nc2, hskip0⟩
  have hnum : Input.numAccounts witBase s = .ok 3 s := by
    unfold Input.numAccounts rawLoadU64
    rw [hn3]
  have hlenM : rawLoadU64 after s = .ok ixLen s := by
    unfold rawLoadU64
    rw [hlen]
  refine ⟨?_, ?_⟩
  · unfold Input.parse3
    rw [hfirst]
    refine (bind_ok_iff ..).mpr ⟨3, s, hnum, ?_⟩
    refine (bind_ok_iff ..).mpr ⟨(), s, require_succeeds _ _ _ (by decide), ?_⟩
    refine (bind_ok_iff ..).mpr ⟨a1, s, nc0, ?_⟩
    refine (bind_ok_iff ..).mpr ⟨a2, s, nc1, ?_⟩
    refine (bind_ok_iff ..).mpr ⟨after, s, nc2, ?_⟩
    refine (bind_ok_iff ..).mpr ⟨after, s, hskip0, ?_⟩
    exact (bind_ok_iff ..).mpr ⟨ixLen, s, hlenM, rfl⟩
  · unfold Input.parseIxOnly
    rw [hfirst]
    refine (bind_ok_iff ..).mpr ⟨3, s, hnum, ?_⟩
    refine (bind_ok_iff ..).mpr ⟨after, s, hskip3, ?_⟩
    exact (bind_ok_iff ..).mpr ⟨ixLen, s, hlenM, rfl⟩

private theorem wit_legFlatAll (s : SvmState) (p : Ptr)
    (h : (List.range 8).all (fun n =>
      let lp := legPtrAt p (UInt64.ofNat n)
      s.readU8 lp == 0 && s.readU8 (lp + 1) == SIDE_FLAT) = true) :
    legFlatAll s p := by
  intro j hj
  rw [List.all_eq_true] at h
  have hmem := h j.toNat (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true, beq_iff_eq] at hmem
  rw [UInt64.ofNat_toNat] at hmem
  exact ⟨by simpa [Leg.read] using hmem.1, by simpa [Leg.read] using hmem.2⟩

private theorem wit_disj {a la b lb : UInt64}
    (h : a.toNat + la.toNat ≤ b.toNat ∨ b.toNat + lb.toNat ≤ a.toNat) :
    spansDisjoint a la b lb := h

private theorem witParsePair :
    Input.parse3 witBase witState = .ok (witAcc, witAuth, witDest, witIx, witProg) witState ∧
    Input.parseIxOnly witBase witState = .ok (3, witAcc, witIx, witProg) witState :=
  wit_parse_pair (by decide +kernel)
    (wit_nc_nd 976 (by decide +kernel) (by decide +kernel) (by decide))
    (wit_nc_nd 0 (by decide +kernel) (by decide +kernel) (by decide))
    (wit_nc_nd 0 (by decide +kernel) (by decide +kernel) (by decide))
    (by decide +kernel) rfl rfl

/-- Concrete non-vacuity witness for op 19 on an emptied flat portfolio. -/
theorem closeAccount_concrete_witness : ∃ u, Core.dispatch witBase witState =
    .ok () u ∧ ClosePost witState u witAcc witDest ∧
    u.readU64 (witDest + ABI.accLamportsOffset) = 1005 ∧
    u.readU64 (witAcc + ABI.accLamportsOffset) = 0 ∧
    u.readU32 witAcc.dataPtr = MAGIC_CLOSED := by
  have hdr : CloseHdr witState witBase witAcc witAuth witDest witProg witIx :=
    ⟨witParsePair.1, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, wit_legFlatAll witState witAcc.dataPtr (by decide +kernel),
      by decide +kernel⟩
  have lay : CloseLay witAcc witDest :=
    ⟨⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel⟩,
      wit_disj (by decide), wit_disj (by decide), wit_disj (by decide)⟩
  obtain ⟨u, hu, hp⟩ := op19_closeAccount_dispatch_exists witBase witProg witAcc
    witAuth witDest witIx 3 witState hdr lay witParsePair.2 (by decide) (by decide +kernel)
  refine ⟨u, hu, hp, ?_, hp.2.2.2.2.1, hp.2.1⟩
  rw [hp.2.2.2.1]
  decide +kernel

private def witOwnerAfter : Ptr := witDest + 8

private def witOwnerIx : LeanSVM.ByteSlice := { ptr := witOwnerAfter + 8, len := 1 }

private def witOwnerProg : Ptr := witOwnerAfter + 8 + 1

private def witOwnerMem (x : UInt64) : UInt8 :=
  let o := x.toNat - witBase.toNat
  if o < 8 then u64Byte 3 o
  else if o < 11320 then witAccByte (o - 8)
  else if o < 21656 then witHdrByte 1 1 5 0 (witPk 777) (witPk 0) (o - 11320)
  else if o = 21656 then UInt8.ofNat 1
  else if o < 21664 then 0
  else if o < 21672 then u64Byte 1 (o - 21664)
  else if o = 21672 then 19
  else if o < 21705 then pubkeyByte (witPk 99) (o - 21673)
  else 0

private def witOwnerState : SvmState := { mem := witOwnerMem }

private theorem witOwnerParsePair :
    Input.parse3 witBase witOwnerState =
      .ok (witAcc, witAuth, witDest, witOwnerIx, witOwnerProg) witOwnerState ∧
    Input.parseIxOnly witBase witOwnerState =
      .ok (3, witAcc, witOwnerIx, witOwnerProg) witOwnerState :=
  wit_parse_pair (by decide +kernel)
    (wit_nc_nd 976 (by decide +kernel) (by decide +kernel) (by decide))
    (wit_nc_nd 0 (by decide +kernel) (by decide +kernel) (by decide))
    (wit_nc_dup (by decide +kernel))
    (by decide +kernel) rfl rfl

/-- Concrete non-vacuity witness for op 19 with the owner as recipient: the
raw destination cursor is a duplicate stub with marker `1`, and owner `777`
receives the portfolio `1000` lamports plus their own `5` directly. -/
theorem closeAccount_owner_concrete_witness : ∃ u, Core.dispatch witBase witOwnerState =
    .ok () u ∧ ClosePost witOwnerState u witAcc witAuth ∧
    u.readU64 (witAuth + ABI.accLamportsOffset) = 1005 ∧
    u.readU64 (witAcc + ABI.accLamportsOffset) = 0 ∧
    u.readU32 witAcc.dataPtr = MAGIC_CLOSED ∧
    witOwnerState.mem witDest = UInt8.ofNat 1 ∧
    readPubkey witOwnerState (witAuth + ABI.accKeyOffset) = witPk 777 := by
  have hdr : CloseOwnerHdr witOwnerState witBase witAcc witAuth witDest witOwnerProg witOwnerIx :=
    ⟨witOwnerParsePair.1, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, wit_legFlatAll witOwnerState witAcc.dataPtr (by decide +kernel),
      by decide +kernel⟩
  have lay : CloseLay witAcc witAuth :=
    ⟨⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel⟩,
      wit_disj (by decide), wit_disj (by decide), wit_disj (by decide)⟩
  obtain ⟨u, hu, hp⟩ := op19_closeAccount_owner_dispatch_exists witBase witOwnerProg witAcc
    witAuth witDest witOwnerIx 3 witOwnerState hdr lay witOwnerParsePair.2 (by decide)
    (by decide +kernel)
  refine ⟨u, hu, hp, ?_, hp.2.2.2.2.1, hp.2.1, by decide +kernel, by decide +kernel⟩
  rw [hp.2.2.2.1]
  decide +kernel

end Percolator.Verify.TypedCloseAccountExists

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCloseAccountExists."
