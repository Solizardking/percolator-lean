/-
  Percolator.Verify.PromiseCoreSlotFootprints
  Per-key commit lift for the Core write-footprint layer, and the market frames of ops 0 and 19.
  PROVED here:
  * `slotWall_keeps`: fix a `pid`-owned `Market` key `k`. If a run from the serialized state changes account
    memory only inside `InputWall M` or an extra region `E` that misses the committed part of every slot
    holding `k`, then after `commitTx` `k` keeps owner, size and, for every span of `F`, the `u64` at the
    span's starting offset (`byteArrayReadU64`). "Keeps `F`" below means exactly this leading-`u64` guarantee.
    It is the whole field for 8-byte spans (all spans of the three dispatch headlines), not for wider ones.
  * `closeAccount_keeps` (op 19): every `Market` other than the closed account `metas[0]` keeps `F`. A
    portfolio close therefore excludes no `Market`, and the rent destination stays covered.
  * `initDex_keeps` (op 0): every existing `Market` keeps `F`, from `initDex_effect`.
  ASSUMED: `AgaveTxBounds`. For op 0 also `CpiPolicyAgave pid hCpi` and the Token-2022 guard of
  `initDex_effect` (`hCpi = defaultCpiHandler` or `Token2022NoOwnerEscalation pid hCpi`).
  NOT proved here: anything about the closed `Market` itself, and no statement about written values.
-/
import Percolator.Verify.AbstractSimpleSpecsC
import Percolator.Verify.PromiseCoreOracleFrame

namespace Percolator.Verify.PromiseCoreSlotFootprints

open LeanSVM hiding getClockSlot
open LeanSVM.Verify LeanSVM.Verify.SymExec Percolator.Core.SimpleOps Percolator.Verify.TypedChainComposition
open Percolator.Verify.PromiseCoreKernelFootprints Percolator.Verify.PromiseCoreHandlerFootprints
open Percolator.Verify.AbstractSimpleSpecs Percolator.Verify.TypedToken2022Guard

/-- `x` lies in the committed part of the account slot at `p` holding a 464-byte record: the owner key, the
    data length or the data (everything from offset 40 to 552 except the `lamports` word). -/
def SlotBody (p x : Ptr) : Prop :=
  p.toNat + 40 ≤ x.toNat ∧ x.toNat < p.toNat + 552 ∧ ¬ (p.toNat + 72 ≤ x.toNat ∧ x.toNat < p.toNat + 80)

section Lift
variable {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {hCpi : VerifyCpiHandler} {post : SvmState}

/-- **Per-key commit lift.** Fix a `Market` key `k`. If account memory only changes inside `InputWall M` or an
    extra region `E` that misses the committed part of every non-duplicate slot holding `k`, then `k` keeps its
    owner, size and the leading `u64` of every span of `F`, that is `byteArrayReadU64` at the span's starting
    offset (for `F` disjoint from the offsets `M` can reach). For an 8-byte span that is the whole field. A
    wider span is only guaranteed in its first 8 bytes by this statement. -/
theorem slotWall_keeps {M : Ptr → Ptr → Prop} {E : Ptr → Prop} {written F : List FieldSpan}
    (hB : AgaveTxBounds c metas sg ix) (hDisj : FieldSpan.allDisjoint F written = true)
    (hFit : ∀ w ∈ written, w.off.toNat + w.size.toNat ≤ 464) (hF8 : ∀ f ∈ F, 8 ≤ f.size.toNat)
    (hM : ∀ m x, M m x → inFieldSpansOff written (x - m).toNat) {k : Pubkey} {a : ChainAcct}
    (hOld : c.accts k = some a) (hMkt : IsMktAcct pid a)
    (hE : ∀ (j : Nat) (hj : j < metas.length),
      ((txAccSpecs c metas sg)[j]'(by simpa only [txAccSpecs_length] using hj)).isDup = false →
      (metas[j]'hj).key = k → ∀ x, E x → ¬ SlotBody (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) x)
    (frame : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ (InputWall M (serializeTxWithCpi c metas sg ix pid hCpi) ACC_MEM_LO (txAccSpecs c metas sg) x ∨ E x) →
      post.mem x = (serializeTxWithCpi c metas sg ix pid hCpi).mem x) :
    ∃ a', (commitTx c metas sg post).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data.size = a.data.size ∧
      ∀ f ∈ F, byteArrayReadU64 a'.data f.off.toNat = byteArrayReadU64 a.data f.off.toNat := by
  have hInc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hSz : a.data.size = 464 := hMkt.2.1
  have key := inputWall_slot (pid := pid) (hCpi := hCpi) hB hFit hM hOld hSz hMkt.2.2
  obtain ⟨a', hc, ho, hs, -, -, -, -, h64, -⟩ := commitTx_frozenSpans_preserved c metas sg ix pid hCpi post k a F
    written hB hOld hDisj (fun w hw => hSz ▸ hFit w hw) fun j hj nd hk => by
      have infoJ := serializeTx_slot_info c metas sg ix pid hB hj nd
      have accJ : c.acctOrEmpty (metas[j]'hj).key = a := by rw [hk, Chain.acctOrEmpty, hOld]
      simp only [accJ, hSz] at infoJ
      have dpJ := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) (by omega)
      have h40 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) (b := 40) (by
        simp only [UInt64.reduceToNat]
        omega)
      have h80 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) (b := 80) (by
        simp only [UInt64.reduceToNat]
        omega)
      refine ⟨fun x hx => frame x ?_ fun hc => ?_, fun i hi hnw => frame _ ?_ fun hc => ?_⟩
      · simp only [inSlotOwnerDataLen, inSpanNat, h40, h80, UInt64.reduceToNat] at hx
        omega
      · simp only [inSlotOwnerDataLen, inSpanNat, h40, h80, UInt64.reduceToNat] at hx
        rcases hc with hc | hc
        · have := key j hj nd hk x hc (by omega) (by omega)
          omega
        · exact hE j hj nd hk x hc ⟨by omega, by omega, by omega⟩
      · have hxi := u64_add_ofNat_toNat_noWrap
          (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j)) (k := i) (by omega)
        omega
      · have hxi := u64_add_ofNat_toNat_noWrap
          (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j)) (k := i) (by omega)
        rcases hc with hc | hc
        · obtain h72 | ⟨-, f, hf, flo, fhi⟩ := key j hj nd hk _ hc (by omega) (by omega)
          · omega
          have := hFit f hf
          refine hnw ⟨f, hf, ?_⟩
          have hfo := u64_add_toNat_noWrap
            (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j)) (b := f.off) (by omega)
          simp only [inFieldSpan, inSpan, hfo]
          omega
        · exact hE j hj nd hk _ hc ⟨by omega, by omega, by omega⟩
  exact ⟨a', hc, ho, hs, fun f hf => h64 f hf _ (Nat.le_refl _) (by
    have := hF8 f hf
    omega)⟩

/-- A frame from the serialized state, read as agreement of account memory outside a larger region. -/
theorem acct_frame {W V : Ptr → Prop} {s t : SvmState} (h : SymFrame W s t)
    (sp : s.stackSp.toNat ≤ ACC_MEM_LO.toNat) (sub : ∀ x, W x → V x) (x : Ptr) (lo : ACC_MEM_LO.toNat ≤ x.toNat)
    (hx : ¬ V x) : t.mem x = s.mem x :=
  h.mem x fun hc => hc.elim (fun lt => absurd lo (by omega)) fun w => hx (sub x w)

theorem wspan_rec {a x : Ptr} {n : Nat} : WSpan a n x ↔ Rec a n x := by
  simp only [WSpan, Rec, UInt64.toNat_sub, Nat.add_comm]
theorem rec_mono {a x : Ptr} {n m : Nat} (le : n ≤ m) (h : Rec a n x) : Rec a m x := by
  simp only [Rec] at h ⊢
  omega

/-- A byte inside the region of non-duplicate slot `i` (header, data and growth room) lies outside the committed
    part of any other non-duplicate slot `j` that holds a 464-byte account. -/
theorem slot_misses (hB : AgaveTxBounds c metas sg ix) {i j : Nat} (hi : i < metas.length) (hj : j < metas.length)
    (ndi : ((txAccSpecs c metas sg)[i]'(by simpa only [txAccSpecs_length] using hi)).isDup = false)
    (ndj : ((txAccSpecs c metas sg)[j]'(by simpa only [txAccSpecs_length] using hj)).isDup = false) (ne : i ≠ j)
    (sz : (c.acctOrEmpty (metas[j]'hj).key).data.size = 464) {x : Ptr}
    (lo : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) i).toNat ≤ x.toNat)
    (up : x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas sg) i).toNat + 88 +
      (c.acctOrEmpty (metas[i]'hi).key).data.size + 10240) :
    ¬ SlotBody (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) x := by
  have disj := serializeTx_nonDup_disj_slots c metas sg ix Pubkey.zero hB hi hj ne ndi ndj
  have hInc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  simp only [sz] at disj
  simp only [SlotBody]
  omega

section Ops
variable {written F : List FieldSpan} (hB : AgaveTxBounds c metas sg ix)
  (hDisj : FieldSpan.allDisjoint F written = true) (hFit : ∀ w ∈ written, w.off.toNat + w.size.toNat ≤ 464)
  (hF8 : ∀ f ∈ F, 8 ≤ f.size.toNat) {k : Pubkey} {a : ChainAcct} (hOld : c.accts k = some a)
  (hMkt : IsMktAcct pid a)
include hB hDisj hFit hF8 hOld hMkt

/-- **Op 19 (`CloseAccount`).** The handler only writes the closed account (slot 0) and two `lamports`
    words, so every `Market` other than the closed account itself keeps its owner, size and the leading `u64`
    of each span of `F`. Closing a portfolio therefore excludes no `Market` at all, and the rent destination
    stays covered. -/
theorem closeAccount_keeps (hk : ∀ h : 0 < metas.length, (metas[0]'h).key ≠ k)
    (run : handleCloseAccount ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    ∃ a', (commitTx c metas sg post).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data.size = a.data.size ∧
      ∀ f ∈ F, byteArrayReadU64 a'.data f.off.toNat = byteArrayReadU64 a.data f.off.toNat := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas sg ix pid hCpi hB
  unfold handleCloseAccount at run
  simp only [CloseAccountAccs.unpack, bind_assoc, pure_bind, zeroWordsRun, show PflOff.size >>> 3 = 122 from rfl,
    show Market.size >>> 3 = 58 from rfl] at run
  obtain ⟨⟨a0, a1, a2, slice, pd⟩, s1, hParse, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, h3, rfl, rfl, rfl, rfl, rfl⟩ := hv.parse3_ok hParse
  dsimp only at run
  svm_symexec +split run
  any_goals cases hfail
  all_goals
    have nd0 := nonDup_of_marker_on_validInput hv (k := 0) (by omega)
      ((AccountView.requireNonDup_ok_iff ..).mp hrequireNonDup).1
    have nd1 := nonDup_of_marker_on_validInput hv (k := 1) (by omega)
      ((AccountView.requireNonDup_ok_iff ..).mp hrequireNonDup_1).1
    obtain ⟨-, d, hd, -, rfl, ndd⟩ := hv.resolveDup_slot_ok (k := 2) (prev := 1) (by omega) (by omega) nd1 hresolveDup
    have h0 : 0 < metas.length := by
      simp only [txAccSpecs_length] at h3
      omega
    have info0 := serializeTx_slot_info c metas sg ix pid hB h0 nd0
    have dp0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) (by omega)
    refine slotWall_keeps (M := fun _ _ => False)
      (E := Rec (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0)) 976) hB hDisj hFit hF8
      (fun _ _ h => h.elim) hOld hMkt (fun j hj nd hkj x hx hb => ?_)
      (acct_frame hframe (show STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat by decide) fun x hx => ?_)
    · have accJ : c.acctOrEmpty (metas[j]'hj).key = a := by rw [hkj, Chain.acctOrEmpty, hOld]
      have := x.toNat_lt
      have hInc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      simp only [Rec, UInt64.toNat_sub] at hx
      refine slot_misses hB h0 hj nd0 nd (fun e => hk h0 (by
        subst e
        exact hkj)) (accJ ▸ hMkt.2.1) (x := x) (by omega) (by omega) hb
    · simp only [wspan_rec, UInt64.add_zero, show PortfolioHeader.magicOff = 0 from rfl] at hx
      rcases hx with ((hx | hx) | hx) | hx
      · exact .inr (rec_mono (by decide) hx)
      · exact .inr (rec_mono (by decide) hx)
      · exact .inl ⟨d, hd, ndd, .inr (.inl hx)⟩
      · exact .inl ⟨0, by omega, nd0, .inr (.inl hx)⟩

/-- **Op 0 (`InitDex`).** By `initDex_effect` the handler only writes the fresh `Dex` record (slot 0), the admin's
    `lamports` word and the empty vault account (slot 3), so every existing `Market` keeps its owner, size and
    the leading `u64` of each span of `F`. -/
theorem initDex_keeps (hPol : CpiPolicyAgave pid hCpi)
    (hGuard : hCpi = defaultCpiHandler ∨ Token2022NoOwnerEscalation pid hCpi)
    (run : handleInitDex ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    ∃ a', (commitTx c metas sg post).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data.size = a.data.size ∧
      ∀ f ∈ F, byteArrayReadU64 a'.data f.off.toNat = byteArrayReadU64 a.data f.off.toNat := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas sg ix pid hCpi hB
  have ua {v} (h : TypedAccounts.Lifecycle.InitDexAccs.unpack ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) =
      .ok v (serializeTxWithCpi c metas sg ix pid hCpi)) :
      TypedAccounts.Lifecycle.InitDexAccs.unpack ACC_MEM_LO (serializeTx c metas sg ix pid) =
        .ok v (serializeTx c metas sg ix pid) := by
    simp only [TypedAccounts.Lifecycle.InitDexAccs.unpack] at h ⊢
    obtain ⟨⟨a0, a1, a2, a3, a4, a5, sl, pd⟩, s', hp, hpure⟩ := (bind_ok_iff ..).mp h
    obtain ⟨rfl, hL, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, n0, n1, n2, n3, n4, n5⟩ := hv.parseStrict6_ok hp
    obtain ⟨rfl, -⟩ := (pure_ok_iff ..).mp hpure
    let b : TxSlotBundle c metas sg ix pid 6 := mkStrictBundle hB (txAccSpecs_length .. ▸ hL) fun i => by
      rcases i with ⟨_ | _ | _ | _ | _ | _ | n, hn⟩
      all_goals first | assumption | omega
    exact (bind_ok_iff ..).mpr ⟨_, _, (TxForward.fwd_unpack6 b _ (Nat.le_refl _) fun _ _ => rfl).run, rfl⟩
  obtain ⟨b, -, -, -, old, s4, hDex, szDex, -, -, -, szV, -, f1, -, f2⟩ := initDex_effect hB hPol hGuard ua run
  have nd := b.allNonDup
  have i0 : ACC_MEM_LO.toNat ≤ (b.tx.slotPtr 0).toNat ∧ (b.tx.slotPtr 0).toNat + 88 + (b.tx.acct 0).data.size +
      10240 < 2 ^ 64 := ⟨(b.tx.slot_info (nd 0)).1, (b.tx.slot_info (nd 0)).2.1⟩
  have i1 : ACC_MEM_LO.toNat ≤ (b.tx.slotPtr 1).toNat ∧ (b.tx.slotPtr 1).toNat + 88 + (b.tx.acct 1).data.size +
      10240 < 2 ^ 64 := ⟨(b.tx.slot_info (nd 1)).1, (b.tx.slot_info (nd 1)).2.1⟩
  have i3 : ACC_MEM_LO.toNat ≤ (b.tx.slotPtr 3).toNat ∧ (b.tx.slotPtr 3).toNat + 88 + (b.tx.acct 3).data.size +
      10240 < 2 ^ 64 := ⟨(b.tx.slot_info (nd 3)).1, (b.tx.slot_info (nd 3)).2.1⟩
  refine slotWall_keeps (hCpi := hCpi) (M := fun _ _ => False)
    (E := fun x => inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
      inSpan (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 x ∨ inSpan b.dexData Dex.size x) hB hDisj hFit hF8
    (fun _ _ h => h.elim) hOld hMkt (fun j hj ndj hkj x hx hb => ?_) fun x lo hx => ?_
  · have accJ : c.acctOrEmpty (metas[j]'hj).key = a := by rw [hkj, Chain.acctOrEmpty, hOld]
    have sz : a.data.size = 464 := hMkt.2.1
    have miss {i : Fin 6} (ne : i.val ≠ j) := slot_misses hB (Nat.lt_of_lt_of_le i.isLt b.tx.hLen) hj
      (b.tx.hNonDup i (nd i)) ndj ne (accJ ▸ sz) (x := x)
    have o3 := ownerPtr_toNat_of_lt (a := b.tx.slotPtr 3) (by omega)
    have d0 := dataPtr_toNat_of_lt (a := b.tx.slotPtr 0) (by omega)
    have l72 : ABI.accLamportsOffset.toNat = 72 := rfl
    have l1 := u64_add_toNat_noWrap (a := b.tx.slotPtr 1) (b := ABI.accLamportsOffset) (by omega)
    simp only [inSpan, TypedAccounts.Lifecycle.InitDexAccs.Bundle.dexData, TxSlotBundle.dataPtr, o3, d0, l1,
      show Dex.size.toNat = 136 from rfl, UInt64.reduceToNat] at hx
    rcases hx with hx | hx | hx
    · by_cases e : (1 : Fin 6).val = j
      · subst e
        have hb' : SlotBody (b.tx.slotPtr 1) x := hb
        simp only [SlotBody] at hb'
        omega
      · exact miss e (show (b.tx.slotPtr 1).toNat ≤ x.toNat by omega)
          (show x.toNat < (b.tx.slotPtr 1).toNat + 88 + (b.tx.acct 1).data.size + 10240 by omega) hb
    · refine miss (i := 3) (fun e => ?_) (show (b.tx.slotPtr 3).toNat ≤ x.toNat by omega)
        (show x.toNat < (b.tx.slotPtr 3).toNat + 88 + (b.tx.acct 3).data.size + 10240 by omega) hb
      subst e
      rw [show b.tx.acct 3 = a from accJ] at szV
      omega
    · refine miss (i := 0) (fun e => ?_) (show (b.tx.slotPtr 0).toNat ≤ x.toNat by omega)
        (show x.toNat < (b.tx.slotPtr 0).toNat + 88 + (b.tx.acct 0).data.size + 10240 by omega) hb
      subst e
      have : c.acctOrEmpty b.dexKey = old := by rw [Chain.acctOrEmpty, hDex]
      rw [show c.acctOrEmpty b.dexKey = a from accJ] at this
      rw [← this, sz] at szDex
      exact absurd szDex (by decide)
  · have lt : ¬ x.toNat < STACK_MEM_HI.toNat := fun h =>
      absurd lo (by
        have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        omega)
    exact (f2 x fun h => h.elim lt fun h => hx (.inr (.inr (.inr h)))).trans
      (f1 x fun h => h.elim lt fun h => hx (.inr (h.elim .inl fun h => .inr (.inl h))))
end Ops
end Lift

end Percolator.Verify.PromiseCoreSlotFootprints
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreSlotFootprints."
