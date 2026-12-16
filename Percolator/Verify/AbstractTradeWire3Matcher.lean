import Percolator.Verify.AbstractTradeWire3Commit
namespace Percolator.Verify.AbstractTradeWire3
open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxCommitAuto
open LeanSVM.Verify.FrameAuto LeanSVM.Verify.HandlerAuto LeanSVM.Verify.AgaveAuto
open LeanSVM.Verify.MathAuto (toNat_add_eq toNat_sub_eq toNat_mul_eq checkedAdd64_lift)
open Percolator
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open AbstractKernelInvPfl (closeCap_frame portfolioReads)
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedVaultWire (DirtyOK stepFacts_core)
open TypedArrayAuto
attribute [local svm_symexec_rule] step_kernelClock
section Op23Matcher
theorem prepMatcherOffersLoop_spec {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (progId : Pubkey) {mktArr reqBuf ctxBuf k afterMkts : Ptr} {i : UInt64}
    {s sEnd : SvmState} (hiLe : i.toNat ≤ k.toNat) (hkLe : k.toNat ≤ 8) (hMLen : 6 + k.toNat ≤ metas.length)
    (hCtxLo : ctxBuf.toNat + 56 ≤ reqBuf.toNat) (hReqMkt : reqBuf.toNat + 416 ≤ mktArr.toNat)
    (hMktHi : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = (fullBundle hB progId).sPre.mem x)
    (hCtx1 : s.readU64 (ctxBuf + 8) = (fullBundle hB progId).progIdPtr) (hCtx3 : s.readU64 (ctxBuf + 24) = mktArr)
    (hCtx4 : s.readU64 (ctxBuf + 32) = reqBuf) (hCtx5 : s.readU64 (ctxBuf + 40) = k)
    (hOk : prepMatcherOffersLoop ((fullBundle hB progId).slotPtr (6 + i.toNat)) ctxBuf i s = .ok afterMkts sEnd) :
    sEnd.stackSp = s.stackSp ∧ sEnd.cpiHandler = s.cpiHandler ∧ (∀ x : UInt64, x.toNat < reqBuf.toNat + 32 ∨
    mktArr.toNat + 64 ≤ x.toNat ∨ reqBuf.toNat + 416 ≤ x.toNat ∧ x.toNat < mktArr.toNat + i.toNat * 8 → sEnd.mem x =
    s.mem x) ∧ afterMkts = (fullBundle hB progId).slotPtr (6 + k.toNat) ∧ (∀ j : Nat, i.toNat ≤ j → j < k.toNat → ∃ hj :
    6 + j < metas.length, sEnd.readU64 (mktArr + UInt64.ofNat (j * 8)) = (fullBundle hB progId).slotPtr (6 + j) ∧ Owned
    (fullBundle hB progId) ⟨6 + j, hj⟩ Market.size MAGIC_MARKET) := by
  generalize hcur : (fullBundle hB progId).slotPtr (6 + i.toNat) = cur at hOk
  induction cur, i using prepMatcherOffersLoop.induct generalizing s with
  | case1 cur i hi8 ih =>
    let b := fullBundle hB progId
    have hiNat : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi8
    rw [prepMatcherOffersLoop, dite_eq_left hi8] at hOk
    subst hcur
    by_cases hik : i < k
    · have hHi : STACK_MEM_HI.toNat = 12884901888 := rfl
      have hLo : ACC_MEM_LO.toNat = 17179869184 := rfl
      have hikNat : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp hik
      have hjLt : 6 + i.toNat < metas.length := by omega
      obtain ⟨hI1, hMkt, hR, hOf⟩ := prep_arith hiNat hReqMkt hMktHi
      svm_symexec +split hOk using [@isNonDupAcc, @checkOwnedMagic, @checkMagic, step_checkDistinct]
      simp only [hCtx1, hCtx3, hCtx4] at hs₁ hs₂ hs₃ hs₄ hs₅ hs₆ hs₇ hs₈ hs₉ howned
      have hW : memEqOutside s₉.mem s.mem
          (fun x => inSpan (mktArr + i * 8) 8 x ∨ inSpan (reqBuf + 32 + i * 48) 48 x) := by
        svm_frame_close
      have hC (off : UInt64) (h : off.toNat + 8 ≤ 56) : s₉.readU64 (ctxBuf + off) = s.readU64 (ctxBuf + off) := by
        have : (ctxBuf + off).toNat = ctxBuf.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
        svm_frame_close
      have hS : s₉.readU64 (mktArr + i * 8) = b.slotPtr (6 + i.toNat) := by svm_frame_close
      have hAbv9 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s₉.mem x = b.sPre.mem x := fun x hx =>
        (hW x fun h => by
          simp only [inSpan, UInt64.reduceToNat] at h
          omega).trans (hAbv x hx)
      have hNd := nonDup_of_marker_above hB progId hjLt hAbv hreq
      obtain ⟨hGe6, hNW6, -, -, -, -, -, -, hWb, -⟩ := b.slot_info hNd
      have hPid := b.disj_progId hNd
      have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      dsimp only [b] at hGe6 hNW6 hPid
      have at_ (o : Nat) := u64_add_ofNat_toNat_noWrap (a := (fullBundle hB progId).slotPtr (6 + i.toNat)) (k := o)
      have e2 : (_ + ABI.accIsWritableOffset).toNat = _ := at_ 2 (by omega)
      have e80 : (_ + ABI.accDataLenOffset).toNat = _ := at_ 80 (by omega)
      obtain ⟨mAcct, hmSome, hmOwn, hmSz, hmMag, -⟩ := b.unpack_owned_magic_slot_of_agree
        hNd (by decide) (fun x hx => hAbv x (Nat.le_trans hGe6 hx.1))
        (howned.trans ((readPubkey_eq_of_memEqRange (by omega) fun x ⟨hx, _⟩ => hAbv x (by omega)).trans b.lift_progId))
        howned_1 howned_2
      obtain rfl := AgaveAuto.acctOrEmpty_eq_of_lookup hmSome
      have hNxt : nxt = b.slotPtr (6 + (i + 1).toNat) := by
        have h1 := ((nextCursor_ok_iff _ _ _ _).mp hcursor).2
        have h2 := ((nextCursor_ok_iff _ _ _ _).mp (b.nextCursor_at hjLt)).2
        rw [show 6 + (i + 1).toNat = 6 + i.toNat + 1 by omega, h2, h1, show s₉.readU8 _ = _ from hAbv9 _ (by omega),
          readU64_eq_of_memEqRange (s2 := b.sPre) (by omega) fun x ⟨hx, _⟩ => hAbv9 x (by omega)]
        rfl
      obtain ⟨hEndSp, hEndHdl, hEndOut, hAfterMkts, hEndMkts⟩ :=
        ih nxt (by omega) hAbv9 ((hC 8 (by decide)).trans hCtx1)
          ((hC 24 (by decide)).trans hCtx3) ((hC 32 (by decide)).trans hCtx4) ((hC 40 (by decide)).trans hCtx5)
          hNxt.symm hOk
      subst hs₉ hs₈ hs₇ hs₆ hs₅ hs₄ hs₃ hs₂ hs₁
      refine ⟨hEndSp, hEndHdl, fun x hx => (hEndOut x (by omega)).trans (hW x fun h => by
          simp only [inSpan, UInt64.reduceToNat] at h
          omega), hAfterMkts, fun j hj1 hj2 => ?_⟩
      by_cases hji : j = i.toNat
      · subst hji
        exact ⟨hjLt, hOf ▸ (readU64_eq_of_mem_agree (by omega) fun x ⟨lo, hi⟩ => hEndOut x (by omega)).trans hS, hNd,
          hWb.mp fun h0 => hrequireWritable ((hAbv _ (by omega)).trans h0), hmSome, hmOwn, hmSz, hmMag⟩
      · exact hEndMkts j (by omega) hj2
    · svm_symexec hOk
      have hik := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hik)
      subst hret hpost
      exact ⟨rfl, rfl, fun _ _ => rfl, by rw [show i.toNat = k.toNat by omega], fun j _ _ => by omega⟩
  | case2 cur i hi8 =>
    rw [prepMatcherOffersLoop, dite_eq_right hi8] at hOk
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp hOk
    have hi8 := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hi8)
    change 8 ≤ i.toNat at hi8
    exact ⟨rfl, rfl, fun _ _ => rfl, by rw [← hcur, show i.toNat = k.toNat by omega], fun j _ _ => by omega⟩
theorem packedLen_pos {k tag : UInt64} (hk : k.toNat ≤ 8) (hT : tag.toNat < 2 ^ 8) :
    1 ≤ ((((32 + k * 48) <<< 8) ||| tag) >>> 8).toNat := by
  have hz : tag >>> 8 = 0 := UInt64.toNat_inj.mp (by svm_u64_arith)
  rw [UInt64.shiftRight_or, hz, UInt64.or_zero]
  svm_u64_arith
/-- An account above the stack with room for its data and the realloc margin. -/
private def AccFits (s : SvmState) (a : AccountView) : Prop :=
  ACC_MEM_LO.toNat ≤ a.toNat ∧ a.toNat + 88 + (Harness.readAccDataLen s a).toNat + 10240 < 2 ^ 64
open CpiInvokeAuto
/-- The matcher `callExternalSigned` with the context slot writable and at most two read-only bundle slots:
    stack pointer, context-dirty frame, preservation of every live `CallerStackWindow` and SPL-freedom. -/
theorem matcherCall_spec {c metas signers ix progId k} {b : TxSlotBundle c metas signers ix progId k}
    {hCpi : VerifyCpiHandler} {req len n : UInt64} {a1 a2 : AccountView} {s s' : SvmState} (i4 i5 i1 i2 : Fin k)
    (hn : n = 1 ∨ n = 3 ∧ (b.nonDup i1 = true ∧ a1 = b.slotPtr i1.val) ∧ b.nonDup i2 = true ∧ a2 = b.slotPtr i2.val)
    (hNd4 : b.nonDup i4 = true) (hNd5 : b.nonDup i5 = true) (hPol : CpiPolicyAgave progId hCpi)
    (hHdl : s.cpiHandler = hCpi) (hSpLo : 257 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hReqLo : s.stackSp.toNat ≤ req.toNat) (hReq : s.mem req = 2) (hLen : 1 ≤ len.toNat)
    (hPre : MemStackOr b.sPre s (b.inDirtySlots []))
    (h : callExternalSigned (b.slotPtr i4.val) ⟨req, len⟩ n (b.slotPtr i5.val) 1 a1 0 a2 0 s = .ok () s') : s'.stackSp =
    s.stackSp - 256 ∧ MemStackOr b.sPre s' (b.inDirtySlots [i5.val]) ∧
    (∀ p len, CallerStackWindow s p len → AccMemUnchanged s s' p len) ∧ b.key i4 ≠ splTokenProgId := by
  have hData : MemStackOr b.sPre s (TxCommitFrame.dirtyData b []) := hPre.weaken fun _ ⟨_, hj, _⟩ => nomatch hj
  have hHdr {j : Fin k} (hnd : b.nonDup j = true) := b.hdr_unchanged_of_inDirtyDataSlots (dirty := []) hData hnd
  have hFits (j : Fin k) (hnd : b.nonDup j = true) : AccFits s (b.slotPtr j.val) := by
    have := b.slot_info hnd
    have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    refine ⟨this.1, ?_⟩
    rw [readAccDataLen_of_dataFrame hData hnd]
    omega
  have h4 := b.slot_info hNd4
  have frame := b.callExternalSigned_bundle_preserves_other_slots n i1 0 a1 i2 0 a2 hNd5 hPre (hHdr hNd5)
    (fun h2 => (hn.resolve_left fun h1 => absurd (h1 ▸ h2) (by decide)).2.1.elim fun nd e => ⟨nd, e, hHdr nd⟩)
    (fun h3 => (hn.resolve_left fun h1 => absurd (h1.symm.trans h3) (by decide)).2.2.elim fun nd e =>
      ⟨nd, e, hHdr nd⟩) hSpLo hSpHi h
  let entries := typedEntries n (b.slotPtr i5.val) a1 a2 1 0 0
  obtain ⟨fits, size⟩ : (∀ a ∈ entries.map Prod.fst, AccFits s a) ∧ (entries.map Prod.fst).length ≤ 3 := by
    rcases hn with rfl | ⟨rfl, ⟨nd1, rfl⟩, nd2, rfl⟩
    all_goals simpa [entries, typedEntries] using
      (by first | exact hFits _ hNd5 | exact ⟨hFits _ hNd5, hFits _ nd1, hFits _ nd2⟩)
  obtain ⟨u, success, ok, wire, step⟩ := typedExternal_spec ⟨by omega, hSpHi⟩ (fun e he =>
    have ⟨lo, fit⟩ := fits e.1 (List.mem_map_of_mem he)
    ⟨lo, by omega⟩) h
  have buf : (s.stackSp - 256 + 88).toNat = s.stackSp.toNat - 256 + 88 := by u64_arith
  refine ⟨frame.1, by simpa [TxSlotBundle.extDirtySlots] using frame.2.2.2.2.2.2.1, fun p len window =>
    wire.preserve_caller_stack step window (show (s.stackSp - 256 + 88).toNat + 56 * (entries.map Prod.fst).length ≤ _
      by omega) (fun a ha => ?_) fun a ha => .inr (.inr ?_), fun spl => ?_⟩
  · have ⟨lo, fit⟩ := fits a ha
    exact ⟨Nat.le_trans (by decide) lo, by omega⟩
  · have ⟨lo, fit⟩ := fits a ha
    have inc : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
    unfold Harness.readAccDataLen at fit
    rw [dataPtr_toNat_of_lt (by omega)]
    omega
  · let inv := (⟨s.stackSp - 256, s.stackSp - 256 + 88, n, 0, 0⟩ : CpiCallArgs).inv u
    have token := (isSplTokenV1Inv_iff_readPubkey u inv).mpr ((wire.programKey ⟨h4.1, by omega⟩ hSpHi).trans
      (((b.slot_hdr_info_of_unchanged hNd4 (hHdr hNd4)).1).trans spl))
    have policy := hPol.1 u.mem inv (Or.inl token)
    rw [← hHdl, success] at policy
    obtain ⟨w0, w1, w2, w3⟩ := token
    have positive : ¬ inv.dataLen < 1 := fun lt =>
      Nat.not_lt.mpr hLen (UInt64.lt_iff_toNat_lt.mp ((show inv.dataLen = len from wire.dataLen) ▸ lt))
    have opcode : u.mem inv.dataPtr = 2 := wire.dataPtr ▸ (wire.above req hReqLo).trans hReq
    unfold defaultCpiHandler at policy
    split at policy
    · cases policy
    · simp (config := { decide := true }) only [w0, w1, w2, w3, CPI.TOKEN_PROG_W0, CPI.TOKEN_PROG_W1,
        CPI.TOKEN_PROG_W2, CPI.TOKEN_PROG_W3, positive, opcode, Prod.mk.injEq, false_and, ↓reduceIte] at policy
/-- H2b per-opening-leg IM enforcement trace across `settleMatcherOffersLoop`:
    extends `AbstractTradeAndLiqSpecs.MatcherSettlement` with BOTH mode 4 (`NettedOpenImEnforced`)
    and mode 0 (`PortImOk corePost long corePre.slot ∧ PortImOk corePost short corePre.slot`)
    checked at intermediate exit `corePost` BEFORE entering the next leg `(i + 1)`. -/
inductive MatcherSettlementIm (dex taker lp ctx : Ptr) : UInt64 → SvmState → SvmState → Prop
  | done {i : UInt64} {s : SvmState} :
      (i.toNat ≥ 8 ∨ s.readU64 (ctx + 24) ≤ i) → MatcherSettlementIm dex taker lp ctx i s s
  | leg {i : UInt64} {s quotePost corePre corePost post : SvmState}
      {market args quotePtr maxQty limitPrice price qty : UInt64} {mode buy : UInt8}
      {long short : Ptr} :
      i.toNat < 8 →
      i < s.readU64 (ctx + 24) →
      validateMatcherLeg quotePtr maxQty limitPrice buy s = .ok (price, qty) quotePost →
      0 < price → price ≤ MAX_PRICE → 0 < qty → qty ≤ maxQty →
      (limitPrice ≠ 0 → buy ≠ 0 → price ≤ limitPrice) →
      (limitPrice ≠ 0 → buy = 0 → limitPrice ≤ price) →
      ((mode = 4 ∧ tradeNettedCore dex market long short args corePre = .ok () corePost ∧
          NettedOpenImEnforced market long short args corePre corePost) ∨
        (mode ≠ 4 ∧ tradeCore dex market long short args corePre = .ok () corePost ∧
          (mode = 0 → PortImOk corePost long corePre.slot ∧ PortImOk corePost short corePre.slot))) →
      MatcherSettlementIm dex taker lp ctx (i + 1) corePost post →
      MatcherSettlementIm dex taker lp ctx i s post
theorem MatcherSettlementIm.toMatcherSettlement {dex taker lp ctx : Ptr} {i : UInt64} {s post : SvmState}
    (h : MatcherSettlementIm dex taker lp ctx i s post) :
    Percolator.Verify.AbstractTradeAndLiqSpecs.MatcherSettlement dex taker lp ctx i s post := by
  induction h with
  | done hDone => exact .done hDone
  | leg hi hk hV hP1 hP2 hQ1 hQ2 hL1 hL2 hCore _ ih =>
    exact .leg hi hk hV hP1 hP2 hQ1 hQ2 hL1 hL2 (hCore.imp (fun h => ⟨h.1, h.2.1⟩) fun h => ⟨h.1, h.2.1⟩) ih
/-- A clean serialized slot retains every prefix of its account data. -/
theorem cleanSlotData {c metas signers ix pid n} (b : TxSlotBundle c metas signers ix pid n) {s t : SvmState}
    {dirty : List Nat} (frame : MemStackOr s t (b.inDirtySlots dirty)) {i : Fin n} (nd : b.nonDup i = true)
    (clean : i.val ∉ dirty) {size : Nat} (fit : size ≤ (b.acct i).data.size) {x : Ptr}
    (hx : inSpanNat (b.dataPtr i.val) size x) : t.mem x = s.mem x := by
  have room := (b.slot_info nd).2.1
  have size : (UInt64.ofNat (b.acct i).data.size).toNat = (b.acct i).data.size := Nat.mod_eq_of_lt (by omega)
  exact ((b.slot_unchanged_of_memStackOr frame nd clean).2 x
    ⟨hx.1, size.symm ▸ Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left fit _)⟩).symm
end Op23Matcher
end Percolator.Verify.AbstractTradeWire3
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractTradeWire3."
