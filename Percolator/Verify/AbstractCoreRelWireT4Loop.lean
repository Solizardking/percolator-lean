import Percolator.Verify.AbstractCoreRelWireT3
import LeanSVM.Verify.Hygiene

/-!
# `AbstractCoreRelWire`: the matcher settle loop keeps every lawful multi-market delta

`prepLink` walks the Op 23 prep loop to the `Market.require_dex` gate of each passed market.
`mSum` adds the measure over the `k` market slots, and `settleDelta` shows the settle loop moves
the DEX total and that sum by the same amount: each iteration is one `tradeCore` or
`tradeNettedCore` on a single market, the other markets are framed.
-/

namespace Percolator.Verify.AbstractCoreRelWireT4Loop

open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.ChainLegSum
open LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.FrameAuto LeanSVM.Verify.AgaveAuto
open Percolator
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition AbstractTradeWire3
open TypedChainSums TxCommitFrame CpiInvokeAuto Classical
open AbstractCoreRelWireBase AbstractCoreRelWireLaw AbstractCoreRelWireRules AbstractCoreRelWireCore
open AbstractCoreRelWireT3
open AbstractCoreLiveTradeSettle (qf_cond owned_valid owned_quad)
open AbstractCoreLiveMatcherSetup (op23_setup')

variable {L : Meas}

theorem prepLink {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (progId : Pubkey)
    {mktArr reqBuf ctxBuf k afterMkts dk : Ptr} {i : UInt64} {s sEnd : SvmState}
    (hkLe : k.toNat ≤ 8) (hMLen : 6 + k.toNat ≤ metas.length)
    (hCtxLo : ctxBuf.toNat + 56 ≤ reqBuf.toNat) (hReqMkt : reqBuf.toNat + 416 ≤ mktArr.toNat)
    (hMktHi : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = (fullBundle hB progId).sPre.mem x)
    (hCtx0 : s.readU64 (ctxBuf + 0) = dk) (hCtx1 : s.readU64 (ctxBuf + 8) = (fullBundle hB progId).progIdPtr)
    (hCtx3 : s.readU64 (ctxBuf + 24) = mktArr) (hCtx4 : s.readU64 (ctxBuf + 32) = reqBuf)
    (hCtx5 : s.readU64 (ctxBuf + 40) = k) (hdk : ACC_MEM_LO.toNat ≤ dk.toNat ∧ dk.toNat + 32 ≤ 2 ^ 64)
    (hOk : prepMatcherOffersLoop ((fullBundle hB progId).slotPtr (6 + i.toNat)) ctxBuf i s = .ok afterMkts sEnd) :
    ∀ j : Nat, i.toNat ≤ j → j < k.toNat → (Market.read (fullBundle hB progId).sPre
      ((fullBundle hB progId).dataPtr (6 + j))).dex = readPubkey (fullBundle hB progId).sPre dk := by
  generalize hcur : (fullBundle hB progId).slotPtr (6 + i.toNat) = cur at hOk
  induction cur, i using prepMatcherOffersLoop.induct generalizing s with
  | case1 cur i hi8 ih =>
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
        svm_frame_close
      have hAbv9 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s₉.mem x = (fullBundle hB progId).sPre.mem x := fun x hx =>
        (hW x fun h => by
          simp only [inSpan, UInt64.reduceToNat] at h
          omega).trans (hAbv x hx)
      have hNd := nonDup_of_marker_above hB progId hjLt hAbv hreq
      obtain ⟨hGe6, hNW6, -, -, -, -, -, -, -, -⟩ := (fullBundle hB progId).slot_info hNd
      have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      dsimp only at hGe6 hNW6
      have at_ (o : Nat) := u64_add_ofNat_toNat_noWrap (a := (fullBundle hB progId).slotPtr (6 + i.toNat)) (k := o)
      have e80 : (_ + ABI.accDataLenOffset).toNat = _ := at_ 80 (by omega)
      have hNxt : nxt = (fullBundle hB progId).slotPtr (6 + (i + 1).toNat) := by
        have h1 := ((nextCursor_ok_iff _ _ _ _).mp hcursor).2
        have h2 := ((nextCursor_ok_iff _ _ _ _).mp ((fullBundle hB progId).nextCursor_at hjLt)).2
        rw [show 6 + (i + 1).toNat = 6 + i.toNat + 1 by omega, h2, h1]
        rw [show s₉.readU8 _ = _ from hAbv9 _ (by omega),
          readU64_eq_of_memEqRange (s2 := (fullBundle hB progId).sPre) (by omega) fun x ⟨hx, _⟩ => hAbv9 x (by omega)]
        rfl
      have recH := ih nxt hAbv9 ((hC 0 (by decide)).trans hCtx0) ((hC 8 (by decide)).trans hCtx1)
        ((hC 24 (by decide)).trans hCtx3) ((hC 32 (by decide)).trans hCtx4) ((hC 40 (by decide)).trans hCtx5)
        hNxt.symm hOk
      intro j hj1 hj2
      by_cases hji : j = i.toNat
      · subst hji
        rw [hCtx0] at hkey
        have hd : (AccountView.dataPtr ((fullBundle hB progId).slotPtr (6 + i.toNat))).toNat =
            ((fullBundle hB progId).slotPtr (6 + i.toNat)).toNat + 88 := dataPtr_toNat_of_lt (by omega)
        have hdo : (AccountView.dataPtr ((fullBundle hB progId).slotPtr (6 + i.toNat)) + Market.dexOff).toNat =
            ((fullBundle hB progId).slotPtr (6 + i.toNat)).toNat + 88 + 16 := by
          have := AbstractTradeWire1.n_mdex
          rw [u64_add_toNat_noWrap (by omega), hd, this]
        have h1 := readPubkey_eq_of_memEqRange (s1 := s) (s2 := (fullBundle hB progId).sPre)
          (a := AccountView.dataPtr ((fullBundle hB progId).slotPtr (6 + i.toNat)) + Market.dexOff) (by omega)
          fun x ⟨hx, _⟩ => hAbv x (by omega)
        have h2 := readPubkey_eq_of_memEqRange (s1 := s) (s2 := (fullBundle hB progId).sPre) (a := dk)
          hdk.2 fun x ⟨hx, _⟩ => hAbv x (by omega)
        exact (h1.symm.trans hkey).trans h2
      · exact recH j (by omega) hj2
    · intro j hj1 hj2
      have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hik)
      omega
  | case2 cur i hi8 =>
    have hi8 := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hi8)
    change 8 ≤ i.toNat at hi8
    omega

/-- Total market credit of the legs' markets. -/
def mSum (L : Meas) (ptr : Nat → Ptr) (k : Nat) (t : SvmState) : Nat :=
  sumListMap (fun j => L.mv (Market.read t (ptr j))) (List.range k)

theorem mSum_update {ptr : Nat → Ptr} {k i : Nat} (hi : i < k) {s t : SvmState}
    (same : ∀ j, j < k → j ≠ i → Market.read t (ptr j) = Market.read s (ptr j)) :
    mSum L ptr k t + L.mv (Market.read s (ptr i)) = mSum L ptr k s + L.mv (Market.read t (ptr i)) := by
  have upd := sumListMap_update_nodup (fun j => L.mv (Market.read s (ptr j))) (List.range k) i
    (L.mv (Market.read t (ptr i))) List.nodup_range (List.mem_range.mpr hi)
  have eq := sumListMap_congr (fun j => L.mv (Market.read t (ptr j)))
    (fun j => if j = i then L.mv (Market.read t (ptr i)) else L.mv (Market.read s (ptr j))) (List.range k)
    fun j hj => by
    by_cases e : j = i
    · simp only [e, ite_true]
    · simp only [e, ite_false, same j (List.mem_range.mp hj) e]
  unfold mSum
  omega

theorem md_dispatch {d m pL pS args : Ptr} {s s' : SvmState} {mode : UInt8} (tl : Bool) (qf : QuadFrame d m pL pS)
    (lo : 3368 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : (if mode == 4 then tradeNettedCore d m (cond tl pL pS) (cond tl pS pL) args
      else tradeCore d m (cond tl pL pS) (cond tl pS pL) args) s = .ok () s') : LawMd s s' d m := by
  rcases AbstractTradeAndLiqSpecs.ifRun run with ⟨_, run⟩ | ⟨_, run⟩
  · exact (netted_top (qf_cond tl qf) lo hHi run).2
  · exact (core_top (qf_cond tl qf) lo hHi run).2

theorem settleDelta (law : SumLaw L) {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} (b : TxSlotBundle c metas signers ix progId metas.length)
    {mktArr ctxBuf k argsBuf : Ptr} {i : UInt64} {s sEnd : SvmState}
    (hiLe : i.toNat ≤ k.toNat) (hkLe : k.toNat ≤ 8) (hMLen : 6 + k.toNat ≤ metas.length)
    (hArgsFit : argsBuf.toNat + 32 ≤ ctxBuf.toNat)
    (hCtxMkt : ctxBuf.toNat + 40 ≤ mktArr.toNat)
    (hMktHi : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (hSpLo : (8 - i.toNat) * 3368 ≤ s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ argsBuf.toNat)
    (hCtx1 : s.readU64 (ctxBuf + 8) = mktArr)
    (hCtx3 : s.readU64 (ctxBuf + 24) = k)
    (hCtx4 : s.readU64 (ctxBuf + 32) = argsBuf)
    (dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX) (left : Owned b ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (right : Owned b ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (hMkt : ∀ j : Nat, (hj : j < k.toNat) → Owned b ⟨6 + j, by omega⟩ Market.size MAGIC_MARKET)
    (hRd : ∀ j : Nat, i.toNat ≤ j → j < k.toNat →
      s.readU64 (mktArr + UInt64.ofNat (j * 8)) = b.slotPtr (6 + j))
    (hOk : settleMatcherOffersLoop (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) ctxBuf i s = .ok () sEnd) :
    L.dv (Dex.read sEnd (b.dataPtr 0)) + mSum L (fun j => b.dataPtr (6 + j)) k.toNat s =
      L.dv (Dex.read s (b.dataPtr 0)) + mSum L (fun j => b.dataPtr (6 + j)) k.toNat sEnd := by
  refine AbstractCoreLiveTradeSettle.settleMatcherLoop_induct b (fun _ st st' =>
    L.dv (Dex.read st' (b.dataPtr 0)) + mSum L (fun j => b.dataPtr (6 + j)) k.toNat st =
      L.dv (Dex.read st (b.dataPtr 0)) + mSum L (fun j => b.dataPtr (6 + j)) k.toNat st')
    hiLe hkLe hMLen hArgsFit hCtxMkt hMktHi hSpLo hSpHi hCtx1 hCtx3 hCtx4 dex left right hMkt hRd
    (fun _ _ _ => rfl) ?_ hOk
  intro idx _ hikNat st s5 corePost _ _ _ qfBase _ _ _ _ _ _ _ _ _ _ hLo5 hHi5 hQuad run hTotMem recH
  have md := (md_dispatch _ qfBase hLo5 hHi5 run L law).1
  unfold Delta at md
  rw [hQuad.1, hQuad.2.1] at md
  have other (j : Nat) (hj : j < k.toNat) (ne : j ≠ idx.toNat) :
      Market.read corePost (b.dataPtr (6 + j)) = Market.read st (b.dataPtr (6 + j)) := by
    have o := hMkt j hj
    have clean : ∀ x : Ptr, inSpanNat (b.dataPtr (6 + j)) Market.size.toNat x → corePost.mem x = st.mem x :=
      fun x hx => cleanSlotData b
        ((hTotMem.to_memStackOr (by omega)).weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots)
        o.nd (by simp +arith [ne]) o.fits hx
    have ov := owned_valid o
    exact Market.read_eq_of_mem_agree (s1 := st) (s2 := corePost) ov fun x hx => (clean x hx).symm
  have upd := mSum_update (L := L) (ptr := fun j => b.dataPtr (6 + j)) (k := k.toNat) (i := idx.toNat) hikNat
    (s := st) (t := corePost) other
  omega

end Percolator.Verify.AbstractCoreRelWireT4Loop

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreRelWireT4Loop."
