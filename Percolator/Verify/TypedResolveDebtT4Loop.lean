import Percolator.Verify.TypedResolveDebtT4Loop0
import Percolator.Verify.TypedResolveDebtT3
import Percolator.Verify.AbstractMarketSumsT4
/-! Main module `TypedResolveDebtT4Loop` (Issue #158). -/
namespace Percolator.Verify.TypedResolveDebtT4Loop
open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.FrameAuto LeanSVM.Verify.AgaveAuto Percolator
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps Percolator.Verify.TypedChainComposition
open TypedTradeWire3 AbstractMarketSumsT1 AbstractMarketSumsT3 AbstractMarketSumsT4 TypedChainSums
open AbstractMarketSumsTransport TxCommitFrame Classical TypedPoolBucketTradeRules AbstractOiLeRawBase
open AbstractOiLeRawKernels TypedResolveFrontedDebt TypedPnlSolvent TypedResolveDebtBase
open TypedResolveDebtKernelsA TypedResolveDebtKernels TypedResolveDebtLegOps TypedResolveDebtLegKernels
open TypedResolveDebtDmp TypedResolveDebtT1A TypedResolveDebtT2E TypedResolveDebtTradeRules
open TypedResolveDebtTradeCoreA TypedResolveDebtTradeCore TypedResolveDebtT3
open Percolator.Verify.TypedResolveDebtT4Loop0
export Percolator.Verify.TypedResolveDebtT4Loop0 (ofNat_lt8_t4 mktDebtOk_of_otherMktEq)
theorem settleDebtLoop {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (b : TxSlotBundle c metas signers ix progId metas.length)
    {mktArr ctxBuf k argsBuf : Ptr} {i : UInt64} {s sEnd : SvmState}
    {ext : Pubkey → List Leg} {U satCap : Pubkey → Nat}
    (hiLe : i.toNat ≤ k.toNat) (hkLe : k.toNat ≤ 8) (hMLen : 6 + k.toNat ≤ metas.length)
    (hArgsFit : argsBuf.toNat + 32 ≤ ctxBuf.toNat) (hCtxMkt : ctxBuf.toNat + 40 ≤ mktArr.toNat)
    (hMktHi : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (hSpLo : (8 - i.toNat) * 3368 + 2300 ≤ s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ argsBuf.toNat) (hCtx1 : s.readU64 (ctxBuf + 8) = mktArr)
    (hCtx3 : s.readU64 (ctxBuf + 24) = k) (hCtx4 : s.readU64 (ctxBuf + 32) = argsBuf)
    (dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX) (left : Owned b ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (right : Owned b ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (hMkt : ∀ j : Nat, (hj : j < k.toNat) → Owned b ⟨6 + j, by omega⟩ Market.size MAGIC_MARKET)
    (hRd : ∀ j : Nat, i.toNat ≤ j → j < k.toNat →
      s.readU64 (mktArr + UInt64.ofNat (j * 8)) = b.slotPtr (6 + j))
    (hKeyRd : ∀ j : Nat, (hj : j < k.toNat) →
      readPubkey s (AccountView.keyPtr (b.slotPtr (6 + j))) = b.key ⟨6 + j, by omega⟩)
    (hOk : settleMatcherOffersLoop (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) ctxBuf i s = .ok () sEnd)
    (hWfT : ∀ j : UInt64, j.toNat < 8 → LegWellFormed progId c (Leg.read s (legPtrAt (b.dataPtr 1) j)))
    (hWfL : ∀ j : UInt64, j.toNat < 8 → LegWellFormed progId c (Leg.read s (legPtrAt (b.dataPtr 3) j)))
    (hMktPre : ∀ j (hj : j < k.toNat),
      MktDebtOk (Market.read s (b.dataPtr (6 + j)))
        (svmPflLegs (b.key ⟨6 + j, by omega⟩) s (b.dataPtr 1) ++
         svmPflLegs (b.key ⟨6 + j, by omega⟩) s (b.dataPtr 3) ++ ext (b.key ⟨6 + j, by omega⟩))
        (U (b.key ⟨6 + j, by omega⟩)))
    (hSatPre : ∀ j (hj : j < k.toNat),
      svmPflSat (b.key ⟨6 + j, by omega⟩) (Market.read s (b.dataPtr (6 + j))) s (b.dataPtr 1) +
      svmPflSat (b.key ⟨6 + j, by omega⟩) (Market.read s (b.dataPtr (6 + j))) s (b.dataPtr 3) ≤
      satCap (b.key ⟨6 + j, by omega⟩)) :
    (∀ j : UInt64, j.toNat < 8 → LegWellFormed progId c (Leg.read sEnd (legPtrAt (b.dataPtr 1) j))) ∧
    (∀ j : UInt64, j.toNat < 8 → LegWellFormed progId c (Leg.read sEnd (legPtrAt (b.dataPtr 3) j))) ∧
    (∀ j (hj : j < k.toNat),
      MktDebtOk (Market.read sEnd (b.dataPtr (6 + j)))
        (svmPflLegs (b.key ⟨6 + j, by omega⟩) sEnd (b.dataPtr 1) ++
         svmPflLegs (b.key ⟨6 + j, by omega⟩) sEnd (b.dataPtr 3) ++ ext (b.key ⟨6 + j, by omega⟩))
        (U (b.key ⟨6 + j, by omega⟩) + if i.toNat ≤ j then satCap (b.key ⟨6 + j, by omega⟩) else 0)) ∧
    (∀ mk M, (∀ j (hj : j < k.toNat), i.toNat ≤ j → mk ≠ b.key ⟨6 + j, by omega⟩) →
      (sideRaw SIDE_LONG (svmPflLegs mk sEnd (b.dataPtr 1)) = sideRaw SIDE_LONG (svmPflLegs mk s (b.dataPtr 1)) ∧
       sideRaw SIDE_SHORT (svmPflLegs mk sEnd (b.dataPtr 1)) = sideRaw SIDE_SHORT (svmPflLegs mk s (b.dataPtr 1)) ∧
       unrealLong M (svmPflLegs mk sEnd (b.dataPtr 1)) = unrealLong M (svmPflLegs mk s (b.dataPtr 1)) ∧
       unrealShort M (svmPflLegs mk sEnd (b.dataPtr 1)) = unrealShort M (svmPflLegs mk s (b.dataPtr 1))) ∧
      (sideRaw SIDE_LONG (svmPflLegs mk sEnd (b.dataPtr 3)) = sideRaw SIDE_LONG (svmPflLegs mk s (b.dataPtr 3)) ∧
       sideRaw SIDE_SHORT (svmPflLegs mk sEnd (b.dataPtr 3)) = sideRaw SIDE_SHORT (svmPflLegs mk s (b.dataPtr 3)) ∧
       unrealLong M (svmPflLegs mk sEnd (b.dataPtr 3)) = unrealLong M (svmPflLegs mk s (b.dataPtr 3)) ∧
       unrealShort M (svmPflLegs mk sEnd (b.dataPtr 3)) = unrealShort M (svmPflLegs mk s (b.dataPtr 3)))) := by
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHi64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  induction i using settleMatcherOffersLoop.induct generalizing s U with
  | case1 i hi8 ih =>
    have hiNat : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi8
    rw [settleMatcherOffersLoop, dite_eq_left hi8] at hOk
    svm_peel_body hOk
    rcases TypedTradeAndLiqSpecs.ifRun hOk with ⟨hik, hOk⟩ | ⟨hik, hOk⟩
    · have hikNat : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp (hCtx3 ▸ hik)
      have hI1 := LoopAuto.idx_succ_toNat hi8
      have hArgs32Lt : argsBuf.toNat + 32 ≤ STACK_MEM_HI.toNat := by omega
      have market := hMkt i.toNat hikNat
      svm_peel_body hOk
      rw [hCtx1, hCtx4, show i * 8 = UInt64.ofNat (i.toNat * 8) by simp, hRd i.toNat (Nat.le_refl _) hikNat] at hOk
      generalize s.readU8 (s.readU64 (ctxBuf + 0) + (2 + i * 18)) = mode at hOk
      obtain ⟨⟨price, qty⟩, s11, hVal, hOk⟩ := (bind_ok_iff ..).mp hOk
      obtain ⟨-, -, -, -, -, -, -, -, hs11⟩ := TypedTradeAndLiqSpecs.matcherLeg_valid hVal
      subst s11
      svm_symexec hOk 5
      have hPreMem16 : TypedTradeWire3.MemBelowBoundOr (argsBuf.toNat + 32) s s₅ (fun _ => False) := by
        change SymExec.MemBelowBoundOr _ _ _ _
        svm_frame_close
      have hSp16 := Nat.le_antisymm hstack.2 hstack.1
      have qfBase := owned_quad dex market left right (by simp +arith) (by simp) (by simp) (by simp +arith)
        (by simp +arith) (by simp)
      have ctxBase := owned_mktKeyCtx dex market left right
      have hQuad16 := MemBelowBoundOr.quad_unchanged qfBase hArgs32Lt hPreMem16
      have hKeyI5 : readPubkey s₅ (AccountView.keyPtr (b.slotPtr (6 + i.toNat))) = b.key ⟨6 + i.toNat, by omega⟩ :=
        (ctxBase.read_pres ((hPreMem16.to_memStackOr hArgs32Lt).weaken fun _ hf => hf.elim)).trans
          (hKeyRd i.toNat hikNat)
      have hKp5 : s₅.readU64 (argsBuf + TradeArgs.mktKeyOff) = AccountView.keyPtr (b.slotPtr (6 + i.toNat)) := by
        have h0 : TradeArgs.mktKeyOff.toNat = 0 := rfl
        have hOff : (argsBuf + TradeArgs.mktKeyOff).toNat = argsBuf.toNat := by
          rw [UInt64.toNat_add, h0, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
        have hDisj (off w : Ptr) (h1 : 8 ≤ off.toNat) (h2 : off.toNat + w.toNat ≤ 32) :
            spansDisjoint (argsBuf + TradeArgs.mktKeyOff) 8 (argsBuf + off) w := by
          have hAo : (argsBuf + off).toNat = argsBuf.toNat + off.toNat := by
            rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
          exact Or.inl (by
            change (argsBuf + TradeArgs.mktKeyOff).toNat + 8 ≤ (argsBuf + off).toNat
            omega)
        have hMem15 : MemBelowBoundOr 0 s₁ s₅
            (fun x => inSpan (argsBuf + 8) 8 x ∨ inSpan (argsBuf + 9) 1 x ∨
              inSpan (argsBuf + 16) 8 x ∨ inSpan (argsBuf + 24) 8 x) := by
          change SymExec.MemBelowBoundOr _ _ _ _
          svm_frame_close
        have hEq : s₅.readU64 (argsBuf + TradeArgs.mktKeyOff) = s₁.readU64 (argsBuf + TradeArgs.mktKeyOff) :=
          readU64_eq_of_mem_agree (by omega) fun x hx =>
            hMem15 x (not_or.mpr ⟨by omega, fun hw => by
              rcases hw with h1 | h2 | h3 | h4
              · exact not_inSpan_of_spansDisjoint (hDisj 8 8 (by decide) (by decide)) h1 hx
              · exact not_inSpan_of_spansDisjoint (hDisj 9 1 (by decide) (by decide)) h2 hx
              · exact not_inSpan_of_spansDisjoint (hDisj 16 8 (by decide) (by decide)) h3 hx
              · exact not_inSpan_of_spansDisjoint (hDisj 24 8 (by decide) (by decide)) h4 hx⟩)
        rw [hEq, hs₁, show TradeArgs.mktKeyOff = 0 from rfl]
        exact SvmState.readU64_writeU64_same _ _ _
      simp only [← Bool.cond_eq_ite (s.readU8 (s.readU64 (ctxBuf + 0) + (2 + i * 18 + 1)) != 0)] at hOk
      replace hOk := apply_ite (fun m : SolanaM Unit => m >>= _) (mode == 4) .. ▸ hOk
      obtain ⟨⟨⟩, corePost, run, hOk⟩ := (bind_ok_iff ..).mp hOk
      have hSp5Lo : 5600 ≤ s₅.stackSp.toNat := by
        have h1 : 1 ≤ 8 - i.toNat := by omega
        have h2 : 3368 ≤ (8 - i.toNat) * 3368 := by
          have := Nat.mul_le_mul_right 3368 h1
          simpa using this
        omega
      obtain ⟨q, _⟩ := tradeDispatch_spec _ qfBase ⟨by omega, by omega⟩ run
      have dCore := trade_dispatch_debt (pid := progId) (c := c) (mk := b.key ⟨6 + i.toNat, by omega⟩)
        _ qfBase ctxBase ⟨hSp5Lo, by omega⟩ hKp5 hKeyI5 run
      have dPre5 : TradeDebtStep progId c (b.key ⟨6 + i.toNat, by omega⟩)
          (b.dataPtr (6 + i.toNat)) (b.dataPtr 1) (b.dataPtr 3) s s₅ :=
        TradeDebtStep.of_pres
          (hQuad16.2.1 ▸ mktDebtFieldsEq_refl _)
          hQuad16.2.2.2.2.1 hQuad16.2.2.2.2.2.1 hstack.2
      have dStep := dPre5.trans dCore
      obtain ⟨_, _, hSatLe, hStPost, hOthT, hOthL⟩ := dStep.step
        (ext (b.key ⟨6 + i.toNat, by omega⟩)) (U (b.key ⟨6 + i.toNat, by omega⟩))
        ⟨hMktPre i.toNat hikNat, hWfT, hWfL⟩
      have hSpNext : (8 - (i + 1).toNat) * 3368 + 2300 ≤ s₅.stackSp.toNat - 3368 := by
        rw [hI1, Nat.sub_add_eq, Nat.sub_one_mul, hSp16]
        have h1 : 1 ≤ 8 - i.toNat := by omega
        have h2 : 3368 ≤ (8 - i.toNat) * 3368 := by
          have := Nat.mul_le_mul_right 3368 h1
          simpa using this
        omega
      have hTotMem : MemBelowBoundOr (argsBuf.toNat + 32) s corePost (b.inDirtyDataSlots [0, 6 + i.toNat, 1, 3]) :=
        (hPreMem16.weaken (Nat.le_refl _) (fun _ hF => False.elim hF)).trans_same
          (MemBelowBoundOr.weaken (by omega) (dataSlots_wall dex market left right) q.frame.mem)
      have hStackRd (p : UInt64) (off : Nat) (hLo : argsBuf.toNat + 32 ≤ p.toNat)
          (hHi : p.toNat + off + 8 ≤ STACK_MEM_HI.toNat) :
          corePost.readU64 (p + UInt64.ofNat off) = s.readU64 (p + UInt64.ofNat off) := by
        have hpo := u64_add_ofNat_toNat_noWrap (a := p) (k := off) (by omega)
        refine HandlerAuto.MemBelowBoundOr.readU64_eq_of_disj hTotMem (by omega) (by omega) fun x hx h => ?_
        obtain ⟨j, -, nd, hj⟩ := b.inDirtyDataSlots_sub_inDirtySlots h
        have := (b.slot_info nd).1
        simp only [inSpan, UInt64.reduceToNat] at hx
        unfold inSlotFull inSpanNat at hj
        omega
      have hKeyNext : ∀ j (hj : j < k.toNat),
          readPubkey corePost (AccountView.keyPtr (b.slotPtr (6 + j))) = b.key ⟨6 + j, by omega⟩ := fun j hj => by
        have ctxJ := owned_mktKeyCtx dex (hMkt j hj) left right
        have hM : MemStackOr s corePost (b.inDirtyDataSlots [0, 6 + i.toNat, 1, 3]) :=
          hTotMem.to_memStackOr hArgs32Lt
        have hEq : readPubkey corePost (AccountView.keyPtr (b.slotPtr (6 + j))) =
            readPubkey s (AccountView.keyPtr (b.slotPtr (6 + j))) := by
          refine readPubkey_eq_of_mem_agree ctxJ.nw fun x hx => hM x (not_or.mpr ⟨by
            have hLoJ : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr (b.slotPtr (6 + j))).toNat := ctxJ.lo
            unfold inSpanNat at hx
            omega, fun hd => ?_⟩)
          obtain ⟨slot, hSlMem, _, hInD⟩ := hd
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hSlMem
          have hDisjSlot {sIdx : Fin metas.length} {sz : UInt64} {mg : UInt32}
              (o : Owned b sIdx sz mg) (hE : slot.val = sIdx.val) : False := by
            have hEqS : slot = sIdx := Fin.ext hE
            rw [hEqS] at hInD
            obtain ⟨hGeJ, hNWJ, _⟩ := b.slot_info (hMkt j hj).nd
            obtain ⟨hGeS, hNWS, _⟩ := b.slot_info o.nd
            change ACC_MEM_LO.toNat ≤ (b.slotPtr (6 + j)).toNat at hGeJ
            change (b.slotPtr (6 + j)).toNat + 88 + (b.acct ⟨6 + j, by omega⟩).data.size +
              ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at hNWJ
            have hKeyOff : ABI.accKeyOffset.toNat = 8 := rfl
            have hKp : (AccountView.keyPtr (b.slotPtr (6 + j))).toNat = (b.slotPtr (6 + j)).toNat + 8 := by
              unfold AccountView.keyPtr
              rw [u64_add_toNat_noWrap (by omega), hKeyOff]
            have hDp : (b.dataPtr sIdx.val).toNat = (b.slotPtr sIdx.val).toNat + 88 :=
              dataPtr_toNat_of_lt (by omega)
            unfold inSpanNat at hx hInD
            by_cases heq : (⟨6 + j, by omega⟩ : Fin metas.length) = sIdx
            · rw [← heq] at hDp hInD
              rw [hDp] at hInD
              change (b.slotPtr (6 + j)).toNat + 88 ≤ x.toNat ∧ _ at hInD
              omega
            · have hDs := serializeTx_nonDup_disj_slots c metas signers ix progId b.hB
                (Nat.lt_of_lt_of_le (show 6 + j < metas.length by omega) b.hLen)
                (Nat.lt_of_lt_of_le sIdx.isLt b.hLen)
                (fun e => heq (Fin.ext e)) (b.hNonDup ⟨6 + j, by omega⟩ (hMkt j hj).nd) (b.hNonDup sIdx o.nd)
              change (b.slotPtr (6 + j)).toNat + 88 + (b.acct ⟨6 + j, by omega⟩).data.size +
                  ABI.maxPermittedDataIncrease.toNat ≤ (b.slotPtr sIdx.val).toNat ∨
                (b.slotPtr sIdx.val).toNat + 88 + (b.acct sIdx).data.size +
                  ABI.maxPermittedDataIncrease.toNat ≤ (b.slotPtr (6 + j)).toNat at hDs
              omega
          rcases hSlMem with e | e | e | e
          · exact hDisjSlot dex e
          · exact hDisjSlot market e
          · exact hDisjSlot left e
          · exact hDisjSlot right e
        exact hEq.trans (hKeyRd j hj)
      let U' : Pubkey → Nat := fun mk => U mk + if mk = b.key ⟨6 + i.toNat, by omega⟩ then satCap mk else 0
      have hMktNext : ∀ j (hj : j < k.toNat),
          MktDebtOk (Market.read corePost (b.dataPtr (6 + j)))
            (svmPflLegs (b.key ⟨6 + j, by omega⟩) corePost (b.dataPtr 1) ++
             svmPflLegs (b.key ⟨6 + j, by omega⟩) corePost (b.dataPtr 3) ++ ext (b.key ⟨6 + j, by omega⟩))
            (U' (b.key ⟨6 + j, by omega⟩)) := by
        intro j hj
        by_cases hji : j = i.toNat
        · subst j
          have hSat0 := hSatPre i.toNat hikNat
          simp only [U', ↓reduceIte]
          exact mktDebtOk_mono (by omega) hStPost.1
        · have hne : b.key ⟨6 + j, by omega⟩ ≠ b.key ⟨6 + i.toNat, by omega⟩ :=
            b.key_ne (fun e => hji (by simpa [Fin.ext_iff] using e)) (hMkt j hj).nd market.nd
          simp only [U', hne, ↓reduceIte, Nat.add_zero]
          have o := hMkt j hj
          have clean : ∀ x : Ptr, inSpanNat (b.dataPtr (6 + j)) Market.size.toNat x → corePost.mem x = s.mem x :=
            fun x hx => cleanSlotData b
              ((hTotMem.to_memStackOr hArgs32Lt).weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots)
              o.nd (by simp +arith [hji]) o.fits hx
          have hMeq := Market.read_eq_of_mem_agree (s1 := s) (s2 := corePost) (owned_valid o) fun x hx =>
            (clean x hx).symm
          rw [hMeq]
          exact mktDebtOk_of_otherMktEq hne hOthT hOthL (hMktPre j hj)
      have hSatNext : ∀ j (hj : j < k.toNat),
          svmPflSat (b.key ⟨6 + j, by omega⟩) (Market.read corePost (b.dataPtr (6 + j))) corePost (b.dataPtr 1) +
          svmPflSat (b.key ⟨6 + j, by omega⟩) (Market.read corePost (b.dataPtr (6 + j))) corePost (b.dataPtr 3) ≤
          satCap (b.key ⟨6 + j, by omega⟩) := by
        intro j hj
        by_cases hji : j = i.toNat
        · subst j
          exact Nat.le_trans hSatLe (hSatPre i.toNat hikNat)
        · have hne : b.key ⟨6 + j, by omega⟩ ≠ b.key ⟨6 + i.toNat, by omega⟩ :=
            b.key_ne (fun e => hji (by simpa [Fin.ext_iff] using e)) (hMkt j hj).nd market.nd
          have o := hMkt j hj
          have clean : ∀ x : Ptr, inSpanNat (b.dataPtr (6 + j)) Market.size.toNat x → corePost.mem x = s.mem x :=
            fun x hx => cleanSlotData b
              ((hTotMem.to_memStackOr hArgs32Lt).weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots)
              o.nd (by simp +arith [hji]) o.fits hx
          have hMeq := Market.read_eq_of_mem_agree (s1 := s) (s2 := corePost) (owned_valid o) fun x hx =>
            (clean x hx).symm
          rw [hMeq, (hOthT _ _ hne).2.2.2.2, (hOthL _ _ hne).2.2.2.2]
          exact hSatPre j hj
      obtain ⟨rWfT, rWfL, rMkt, rOth⟩ := ih (s := corePost) (U := U') (by omega)
        (Nat.le_trans hSpNext q.frame.stack.1) (Nat.le_trans q.frame.stack.2 (by omega))
        ((hStackRd ctxBuf 8 (by omega) (by omega)).trans hCtx1)
        ((hStackRd ctxBuf 24 (by omega) (by omega)).trans hCtx3)
        ((hStackRd ctxBuf 32 (by omega) (by omega)).trans hCtx4)
        dex left right hMkt
        (fun j hj1 hj2 => (hStackRd mktArr (j * 8) (by omega) (by omega)).trans (hRd j (by omega) hj2))
        hKeyNext hOk hStPost.2.1 hStPost.2.2 hMktNext hSatNext
      refine ⟨rWfT, rWfL, fun j hj => ?_, fun mk M hClean => ?_⟩
      · have hM := rMkt j hj
        by_cases hji : j = i.toNat
        · subst j
          have hNotLe : ¬ (i + 1).toNat ≤ i.toNat := by omega
          have hLe : i.toNat ≤ i.toNat := Nat.le_refl _
          simpa only [U', ↓reduceIte, hNotLe, Nat.add_zero, hLe] using hM
        · have hne : b.key ⟨6 + j, by omega⟩ ≠ b.key ⟨6 + i.toNat, by omega⟩ :=
            b.key_ne (fun e => hji (by simpa [Fin.ext_iff] using e)) (hMkt j hj).nd market.nd
          have hIff : (i + 1).toNat ≤ j ↔ i.toNat ≤ j := by omega
          simpa only [U', hne, ↓reduceIte, Nat.add_zero, hIff] using hM
      · have hneI : mk ≠ b.key ⟨6 + i.toNat, by omega⟩ := hClean i.toNat hikNat (Nat.le_refl _)
        have hSub := rOth mk M fun j hj hle => hClean j hj (by omega)
        have hT1 := hOthT mk M hneI
        have hL1 := hOthL mk M hneI
        exact ⟨⟨hSub.1.1.trans hT1.1, hSub.1.2.1.trans hT1.2.1,
          hSub.1.2.2.1.trans hT1.2.2.1, hSub.1.2.2.2.trans hT1.2.2.2.1⟩,
          ⟨hSub.2.1.trans hL1.1, hSub.2.2.1.trans hL1.2.1,
          hSub.2.2.2.1.trans hL1.2.2.1, hSub.2.2.2.2.trans hL1.2.2.2.1⟩⟩
    · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hOk
      have hiGe : k.toNat ≤ i.toNat := by
        have hNlt : ¬ i < k := fun hlt => hik (hCtx3.symm ▸ hlt)
        exact Nat.le_of_not_lt fun hlt => hNlt (UInt64.lt_iff_toNat_lt.mpr hlt)
      refine ⟨hWfT, hWfL, fun j hj => ?_, fun _ _ _ => ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩⟩
      have hNot : ¬ i.toNat ≤ j := by omega
      simpa only [hNot, ↓reduceIte, Nat.add_zero] using hMktPre j hj
  | case2 i hi8 =>
    rw [settleMatcherOffersLoop, dite_eq_right hi8] at hOk
    obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hOk
    have hiGe : 8 ≤ i.toNat := Nat.le_of_not_lt fun hlt => hi8 (UInt64.lt_iff_toNat_lt.mpr hlt)
    refine ⟨hWfT, hWfL, fun j hj => ?_, fun _ _ _ => ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩⟩
    have hNot : ¬ i.toNat ≤ j := by omega
    simpa only [hNot, ↓reduceIte, Nat.add_zero] using hMktPre j hj
#print axioms settleDebtLoop
end Percolator.Verify.TypedResolveDebtT4Loop
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveDebtT4Loop."
