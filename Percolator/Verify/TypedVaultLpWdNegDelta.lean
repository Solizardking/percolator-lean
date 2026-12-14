import Percolator.Verify.TypedVaultLpCoreFrame
import LeanSVM.Verify.Hygiene

/-!
Bytewise-frame builder for `NegativeCollateralDelta` from post-CPI `lpPfl` readback
(Issue #150, Astra 6.3 P0 & P1 #4).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpWdNegDelta

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedOpenOwnerScopedNi
open Percolator.Verify.TypedVaultLpCoreFrame

private theorem byteArrayRead_eq_of_off {a b : ByteArray} {off : Nat}
    (hSzA : a.size = PflOff.size.toNat) (hSzB : b.size = PflOff.size.toNat)
    (hByte : ∀ k, k < PflOff.size.toNat → (k < PflOff.capital.toNat ∨ PflOff.capital.toNat + 8 ≤ k) →
      byteArrayRead a k = byteArrayRead b k)
    (hOut : off < PflOff.capital.toNat ∨ PflOff.capital.toNat + 8 ≤ off) :
    byteArrayRead a off = byteArrayRead b off := by
  by_cases hLt : off < PflOff.size.toNat
  · exact hByte off hLt hOut
  · simp only [byteArrayRead, show ¬ off < a.size by omega, show ¬ off < b.size by omega, ↓reduceDIte]

private theorem u32_eq_of_off {a b : ByteArray} {off : Nat}
    (hSzA : a.size = PflOff.size.toNat) (hSzB : b.size = PflOff.size.toNat)
    (hByte : ∀ k, k < PflOff.size.toNat → (k < PflOff.capital.toNat ∨ PflOff.capital.toNat + 8 ≤ k) →
      byteArrayRead a k = byteArrayRead b k)
    (hOut : off + 4 ≤ PflOff.capital.toNat ∨ PflOff.capital.toNat + 8 ≤ off) :
    byteArrayReadU32 a off = byteArrayReadU32 b off := by
  unfold byteArrayReadU32
  repeat rw [byteArrayRead_eq_of_off hSzA hSzB hByte (by omega)]

theorem u64_eq_of_off {a b : ByteArray} {off : Nat}
    (hSzA : a.size = PflOff.size.toNat) (hSzB : b.size = PflOff.size.toNat)
    (hByte : ∀ k, k < PflOff.size.toNat → (k < PflOff.capital.toNat ∨ PflOff.capital.toNat + 8 ≤ k) →
      byteArrayRead a k = byteArrayRead b k)
    (hOut : off + 8 ≤ PflOff.capital.toNat ∨ PflOff.capital.toNat + 8 ≤ off) :
    byteArrayReadU64 a off = byteArrayReadU64 b off := by
  unfold byteArrayReadU64
  rw [u32_eq_of_off hSzA hSzB hByte (by omega), u32_eq_of_off hSzA hSzB hByte (by omega)]

private theorem pubkey_eq_of_off {a b : ByteArray} {off : Nat}
    (hSzA : a.size = PflOff.size.toNat) (hSzB : b.size = PflOff.size.toNat)
    (hByte : ∀ k, k < PflOff.size.toNat → (k < PflOff.capital.toNat ∨ PflOff.capital.toNat + 8 ≤ k) →
      byteArrayRead a k = byteArrayRead b k)
    (hOut : off + 32 ≤ PflOff.capital.toNat ∨ PflOff.capital.toNat + 8 ≤ off) :
    byteArrayReadPubkey a off = byteArrayReadPubkey b off := by
  unfold byteArrayReadPubkey
  rw [u64_eq_of_off hSzA hSzB hByte (by omega), u64_eq_of_off hSzA hSzB hByte (by omega),
    u64_eq_of_off hSzA hSzB hByte (by omega), u64_eq_of_off hSzA hSzB hByte (by omega)]

/-- Constructs `NegativeCollateralDelta prePfl postPfl payout` from bytewise equality outside
`PflOff.capital`, exact capital debit, and the post-debit IM bound. -/
theorem negativeCollateralDelta_of_bytes {prePfl postPfl : ChainAcct} {payout : UInt64}
    (hPos : 0 < payout.toNat) (hCapLe : payout.toNat ≤ (pflOf prePfl).capital.toNat)
    (hOwn : postPfl.owner = prePfl.owner)
    (hSzPre : prePfl.data.size = PflOff.size.toNat)
    (hSzPost : postPfl.data.size = PflOff.size.toNat)
    (hCapRd : (pflOf postPfl).capital = (pflOf prePfl).capital - payout)
    (hByte : ∀ k, k < PflOff.size.toNat → (k < PflOff.capital.toNat ∨ PflOff.capital.toNat + 8 ≤ k) →
      byteArrayRead postPfl.data k = byteArrayRead prePfl.data k)
    (hIm : (pflOf postPfl).totalIm.toNat ≤
      (pflOf postPfl).capital.toNat + (pflOf postPfl).totalLockedMm.toNat) :
    NegativeCollateralDelta prePfl postPfl payout := by
  have hHdrEq : pflOf postPfl = { pflOf prePfl with capital := (pflOf prePfl).capital - payout } := by
    have hC : byteArrayReadU64 postPfl.data PortfolioHeader.capitalOff.toNat =
        byteArrayReadU64 prePfl.data PortfolioHeader.capitalOff.toNat - payout := hCapRd
    simp only [pflOf, PortfolioHeader.readBytes, hC]
    congr 1
    · exact u32_eq_of_off hSzPost hSzPre hByte (by decide)
    · exact byteArrayRead_eq_of_off hSzPost hSzPre hByte (by decide)
    · exact u64_eq_of_off hSzPost hSzPre hByte (by decide)
    · exact u64_eq_of_off hSzPost hSzPre hByte (by decide)
    · exact pubkey_eq_of_off hSzPost hSzPre hByte (by decide)
    · exact pubkey_eq_of_off hSzPost hSzPre hByte (by decide)
    · exact u64_eq_of_off hSzPost hSzPre hByte (by decide)
    · exact u64_eq_of_off hSzPost hSzPre hByte (by decide)
    · exact pubkey_eq_of_off hSzPost hSzPre hByte (by decide)
  have hLegsEq : ∀ j : Fin 8, legOf postPfl j = legOf prePfl j := fun j => by
    unfold legOf TypedStructArray.readSlotBytes sliceBytes
    apply congrArg (fun f => portfolioLayout.elem.readBytes (ByteArray.mk (Array.ofFn f)))
    funext i
    have hOff : portfolioLayout.slotOffNat j.val = 144 + j.val * 104 := rfl
    have hElem : portfolioLayout.elem.size.toNat = 104 := rfl
    have hSzP : PflOff.size.toNat = 976 := rfl
    have hK104 : i.val < 104 := hElem ▸ i.isLt
    exact hByte (portfolioLayout.slotOffNat j.val + i.val) (by omega) (by
      have : PflOff.capital.toNat = 88 := rfl
      omega)
  exact ⟨hPos, hCapLe, hOwn, hSzPost.trans hSzPre.symm, hHdrEq,
    by rw [hCapRd, u64_sub_toNat_noWrap hCapLe], hLegsEq, hIm⟩

#print axioms u64_eq_of_off
#print axioms negativeCollateralDelta_of_bytes

end Percolator.Verify.TypedVaultLpWdNegDelta

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpWdNegDelta."
