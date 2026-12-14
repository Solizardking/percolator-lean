import Percolator.Verify.TypedBufDelayedExitWdEnd
import LeanSVM.Verify.Hygiene

/-!
# Concrete LP B Buffer Inputs & Frame Helpers (Issue #167)

Instantiates `BufWdInputs` on `bChain1` for LP B's intervening `Withdraw(100)` (`kind = 1`) and
provides byte-frame and `AgaveTxBounds` transport lemmas for `snap3.chain`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedBufDelayedExitWitnessLpB

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.InsuranceModule
  Percolator.Verify.TypedInsDelayedExitFixture Percolator.Verify.TypedInsDelayedExitStepsA
  Percolator.Verify.TypedBufDelayedExitFixture Percolator.Verify.TypedBufDelayedExitWdSlots

private theorem lpB_p0_f :
    let d := fPoolData 1 254 2000
    d.size = 168 ∧ byteArrayReadU32 d InsPoolOff.magic.toNat = MAGIC_INS_POOL ∧
    byteArrayRead d InsPoolOff.poolKind.toNat = 1 ∧ byteArrayRead d InsPoolOff.bump.toNat = 254 ∧
    byteArrayReadU64 d InsPoolOff.cooldownSlots.toNat = 0 ∧
    byteArrayReadU64 d InsPoolOff.totalShares.toNat = 2000 ∧
    byteArrayReadPubkey d InsPoolOff.percolatorProg.toNat = fCoreProg ∧
    byteArrayReadPubkey d InsPoolOff.dex.toNat = fDexKey ∧
    byteArrayReadPubkey d InsPoolOff.market.toNat = fMktKey ∧
    byteArrayReadPubkey d InsPoolOff.quoteMint.toNat = fMintKey ∧
    byteArrayReadU64 d InsPoolOff.withdrawDelaySlots.toNat = 2800 ∧
    byteArrayReadU64 d InsPoolOff.marketId.toNat = 7 := by decide +kernel

private theorem lpB_p1_f :
    bRecB0Data.size = 136 ∧ byteArrayReadU32 bRecB0Data InsRecOff.magic.toNat = MAGIC_INS_RECPT ∧
    byteArrayReadPubkey bRecB0Data InsRecOff.pool.toNat = fBufPool ∧
    byteArrayReadPubkey bRecB0Data InsRecOff.owner.toNat = fOwnerB ∧
    byteArrayReadU64 bRecB0Data InsRecOff.shares.toNat = 500 ∧
    byteArrayReadU64 bRecB0Data InsRecOff.pendingWithdrawShares.toNat = 100 ∧
    byteArrayReadU64 bRecB0Data InsRecOff.withdrawUnlockSlot.toNat = 2900 ∧
    byteArrayReadU64 bRecB0Data InsRecOff.exitCapPayout.toNat = 200 := by decide +kernel

private theorem lpB_p3_f :
    let d := bDexData 6000 4000
    d.size = 136 ∧ byteArrayReadU32 d DexOff.magic.toNat = MAGIC_DEX ∧
    byteArrayRead d DexOff.decimals.toNat = 6 ∧
    byteArrayReadPubkey d DexOff.quoteMint.toNat = fMintKey ∧
    byteArrayReadPubkey d DexOff.vaultPda.toNat = fVaultKey ∧
    byteArrayRead d DexOff.vaultBump.toNat = 255 ∧
    byteArrayReadU64 d DexOff.totalBuffer.toNat = 4000 ∧
    byteArrayReadU64 d DexOff.vaultBalance.toNat = 6000 := by decide +kernel

private theorem lpB_p4_f :
    let d := bMktData 4000
    d.size = 464 ∧ byteArrayReadU32 d MktOff.magic.toNat = MAGIC_MARKET ∧
    byteArrayReadU64 d MktOff.marketId.toNat = 7 ∧
    byteArrayReadPubkey d MktOff.dex.toNat = fDexKey ∧
    byteArrayReadU64 d MktOff.buffer.toNat = 4000 ∧
    byteArrayReadPubkey d MktOff.bufferAuth.toNat = fBufPool := by decide +kernel

private theorem lpB_tok_f :
    let d5 := fTokData fOwnerB 5000
    let d7 := fTokData fVaultKey 10000
    (d5.size = 165 ∧ byteArrayReadPubkey d5 0 = fMintKey ∧ byteArrayReadU64 d5 64 = 5000 ∧
      byteArrayRead d5 108 = 1 ∧ byteArrayReadU32 d5 109 = 0) ∧
    (d7.size = 165 ∧ byteArrayReadPubkey d7 0 = fMintKey ∧ byteArrayReadPubkey d7 32 = fVaultKey ∧
      byteArrayReadU64 d7 64 = 10000 ∧ byteArrayReadU32 d7 72 = 0 ∧
      byteArrayRead d7 108 = 1 ∧ byteArrayReadU32 d7 109 = 0) := by decide +kernel

private theorem lpB_accts :
    bChain1.accts fBufPool = some (wAcct fBufPool fModProg (fPoolData 1 254 2000)) ∧
    bChain1.accts fRecB = some (wAcct fRecB fModProg bRecB0Data) ∧
    bChain1.accts fOwnerB = some (wAcct fOwnerB systemProgId .empty) ∧
    bChain1.accts fDexKey = some (wAcct fDexKey fCoreProg (bDexData 6000 4000)) ∧
    bChain1.accts fMktKey = some (wAcct fMktKey fCoreProg (bMktData 4000)) ∧
    bChain1.accts fSrcB = some (wAcct fSrcB splTokenProgId (fTokData fOwnerB 5000)) ∧
    bChain1.accts fMintKey = some (wAcct fMintKey splTokenProgId fMintData) ∧
    bChain1.accts fVaultKey = some (wAcct fVaultKey splTokenProgId (fTokData fVaultKey 10000)) ∧
    bChain1.accts splTokenProgId = some (wAcct splTokenProgId systemProgId .empty) ∧
    bChain1.accts fCoreProg = some (wAcct fCoreProg systemProgId .empty) :=
  ⟨acctEqB_eq (by decide +kernel), acctEqB_eq (by decide +kernel), acctEqB_eq (by decide +kernel),
   acctEqB_eq (by decide +kernel), acctEqB_eq (by decide +kernel), acctEqB_eq (by decide +kernel),
   acctEqB_eq (by decide +kernel), acctEqB_eq (by decide +kernel), acctEqB_eq (by decide +kernel),
   acctEqB_eq (by decide +kernel)⟩

def lpB_bufWdInputs :
    BufWdInputs bChain1 bMetasB bSgB bIxB fRecB fOwnerB fSrcB
      4000 2000 4000 6000 5000 10000 100 500 100 2900 200 200 where
  bounds := bBoundsB0
  metasEq := rfl
  sgEq := rfl
  ixEq := rfl
  keysNodup := by decide +kernel
  p0 := wAcct fBufPool fModProg (fPoolData 1 254 2000)
  p1 := wAcct fRecB fModProg bRecB0Data
  p2 := wAcct fOwnerB systemProgId .empty
  p3 := wAcct fDexKey fCoreProg (bDexData 6000 4000)
  p4 := wAcct fMktKey fCoreProg (bMktData 4000)
  p5 := wAcct fSrcB splTokenProgId (fTokData fOwnerB 5000)
  p6 := wAcct fMintKey splTokenProgId fMintData
  p7 := wAcct fVaultKey splTokenProgId (fTokData fVaultKey 10000)
  p8 := wAcct splTokenProgId systemProgId .empty
  p9 := wAcct fCoreProg systemProgId .empty
  a0 := lpB_accts.1
  a1 := lpB_accts.2.1
  a2 := lpB_accts.2.2.1
  a3 := lpB_accts.2.2.2.1
  a4 := lpB_accts.2.2.2.2.1
  a5 := lpB_accts.2.2.2.2.2.1
  a6 := lpB_accts.2.2.2.2.2.2.1
  a7 := lpB_accts.2.2.2.2.2.2.2.1
  a8 := lpB_accts.2.2.2.2.2.2.2.2.1
  a9 := lpB_accts.2.2.2.2.2.2.2.2.2
  p0Own := rfl
  p0Sz := lpB_p0_f.1
  p0Mag := lpB_p0_f.2.1
  p0Kind := lpB_p0_f.2.2.1
  p0Bump := lpB_p0_f.2.2.2.1
  p0Cd := lpB_p0_f.2.2.2.2.1
  p0Tot := lpB_p0_f.2.2.2.2.2.1
  p0Core := lpB_p0_f.2.2.2.2.2.2.1
  p0Dex := lpB_p0_f.2.2.2.2.2.2.2.1
  p0Mkt := lpB_p0_f.2.2.2.2.2.2.2.2.1
  p0Mint := lpB_p0_f.2.2.2.2.2.2.2.2.2.1
  p0Delay := lpB_p0_f.2.2.2.2.2.2.2.2.2.2.1
  p0MId := lpB_p0_f.2.2.2.2.2.2.2.2.2.2.2
  p1Own := rfl
  p1Sz := lpB_p1_f.1
  p1Mag := lpB_p1_f.2.1
  p1Pool := lpB_p1_f.2.2.1
  p1Owner := lpB_p1_f.2.2.2.1
  p1Sh := lpB_p1_f.2.2.2.2.1
  p1Pend := lpB_p1_f.2.2.2.2.2.1
  p1Unl := lpB_p1_f.2.2.2.2.2.2.1
  p1Cap := lpB_p1_f.2.2.2.2.2.2.2
  p2Sz := rfl
  p3Own := rfl
  p3Sz := lpB_p3_f.1
  p3Mag := lpB_p3_f.2.1
  p3Dec := lpB_p3_f.2.2.1
  p3Mint := lpB_p3_f.2.2.2.1
  p3Vlt := lpB_p3_f.2.2.2.2.1
  p3VBump := lpB_p3_f.2.2.2.2.2.1
  p3Buf := lpB_p3_f.2.2.2.2.2.2.1
  p3VBal := lpB_p3_f.2.2.2.2.2.2.2
  p4Own := rfl
  p4Sz := lpB_p4_f.1
  p4Mag := lpB_p4_f.2.1
  p4MId := lpB_p4_f.2.2.1
  p4Dex := lpB_p4_f.2.2.2.1
  p4Buf := lpB_p4_f.2.2.2.2.1
  p4Auth := lpB_p4_f.2.2.2.2.2
  p5Own := rfl
  p5Sz := lpB_tok_f.1.1
  p5Mint := lpB_tok_f.1.2.1
  p5Bal := lpB_tok_f.1.2.2.1
  p5Init := lpB_tok_f.1.2.2.2.1
  p5NN := lpB_tok_f.1.2.2.2.2
  p6Eq := rfl
  p7Own := rfl
  p7Sz := lpB_tok_f.2.1
  p7Mint := lpB_tok_f.2.2.1
  p7Auth := lpB_tok_f.2.2.2.1
  p7Bal := lpB_tok_f.2.2.2.2.1
  p7Del := lpB_tok_f.2.2.2.2.2.1
  p7Init := lpB_tok_f.2.2.2.2.2.2.1
  p7NN := lpB_tok_f.2.2.2.2.2.2.2
  p8Sz := rfl
  p9Sz := rfl
  burnOk := Or.inl rfl
  burnPos := by decide
  burnLeCur := by decide
  curLeTot := by decide
  totPos := by decide
  pendPos := by decide
  burnLePend := by decide
  matured := by decide
  payEq := by decide
  payPos := by decide
  payLeCash := by decide
  payLeDexBuf := by decide
  payLeDexVlt := by decide
  payLeVlt := by decide
  destNoWrap := by decide

theorem rdU64_eq_of_frame {d1 d2 : ByteArray} {off : Nat} (ho : off + 8 ≤ 168)
    (hOut : off + 8 ≤ 16 ∨ 24 ≤ off)
    (hFr : ∀ d < 168, d < 16 ∨ 24 ≤ d → byteArrayRead d2 d = byteArrayRead d1 d) :
    byteArrayReadU64 d2 off = byteArrayReadU64 d1 off := by
  unfold byteArrayReadU64 byteArrayReadU32
  have hB (k : Nat) (hk : k < 8) : byteArrayRead d2 (off + k) = byteArrayRead d1 (off + k) :=
    hFr (off + k) (by omega) (by omega)
  have h0 := hB 0 (by decide)
  have h1 := hB 1 (by decide)
  have h2 := hB 2 (by decide)
  have h3 := hB 3 (by decide)
  have h4 := hB 4 (by decide)
  have h5 := hB 5 (by decide)
  have h6 := hB 6 (by decide)
  have h7 := hB 7 (by decide)
  simp only [Nat.add_zero] at h0
  rw [show off + 4 + 1 = off + 5 by omega, show off + 4 + 2 = off + 6 by omega,
    show off + 4 + 3 = off + 7 by omega, h0, h1, h2, h3, h4, h5, h6, h7]

theorem rdPk_eq_of_frame {d1 d2 : ByteArray} {off : Nat} (ho : off + 32 ≤ 168)
    (hOut : 24 ≤ off)
    (hFr : ∀ d < 168, d < 16 ∨ 24 ≤ d → byteArrayRead d2 d = byteArrayRead d1 d) :
    byteArrayReadPubkey d2 off = byteArrayReadPubkey d1 off := by
  unfold byteArrayReadPubkey
  rw [rdU64_eq_of_frame (by omega) (Or.inr (by omega)) hFr,
    rdU64_eq_of_frame (by omega) (Or.inr (by omega)) hFr,
    rdU64_eq_of_frame (by omega) (Or.inr (by omega)) hFr,
    rdU64_eq_of_frame (by omega) (Or.inr (by omega)) hFr]

theorem bSnap3_bounds_of_sizes {c3 : Chain}
    (hSzEq : ∀ m ∈ bMetasW, (c3.acctOrEmpty m.key).data.size =
      (bChain1.acctOrEmpty m.key).data.size) :
    AgaveTxBounds c3 bMetasW bSgW bIxW := by
  have hBaseB : AgaveTxBounds bChain1 bMetasW bSgW bIxW :=
    ⟨by decide, fun m _ => bStride_of_all (by decide +kernel) m.key, by decide +kernel⟩
  refine ⟨hBaseB.1, fun m hm => by rw [hSzEq m hm]
                                   exact hBaseB.2.1 m hm, ?_⟩
  have hTotEq : totalAccsBytes (txAccSpecs c3 bMetasW bSgW) =
      totalAccsBytes (txAccSpecs bChain1 bMetasW bSgW) := by
    unfold txAccSpecs
    have hSp : ∀ (seen : List Pubkey) (ms : List TxAccMeta), (∀ m ∈ ms, m ∈ bMetasW) →
        (txAccSpecsAux c3 bMetasW bSgW seen ms).map (fun s => (s.isDup, s.dataLen)) =
        (txAccSpecsAux bChain1 bMetasW bSgW seen ms).map (fun s => (s.isDup, s.dataLen)) := by
      intro seen ms
      induction ms generalizing seen with
      | nil =>
        intro _
        rfl
      | cons m rest ih =>
        intro hSub
        unfold txAccSpecsAux
        cases hIdx : findKeyIdx m.key seen.reverse with
        | some idx =>
          simp only [hIdx, List.map_cons, List.cons.injEq, true_and]
          exact ih (m.key :: seen) (fun x hx => hSub x (List.Mem.tail _ hx))
        | none =>
          simp only [hIdx, List.map_cons, List.cons.injEq, Prod.mk.injEq, true_and]
          exact ⟨congrArg UInt64.ofNat (hSzEq m (hSub m (List.Mem.head _))),
            ih (m.key :: seen) (fun x hx => hSub x (List.Mem.tail _ hx))⟩
    have hSum : ∀ (xs ys : List SerializedAccSpec),
        xs.map (fun s => (s.isDup, s.dataLen)) = ys.map (fun s => (s.isDup, s.dataLen)) →
        totalAccsBytes xs = totalAccsBytes ys := by
      intro xs
      induction xs with
      | nil =>
        intro ys h
        cases ys with
        | nil => rfl
        | cons _ _ => cases h
      | cons x xr ih =>
        intro ys h
        cases ys with
        | nil => cases h
        | cons y yr =>
          simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
          have hSt : x.stride = y.stride := by
            unfold SerializedAccSpec.stride
            rw [h.1.1, h.1.2]
          unfold totalAccsBytes
          simp only [List.length_cons, accOffsetNat, hSt]
          exact congrArg (y.stride.toNat + ·) (ih yr h.2)
    exact hSum _ _ (hSp [] bMetasW (fun _ h => h))
  rw [hTotEq]
  exact hBaseB.2.2

#print axioms lpB_bufWdInputs
#print axioms bSnap3_bounds_of_sizes

end Percolator.Verify.TypedBufDelayedExitWitnessLpB

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedBufDelayedExitWitnessLpB."
