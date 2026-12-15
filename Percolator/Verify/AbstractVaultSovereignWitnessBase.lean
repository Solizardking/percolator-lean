import Percolator.Verify.AbstractVaultSovereignWitnessCpi

/-!
Concrete Op 8 (`s8Init`) and Op 3 (`s3Cap`) witness state construction, `ConcOp8Valid`,
`ConcOp3Base`, and `absInit_eq` for `PercolatorVault` #191 Sovereign Exit.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultSovereignWitnessBase

open LeanSVM LeanSVM.AccountView LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.WireAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto Percolator Percolator.Core Percolator.PercolatorVault
open Percolator.OracleAmmMatcher Percolator.Verify.TypedVaultQueueNiFixture
open Percolator.Verify.AbstractVaultCancelUnlockedGuard Percolator.Verify.AbstractVaultCancelPendingGuard
open Percolator.Verify.TypedVaultWithdrawExists Percolator.Verify.TypedVaultWithdrawCpi
open Percolator.Verify.TypedVaultWithdrawFinal Percolator.Verify.TypedVaultWithdrawFull
open Percolator.Verify.TypedVaultCpiDischarge Percolator.Verify.AbstractInsAndVaultDelayedExit
open Percolator.Verify.AbstractVaultQueueLiveCfg Percolator.Verify.AbstractVaultQueueLiveFixture
open Percolator.Verify.AbstractVaultQueueLiveWdPremises Percolator.Verify.AbstractVaultQueueLiveWdCore
open Percolator.Verify.AbstractVaultSovereignModel Percolator.Verify.AbstractVaultSovereignNav
open Percolator.Verify.AbstractVaultSovereignConcState
open Percolator.Verify.AbstractVaultSovereignWitnessHdr Percolator.Verify.AbstractVaultSovereignWitnessCore
open Percolator.Verify.AbstractVaultSovereignWitnessCpi

def s8Init : SvmState := op8State 2002 1002 1000 0 20

def op8IxSlice : LeanSVM.ByteSlice :=
  ⟨op8Accs[4]! + ((AmmOff.size + ABI.accStrideRoundAdd) &&& ABI.align8Mask) + 8, 8⟩

def op8ProgPtr : Ptr := op8IxSlice.ptr + 8

def vaultInitRaw : VaultConcRaw where
  svmOp3 := s3Cap
  svmOp8 := s8Init
  coalitionWealth := 0
  op8Input := ACC_MEM_LO
  op8N := 5
  op8Ix := op8IxSlice
  op8ProgId := op8ProgPtr
  op8Vault := op8Accs[0]!
  op8VaultPfl := op8Accs[1]!
  op8VaultAuthPda := op8Accs[2]!
  op8MatcherProg := op8Accs[3]!
  op8AmmCtx := op8Accs[4]!
  wdInput := ACC_MEM_LO
  wdAccs := wdAccs
  wdIx := wdIxSlice
  wdProgId := wdProgPtr

theorem r64_VLo (off : UInt64) (ho : off.toNat + 8 ≤ 144) :
    s3Cap.readU64 (dataPtr wdAccs.vault + off) = wWdS0Flat.readU64 (dataPtr wdAccs.vault + off) := by
  have h144 : (144 : Nat) ≤ PvOff.size.toNat := by decide
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hAdd := wd_lay.mV.add_toNat (off := off) (by omega)
  have hV144 : (dataPtr wdAccs.vault).toNat + 144 ≤ (dataPtr wdAccs.vault + PvOff.depositCap).toNat := by
    decide +kernel
  exact s3Cap_r64 (inAccMem_sub wd_lay.mV (off := off) (w := 8) (by omega)) (av_of_disj (Or.inl (by omega)))

theorem r64_VHi (off : UInt64) (hLo : 152 ≤ off.toNat) (hHi : off.toNat + 8 ≤ PvOff.size.toNat) :
    s3Cap.readU64 (dataPtr wdAccs.vault + off) = wWdS0Flat.readU64 (dataPtr wdAccs.vault + off) := by
  have hAdd := wd_lay.mV.add_toNat (off := off) (by omega)
  have h152 : (dataPtr wdAccs.vault + PvOff.depositCap).toNat + 8 ≤ (dataPtr wdAccs.vault).toNat + 152 := by
    decide +kernel
  exact s3Cap_r64 (inAccMem_sub wd_lay.mV (off := off) (w := 8) hHi) (av_of_disj (Or.inr (by omega)))

private theorem op8_nc_nondup {a b len : Ptr}
    (hNd : s8Init.mem a = ABI.nonDupMarker)
    (hLen : s8Init.readU64 (a + ABI.accDataLenOffset) = len)
    (hNext : a + ((len + ABI.accStrideRoundAdd) &&& ABI.align8Mask) = b) :
    AccountView.nextCursor a s8Init = .ok b s8Init := by
  rw [AccountView.nextCursor_exact]
  simp only [hNd, ↓reduceIte, hLen, hNext]

private theorem op8_skip_step {c c' : Ptr} {rem : UInt64} (hNe : rem ≠ 0)
    (hNc : AccountView.nextCursor c s8Init = .ok c' s8Init) :
    Input.skipAccounts c rem s8Init = Input.skipAccounts c' (rem - 1) s8Init := by
  rw [Input.skipAccounts]
  simp only [hNe, ↓reduceDIte, Bind.bind, SolanaM.bind, hNc]

theorem s8_concOp8Valid : ConcOp8Valid vaultInitRaw := by
  have hNd : ∀ a ∈ [op8Accs[0]!, op8Accs[1]!, op8Accs[2]!, op8Accs[3]!, op8Accs[4]!],
      s8Init.readU8 a = ABI.nonDupMarker := by
    have hAll : [op8Accs[0]!, op8Accs[1]!, op8Accs[2]!, op8Accs[3]!, op8Accs[4]!].all
        (fun a => s8Init.readU8 a == ABI.nonDupMarker) = true := by decide +kernel
    exact fun a ha => beq_iff_eq.mp (List.all_eq_true.mp hAll a ha)
  have hC0 := op8_nc_nondup (hNd op8Accs[0]! (by simp)) (by decide +kernel)
    (by decide +kernel : op8Accs[0]! + ((PvOff.size + ABI.accStrideRoundAdd) &&& ABI.align8Mask) = op8Accs[1]!)
  have hC1 := op8_nc_nondup (hNd op8Accs[1]! (by simp)) (by decide +kernel)
    (by decide +kernel : op8Accs[1]! + ((PflOff.size + ABI.accStrideRoundAdd) &&& ABI.align8Mask) = op8Accs[2]!)
  have hC2 := op8_nc_nondup (hNd op8Accs[2]! (by simp)) (by decide +kernel)
    (by decide +kernel : op8Accs[2]! + (((0 : UInt64) + ABI.accStrideRoundAdd) &&& ABI.align8Mask) = op8Accs[3]!)
  have hC3 := op8_nc_nondup (hNd op8Accs[3]! (by simp)) (by decide +kernel)
    (by decide +kernel : op8Accs[3]! + (((0 : UInt64) + ABI.accStrideRoundAdd) &&& ABI.align8Mask) = op8Accs[4]!)
  have hC4 := op8_nc_nondup (hNd op8Accs[4]! (by simp)) (by decide +kernel)
    (rfl : op8Accs[4]! + ((AmmOff.size + ABI.accStrideRoundAdd) &&& ABI.align8Mask) =
      op8Accs[4]! + ((AmmOff.size + ABI.accStrideRoundAdd) &&& ABI.align8Mask))
  have hParse : Input.parseIxOnly ACC_MEM_LO s8Init = .ok (5, op8Accs[0]!, op8IxSlice, op8ProgPtr) s8Init := by
    have hN : s8Init.readU64 ACC_MEM_LO = 5 := by decide +kernel
    have hFst : Input.firstAccount ACC_MEM_LO = op8Accs[0]! := by decide +kernel
    have hIx : s8Init.readU64 (op8Accs[4]! + ((AmmOff.size + ABI.accStrideRoundAdd) &&& ABI.align8Mask)) = 8 := by
      decide +kernel
    unfold Input.parseIxOnly Input.numAccounts
    simp only [Bind.bind, SolanaM.bind, rawLoadU64, hN, hFst]
    rw [op8_skip_step (by decide) hC0, op8_skip_step (by decide) hC1, op8_skip_step (by decide) hC2,
      op8_skip_step (by decide) hC3, op8_skip_step (by decide) hC4]
    have h0 : Input.skipAccounts (op8Accs[4]! + ((AmmOff.size + ABI.accStrideRoundAdd) &&& ABI.align8Mask)) 0
        s8Init = .ok (op8Accs[4]! + ((AmmOff.size + ABI.accStrideRoundAdd) &&& ABI.align8Mask)) s8Init := by
      rw [Input.skipAccounts]
      simp only [↓reduceDIte, Pure.pure, SolanaM.pure]
    rw [show (5 - 1 - 1 - 1 - 1 - 1 : UInt64) = 0 from by decide, h0]
    simp only [hIx, Pure.pure, SolanaM.pure]
    rfl
  have hChk : (5 ≤ (5 : UInt64).toNat) ∧ (1 ≤ op8IxSlice.len.toNat) ∧
      (s8Init.readU8 op8IxSlice.ptr = 8) ∧
      (readPubkey s8Init (ownerPtr op8Accs[0]!) = readPubkey s8Init op8ProgPtr) ∧
      (s8Init.readU64 (op8Accs[0]! + ABI.accDataLenOffset) = PvOff.size) ∧
      (s8Init.readU32 (dataPtr op8Accs[0]! + PvOff.magic) = MAGIC_PVAULT) ∧
      (readPubkey s8Init (keyPtr op8Accs[3]!) = readPubkey s8Init (dataPtr op8Accs[0]! + PvOff.allowedMatcherProg)) ∧
      (readPubkey s8Init (keyPtr op8Accs[1]!) = readPubkey s8Init (dataPtr op8Accs[0]! + PvOff.vaultPortfolio)) ∧
      (readPubkey s8Init (ownerPtr op8Accs[1]!) = readPubkey s8Init (dataPtr op8Accs[0]! + PvOff.percProg)) ∧
      (s8Init.readU64 (op8Accs[1]! + ABI.accDataLenOffset) = PflOff.size) ∧
      (s8Init.readU32 (dataPtr op8Accs[1]! + PflOff.magic) = MAGIC_PORTFOLIO) ∧
      (readPubkey s8Init (dataPtr op8Accs[1]! + PflOff.owner) = readPubkey s8Init (keyPtr op8Accs[2]!)) ∧
      (readPubkey s8Init (ownerPtr op8Accs[4]!) = readPubkey s8Init (dataPtr op8Accs[0]! + PvOff.allowedMatcherProg)) ∧
      (s8Init.readU8 (op8Accs[4]! + ABI.accIsWritableOffset) ≠ 0) := by
    decide +kernel
  exact ⟨hParse, hChk.2.1, hChk.2.2.1, hC0, hC1, hC2, hC3, hChk.1, hNd, hChk.2.2.2.1, hChk.2.2.2.2.1,
    hChk.2.2.2.2.2.1, hChk.2.2.2.2.2.2.1, hChk.2.2.2.2.2.2.2.1, hChk.2.2.2.2.2.2.2.2.1,
    hChk.2.2.2.2.2.2.2.2.2.1, hChk.2.2.2.2.2.2.2.2.2.2.1, hChk.2.2.2.2.2.2.2.2.2.2.2.1,
    hChk.2.2.2.2.2.2.2.2.2.2.2.2.1, hChk.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem hL0_eq : wChain2Flat.accts (wWdMetas[0]'(by decide)).key =
    some (wAcct vVaultKey vVaultProg wVaultAfterReqData) := rfl

private theorem hL1_eq : wChain2Flat.accts (wWdMetas[1]'(by decide)).key =
    some (wAcct wLpARec vVaultProg wLpARecAfterReqData) := rfl

theorem s3Cap_pendRec : s3Cap.readU64 (dataPtr wdAccs.receipt + PvRecOff.pendingWithdrawShares) = 500 := by
  rw [s3Cap_r64 (by decide +kernel : inAccMem (dataPtr wdAccs.receipt + PvRecOff.pendingWithdrawShares) 8)
    (s3Cap_av_ge (by decide +kernel))]
  dsimp only [wdAccs]
  exact (wd_readU64 1 (by decide) hL1_eq PvRecOff.pendingWithdrawShares (by decide +kernel)).trans (by decide +kernel)

theorem s3Cap_totPend : s3Cap.readU64 (dataPtr wdAccs.vault + PvOff.totalPendingShares) = 1002 := by
  rw [r64_VHi PvOff.totalPendingShares (by decide) (by decide)]
  dsimp only [wdAccs]
  exact (wd_readU64 0 (by decide) hL0_eq PvOff.totalPendingShares (by decide +kernel)).trans (by decide +kernel)

theorem s3Cap_totSh : s3Cap.readU64 (dataPtr wdAccs.vault + PvOff.totalShares) = 2002 := by
  rw [r64_VHi PvOff.totalShares (by decide) (by decide)]
  dsimp only [wdAccs]
  exact (wd_readU64 0 (by decide) hL0_eq PvOff.totalShares (by decide +kernel)).trans (by decide +kernel)

theorem s3Cap_recSh : s3Cap.readU64 (dataPtr wdAccs.receipt + PvRecOff.shares) = 500 := by
  rw [s3Cap_r64 (by decide +kernel : inAccMem (dataPtr wdAccs.receipt + PvRecOff.shares) 8)
    (s3Cap_av_ge (by decide +kernel))]
  dsimp only [wdAccs]
  exact (wd_readU64 1 (by decide) hL1_eq PvRecOff.shares (by decide +kernel)).trans (by decide +kernel)

private theorem s3Cap_delay : s3Cap.readU64 (dataPtr wdAccs.vault + PvOff.withdrawDelaySlots) = 10 := by
  rw [r64_VHi PvOff.withdrawDelaySlots (by decide) (by decide)]
  dsimp only [wdAccs]
  exact (wd_readU64 0 (by decide) hL0_eq PvOff.withdrawDelaySlots (by decide +kernel)).trans (by decide +kernel)

private theorem s3Cap_ix1 : s3Cap.readU64 (wdIxSlice.ptr + 1) = 500 := by
  rw [s3Cap_r64 (by decide +kernel : inAccMem (wdIxSlice.ptr + 1) 8) (s3Cap_av_ge (by decide +kernel))]
  exact wd_ix_readU64_1

private theorem s3Cap_fitU : (s3Cap.readU64 (dataPtr wdAccs.receipt + PvRecOff.lastDepositSlot)).toNat +
    (s3Cap.readU64 (dataPtr wdAccs.vault + PvOff.lockupSlots)).toNat < 2 ^ 64 := by
  rw [s3Cap_r64 (by decide +kernel : inAccMem (dataPtr wdAccs.receipt + PvRecOff.lastDepositSlot) 8)
      (s3Cap_av_ge (by decide +kernel)), r64_VLo PvOff.lockupSlots (by decide)]
  exact wd_nav.fitU

private theorem s3Cap_lockAt : s3Cap.readU64 (dataPtr wdAccs.receipt + PvRecOff.lastDepositSlot) +
    s3Cap.readU64 (dataPtr wdAccs.vault + PvOff.lockupSlots) ≤
    s3Cap.readU64 (dataPtr wdAccs.receipt + PvRecOff.withdrawUnlockSlot) := by
  rw [s3Cap_r64 (by decide +kernel : inAccMem (dataPtr wdAccs.receipt + PvRecOff.lastDepositSlot) 8)
      (s3Cap_av_ge (by decide +kernel)), r64_VLo PvOff.lockupSlots (by decide),
    s3Cap_r64 (by decide +kernel : inAccMem (dataPtr wdAccs.receipt + PvRecOff.withdrawUnlockSlot) 8)
      (s3Cap_av_ge (by decide +kernel))]
  dsimp only [wdAccs]
  rw [wd_readU64 1 (by decide) hL1_eq PvRecOff.lastDepositSlot (by decide +kernel),
    wd_readU64 0 (by decide) hL0_eq PvOff.lockupSlots (by decide +kernel),
    wd_readU64 1 (by decide) hL1_eq PvRecOff.withdrawUnlockSlot (by decide +kernel)]
  decide +kernel

private theorem s3Cap_burn : B1HypFull wdAccs wdIxSlice s3Cap := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [s3Cap_ix1, s3Cap_totSh, s3Cap_recSh]
    decide
  · intro _
    rw [s3Cap_r64 (by decide +kernel : inAccMem (wdAccs.owner + ABI.accLamportsOffset) 8)
        (s3Cap_av_ge (by decide +kernel)),
      s3Cap_r64 (by decide +kernel : inAccMem (wdAccs.receipt + ABI.accLamportsOffset) 8)
        (s3Cap_av_ge (by decide +kernel))]
    exact wd_b1.fitL (by decide +kernel)
  · rw [s3Cap_r64 (by decide +kernel : inAccMem (dataPtr wdAccs.vaultPfl + PflOff.capital) 8)
        (s3Cap_av_ge (by decide +kernel)),
      s3Cap_r64 (by decide +kernel : inAccMem (dataPtr wdAccs.vaultPfl + PflOff.totalLockedMm) 8)
        (s3Cap_av_ge (by decide +kernel))]
    exact wd_b1.fit

private theorem s3Cap_disj10240 :
    ([wdAccs.dex, wdAccs.vaultPfl, wdAccs.vaultAuthPda, wdAccs.destTok, wdAccs.mint,
      wdAccs.dexVault, wdAccs.tokProg]).Pairwise fun x y =>
      x.toNat + 88 + (s3Cap.readU64 (x + ABI.accDataLenOffset)).toNat + 10240 ≤ y.toNat ∨
      y.toNat + 88 + (s3Cap.readU64 (y + ABI.accDataLenOffset)).toNat + 10240 ≤ x.toNat := by
  have hA := wd_acc_ptrs
  have hDl7 : ∀ a ∈ Seven wdAccs,
      s3Cap.readU64 (a + ABI.accDataLenOffset) = wWdS0Flat.readU64 (a + ABI.accDataLenOffset) := fun a ha =>
    s3Cap_r64 (inAccMem_sub (mem_hdrs a (List.mem_append_left _ ha)) (off := ABI.accDataLenOffset) (w := 8)
      (by decide)) (s3Cap_av_ge (by
        have hGe := ge_of_mem_seven (List.mem_append_left _ ha)
        have hAdd := (mem_hdrs a (List.mem_append_left _ ha)).add_toNat (off := ABI.accDataLenOffset) (by decide)
        omega))
  have hRaw : (Seven wdAccs).Pairwise fun x y =>
      x.toNat + 88 + (wWdS0Flat.readU64 (x + ABI.accDataLenOffset)).toNat + 10240 ≤ y.toNat ∨
      y.toNat + 88 + (wWdS0Flat.readU64 (y + ABI.accDataLenOffset)).toNat + 10240 ≤ x.toNat := by
    have hL4 := wd_dataLen 4 (by decide)
    have hL5 := wd_dataLen 5 (by decide)
    have hL6 := wd_dataLen 6 (by decide)
    have hL3 := wd_dataLen 3 (by decide)
    have hL7 := wd_dataLen 7 (by decide)
    have hL8 := wd_dataLen 8 (by decide)
    have hL9 := wd_dataLen 9 (by decide)
    simp only [Seven, wdAccs, List.pairwise_cons, List.Pairwise.nil, List.forall_mem_cons, List.mem_nil_iff,
      false_implies, implies_true, and_true, hL4, hL5, hL6, hL3, hL7, hL8, hL9]
    simp only [hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2.1, hA.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.1,
      hA.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.1]
    decide +kernel
  exact hRaw.imp_of_mem fun {x y} hx hy h => by
    rw [hDl7 x hx, hDl7 y hy]
    exact h

theorem s3Cap_concOp3Base : ConcOp3Base vaultInitRaw := by
  have hOp3 : s3Cap.readU8 wdIxSlice.ptr = 3 := by
    rw [s3Cap_r8 (by decide +kernel : inAccMem wdIxSlice.ptr 1) (s3Cap_av_ge (by decide +kernel))]
    exact wd_ix_readU8_0
  have hAl : s3Cap.stackSp.toNat % 8 = 0 := by
    change wWdS0Flat.stackSp.toNat % 8 = 0
    decide
  have hPendLe : (s3Cap.readU64 (dataPtr wdAccs.receipt + PvRecOff.pendingWithdrawShares)).toNat ≤
      (s3Cap.readU64 (dataPtr wdAccs.vault + PvOff.totalPendingShares)).toNat := by
    simp only [s3Cap_pendRec, s3Cap_totPend]
    decide
  have hS3 : vaultInitRaw.svmOp3 = s3Cap := rfl
  have hAccs : vaultInitRaw.wdAccs = wdAccs := rfl
  have hIx : vaultInitRaw.wdIx = wdIxSlice := rfl
  have hProg : vaultInitRaw.wdProgId = wdProgPtr := rfl
  have hIn : vaultInitRaw.wdInput = ACC_MEM_LO := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [hS3, hAccs] at *
  · exact s3Cap_delay ▸ (by decide)
  · exact s3Cap_pendRec ▸ (by decide)
  · rw [hIx]
    exact s3Cap_ix1.trans s3Cap_pendRec.symm
  · rw [hIx]
    exact hOp3
  · rw [hIn, hIx, hProg]
    exact s3Cap_hdr
  · exact s3Cap_room
  · exact hAl
  · rw [hIx]
    exact wd_lay
  · exact s3Cap_fitU
  · exact s3Cap_lockAt
  · exact Or.inl s3Cap_fresh.flat
  · exact hPendLe
  · exact s3Cap_fresh
  · rw [hIx]
    exact s3Cap_burn
  · exact s3Cap_balances
  · intro _
    exact s3Cap_pay
  · intro _
    rw [hIx]
    exact s3Cap_flatPay
  · exact s3Cap_hnd
  · exact s3Cap_disj10240

end Percolator.Verify.AbstractVaultSovereignWitnessBase

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultSovereignWitnessBase."
