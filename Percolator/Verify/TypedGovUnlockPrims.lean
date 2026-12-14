import Percolator.Verify.TypedGovUnlockLayout

/-!
# Shared Constructive Execution Primitives for Governance Bundles

Small monadic stepping combinators (`bind_step`, `req_step`), `getClockSlot` metadata
preservation, and bundle-level account-check success lemmas (`requireNonDup_bundle`,
`checkRec_bundle`, `checkTokenProg_bundle`, `checkUserSplAccount_bundle`).
-/

namespace Percolator.Verify.TypedGovUnlockPrims

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.FrameAuto
open Percolator Percolator.GovernanceModule
open Percolator.Verify.TypedGovUnlockLayout

theorem bind_step {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {a : α} {b : β} {s s1 s2 : SvmState}
    (h1 : m s = .ok a s1) (h2 : f a s1 = .ok b s2) : (m >>= f) s = .ok b s2 := by
  simp [Bind.bind, SolanaM.bind, h1, h2]

theorem req_step {β : Type} {c : Bool} {err : UInt64} {f : Unit → SolanaM β}
    {b : β} {s s2 : SvmState} (hc : c = true) (h2 : f () s = .ok b s2) :
    (SolanaM.require c err >>= f) s = .ok b s2 :=
  bind_step (by simp [SolanaM.require, SolanaM.pure, hc]) h2

theorem getClockSlot_meta (s : SvmState) (hSp : s.stackSp = STACK_MEM_HI) :
    ∃ s', getClockSlot s = .ok s.slot s' ∧
      s'.stackSp = STACK_MEM_HI - 40 ∧ s'.cpiHandler = s.cpiHandler ∧
      s'.txDataAllocated = s.txDataAllocated ∧ s'.callerProgramId = s.callerProgramId ∧
      s'.callerSlotPrivileges = s.callerSlotPrivileges ∧ s'.cpiBaselineMem = s.cpiBaselineMem ∧
      s'.linkedCalleeProgs = s.linkedCalleeProgs ∧ MemStackOr s s' (fun _ => False) := by
  have hAlign : ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by decide
  have hSubNe : ((STACK_MEM_HI - 40 : UInt64) == 0) = false := by decide
  have hCond : (decide ((STACK_MEM_HI - 40 : UInt64).toNat ≥ ACC_MEM_LO.toNat) ||
      ((STACK_MEM_HI - 40 : UInt64).toNat % 8 != 0)) = false := by decide
  obtain ⟨s', hOk, _, hFr⟩ := getClockSlot_succeeds s (hSp ▸ by decide) (hSp ▸ by decide)
    (hSp ▸ by decide) (hSp ▸ by decide)
  have hRun := hOk
  unfold getClockSlot stackAlloc rawStackAlloc getClock sysGetClock rawLoadU64 SolanaM.require at hRun
  simp only [Bind.bind, SolanaM.bind, SolanaM.pure, hSp, hAlign, hSubNe, hCond,
    Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hRun
  have hSame := (SvmStep.ok.inj hRun).2.symm
  subst hSame
  refine ⟨_, hOk, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun x hx => ?_⟩
  apply hFr x
  intro hin
  have hNotSt : ¬ x.toNat < STACK_MEM_HI.toNat := fun h => hx (Or.inl h)
  unfold inSpan at hin
  rw [hSp] at hin
  have hSubN : (STACK_MEM_HI - 40 : UInt64).toNat + (40 : UInt64).toNat = STACK_MEM_HI.toNat := by decide
  omega

theorem requireNonDup_bundle {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n)
    {i : Fin n} (nd : b.nonDup i = true) (err : UInt64) :
    AccountView.requireNonDup (b.slotPtr i.val) err b.sPre = .ok () b.sPre := by
  have hDup : b.sPre.readU8 (b.slotPtr i.val) = ABI.nonDupMarker := (b.slot_info nd).2.2.1
  unfold AccountView.requireNonDup SolanaM.require rawLoadU8
  simp [Bind.bind, SolanaM.bind, SolanaM.pure, hDup]

theorem requirePubkey_ok {s : SvmState} {p q err : UInt64}
    (hEq : readPubkey s p = readPubkey s q) :
    (do SolanaM.require (← pubkeyEq p q) err) s = .ok () s := by
  have hPk : pubkeyEq p q s = .ok true s := (pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨by simp [hEq], rfl⟩
  simp [Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, hPk]

theorem checkRec_bundle {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n)
    {i : Fin n} (nd : b.nonDup i = true) {sz : UInt64} {magic : UInt32}
    (hOwn : (b.acct i).owner = pid) (hSz : (b.acct i).data.size = sz.toNat)
    (hFit : 4 ≤ sz.toNat) (hMag : byteArrayReadU32 (b.acct i).data 0 = magic) :
    checkRec (b.slotPtr i.val) b.progIdPtr sz magic b.sPre = .ok () b.sPre := by
  have hHdr := slotHeader b nd
  have hPid : readPubkey b.sPre b.progIdPtr = pid := serializeTx_progId_eq c metas sg ix pid b.hB
  have hPk : pubkeyEq (AccountView.ownerPtr (b.slotPtr i.val)) b.progIdPtr b.sPre = .ok true b.sPre :=
    (pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨by simp [hHdr.owner, hPid, hOwn], rfl⟩
  have hSzEq : UInt64.ofNat (b.acct i).data.size = sz := by
    rw [hSz, UInt64.ofNat_toNat]
  have hMagEq : b.sPre.readU32 (b.dataPtr i.val) = magic := by
    simpa [u64_add_0] using (bundle_readDataU32 b nd (off := 0) (by omega)).trans hMag
  unfold checkRec
  apply bind_step (requireNonDup_bundle b nd GErr.aliased)
  apply bind_step hPk
  apply req_step rfl
  apply bind_step hHdr.dataLen
  apply req_step (by simp [hSzEq])
  apply bind_step (rfl : loadU32 (AccountView.dataPtr (b.slotPtr i.val)) 0 b.sPre = .ok _ b.sPre)
  simp [SolanaM.require, SolanaM.pure,
    show AccountView.dataPtr (b.slotPtr i.val) = b.dataPtr i.val from rfl, hMagEq]

theorem checkTokenProg_bundle {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n)
    {i : Fin n} (nd : b.nonDup i = true) (hKey : b.key i = splTokenProgId) :
    CPI.checkTokenProg (b.slotPtr i.val) b.sPre = .ok () b.sPre := by
  have hK : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr i.val)) = splTokenProgId :=
    (slotHeader b nd).key.trans hKey
  have h0 : b.sPre.readU64 (AccountView.keyPtr (b.slotPtr i.val) + 0) = CPI.TOKEN_PROG_W0 := by
    simpa [readPubkey, splTokenProgId, u64_add_0] using congrArg Pubkey.w0 hK
  have h1 : b.sPre.readU64 (AccountView.keyPtr (b.slotPtr i.val) + 8) = CPI.TOKEN_PROG_W1 := by
    simpa [readPubkey, splTokenProgId] using congrArg Pubkey.w1 hK
  have h2 : b.sPre.readU64 (AccountView.keyPtr (b.slotPtr i.val) + 16) = CPI.TOKEN_PROG_W2 := by
    simpa [readPubkey, splTokenProgId] using congrArg Pubkey.w2 hK
  have h3 : b.sPre.readU64 (AccountView.keyPtr (b.slotPtr i.val) + 24) = CPI.TOKEN_PROG_W3 := by
    simpa [readPubkey, splTokenProgId] using congrArg Pubkey.w3 hK
  unfold CPI.checkTokenProg loadU64 rawLoadU64 SolanaM.require
  simp only [Bind.bind, SolanaM.bind, SolanaM.pure, h0, h1, h2, h3, beq_self_eq_true,
    Bool.and_self, ↓reduceIte]

theorem checkUserSplAccount_bundle {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n)
    {i tokIdx mintIdx : Fin n} (ndi : b.nonDup i = true) (ndTok : b.nonDup tokIdx = true)
    (ndMint : b.nonDup mintIdx = true) (hOwn : (b.acct i).owner = b.key tokIdx)
    (hSz : (b.acct i).data.size = 165) (hMint : byteArrayReadPubkey (b.acct i).data 0 = b.key mintIdx)
    (hInit : byteArrayRead (b.acct i).data 108 = 1) :
    checkUserSplAccount (b.slotPtr i.val) (b.slotPtr tokIdx.val)
      (AccountView.keyPtr (b.slotPtr mintIdx.val)) b.sPre = .ok () b.sPre := by
  have hi := slotHeader b ndi
  have ht := slotHeader b ndTok
  have hm := slotHeader b ndMint
  have hPk1 : pubkeyEq (AccountView.ownerPtr (b.slotPtr i.val))
      (AccountView.keyPtr (b.slotPtr tokIdx.val)) b.sPre = .ok true b.sPre :=
    (pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨by simp [hi.owner, ht.key, hOwn], rfl⟩
  have hPk2 : pubkeyEq (b.dataPtr i.val)
      (AccountView.keyPtr (b.slotPtr mintIdx.val)) b.sPre = .ok true b.sPre :=
    (pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨by
      have hdm : readPubkey b.sPre (b.dataPtr i.val) = b.key mintIdx := by
        simpa [u64_add_0] using (bundle_readDataPubkey b ndi (off := 0) (by omega)).trans hMint
      simp [hdm, hm.key], rfl⟩
  have hSt : b.sPre.readU8 (b.dataPtr i.val + 108) = 1 :=
    (bundle_readDataU8 b ndi (off := 108) (by omega)).trans hInit
  unfold checkUserSplAccount
  apply bind_step (requireNonDup_bundle b ndi GErr.aliased)
  apply bind_step hPk1
  apply req_step rfl
  apply bind_step hi.dataLen
  apply req_step (by simp [hSz])
  apply bind_step hPk2
  apply req_step rfl
  apply bind_step (rfl : loadU8 (b.dataPtr i.val) 108 b.sPre = .ok _ b.sPre)
  simp [SolanaM.require, SolanaM.pure, hSt]

end Percolator.Verify.TypedGovUnlockPrims

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovUnlockPrims."
