/- Compiled insurance-handler contracts and their refinement into insurance pool traces. -/
import Percolator.Verify.TypedInsCpiForward
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs LeanSVM.Input
open Percolator Percolator.InsuranceModule
open LeanSVM.Verify.CpiInvokeAuto (signedCall_of_checked resolveMeta)
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem_sub stackOnly_preserves_readU64 stackOnly_of_memEqOutside)
set_option autoImplicit false
namespace Percolator.Verify.AbstractInsuranceSpecs
theorem Kit.peel_optLoadBool {β : Type} {c : Bool} {m off : Ptr} {f : UInt64 → SolanaM β}
    {r : β} {s s' : SvmState} (h : (if c = true then loadU64 m off >>= f else pure 0 >>= f) s = .ok r s') :
    f (if c = true then s.readU64 (m + off) else 0) s = .ok r s' := by
  cases c
  · simpa only [Bool.false_eq_true, ↓reduceIte, pure_bind] using h
  · simp only [↓reduceIte] at h ⊢
    exact SvmPeel.bind_loadU64_ok h
open Kit
/-- Optional minimum decoding is a pure read and preserves the entry state. -/
theorem withdrawMinRead {β : Type} {c : Bool} {ptr : Ptr} {f : UInt64 → SolanaM β}
    {r : β} {s t : SvmState}
    (h : (if c = true then loadU64 ptr 9 >>= f else pure 0 >>= f) s = .ok r t) :
    f (if c = true then s.readU64 (ptr + 9) else 0) s = .ok r t := peel_optLoadBool h
/-! ### Handler execution lemmas -/
theorem runOfPoolKind {input : Ptr} {k : UInt8} {g : UInt8 → Ptr → SolanaM Unit} {s s' : SvmState}
    (hK : peekPoolKind input s = .ok k s) (h : (peekPoolKind input >>= fun k' => g k' input) s = .ok () s') :
    g k input s = .ok () s' :=
  let ⟨_, _, p, tail⟩ := (do_bind_ok_iff ..).mp h
  let ⟨hk, hs⟩ := SvmStep.ok.inj (hK.symm.trans p)
  hk ▸ hs ▸ tail
def inAccMem (p : Ptr) (len : Nat) : Prop := WireAuto.CpiBufAuto.inAccMem p len
theorem Kit.stack_frame_readU64 {s t : SvmState} {p : Ptr} (hm : inAccMem p 8)
    (h : memEqOutside t.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)) : t.readU64 p = s.readU64 p :=
  stackOnly_preserves_readU64 (stackOnly_of_memEqOutside h) hm
theorem Kit.stackWord {s t : SvmState} {p size off : Ptr} (valid : SpanValid p size)
    (h : memEqOutside t.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)) (fit : off.toNat + 8 ≤ size.toNat) :
    t.readU64 (p + off) = s.readU64 (p + off) := stack_frame_readU64 (inAccMem_sub valid fit) h
theorem Kit.stack_frame_readU32 {s t : SvmState} {p : Ptr} (hm : inAccMem p 4)
    (h : memEqOutside t.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)) : t.readU32 p = s.readU32 p :=
  DispatchFrameTactic.memEqOutside_readU32 h (Nat.le_of_lt hm.2) fun _ hx => Nat.not_lt.mpr (Nat.le_trans hm.1 hx.1)
theorem writeU64_cpi {s : SvmState} {p v : UInt64} : (s.writeU64 p v).cpiHandler = s.cpiHandler := rfl
theorem writeU32_cpi {s : SvmState} {p : UInt64} {v : UInt32} :
    (s.writeU32 p v).cpiHandler = s.cpiHandler := rfl
/-- The CPI handler, linked-callee registry and pinned caller privileges survive a scratch-only computation. -/
def CfgEq (s u : SvmState) : Prop :=
  u.cpiHandler = s.cpiHandler ∧ u.linkedCalleeProgs = s.linkedCalleeProgs ∧
    u.callerSlotPrivileges = s.callerSlotPrivileges
theorem CfgEq.refl (s : SvmState) : CfgEq s s := ⟨rfl, rfl, rfl⟩
theorem CfgEq.trans {s u t : SvmState} (h : CfgEq u t) (g : CfgEq s u) : CfgEq s t :=
  ⟨h.1.trans g.1, h.2.1.trans g.2.1, h.2.2.trans g.2.2⟩
/-- Scratch computations never touch the caller privilege table pinned at transaction entry. -/
def Kit.PrivPres {α : Type} (m : SolanaM α) : Prop :=
  ∀ s a s', m s = .ok a s' → s'.callerSlotPrivileges = s.callerSlotPrivileges
theorem Kit.PrivPres.mulDiv64 (a b d : UInt64) : PrivPres (LeanSVM.Math.mulDiv64 a b d) := fun s q s' h => by
  rcases MathSpecs.mulDiv64_state_eq a b d q s s' h with rfl | rfl
  all_goals rfl
theorem Kit.PrivPres.pubkeyCopy (dst src : Ptr) : PrivPres (pubkeyCopy dst src) := fun _ _ _ h => by
  cases h
  rfl
theorem Kit.PrivPres.zeroWords (base off nWords : UInt64) : PrivPres (CPI.zeroWords base off nWords) := by
  suffices ∀ n : Nat, ∀ (w o : UInt64), w.toNat = n → PrivPres (CPI.zeroWords base o w) from
    this nWords.toNat nWords off rfl
  intro n
  induction n with
  | zero =>
    intro w o hw s a s' h
    obtain rfl : w = 0 := UInt64.toNat_inj.mp hw
    unfold CPI.zeroWords at h
    cases h
    rfl
  | succ k ih =>
    intro w o hw s a s' h
    have hne : ¬ (w == 0) = true := fun h0 => by
      obtain rfl : w = 0 := beq_iff_eq.mp h0
      cases hw
    have hSub : (w - 1).toNat = k := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
        change 1 ≤ w.toNat
        omega))]
      change w.toNat - 1 = k
      omega
    unfold CPI.zeroWords at h
    simp only [hne] at h
    obtain ⟨⟨⟩, u, h1, h2⟩ := (bind_ok_iff ..).mp h
    cases h1
    exact ih (w - 1) (o + 8) hSub (s.writeU64 (base + o) 0) _ _ h2
theorem Kit.cfgEq_of_swap {α : Type} {m : SolanaM α} (hm : LinkedCpiAuto.SwapCpiFree m) (hp : PrivPres m)
    {s a s'} (h : m s = .ok a s') : CfgEq s s' := ⟨(hm.preserves_cfg h).1, (hm.preserves_cfg h).2, hp _ _ _ h⟩
/-- Scratch writes, loads and arithmetic never touch the registered linked-callee list. -/
def Kit.LinkPres {α : Type} (m : SolanaM α) : Prop :=
  ∀ s a s', m s = .ok a s' → s'.linkedCalleeProgs = s.linkedCalleeProgs
theorem LinkPres.mulDiv (a b d : UInt64) : LinkPres (LeanSVM.Math.mulDiv64 a b d) :=
  fun _ _ _ h => (LinkedCpiAuto.SwapCpiFree.mulDiv64 a b d).preserves_cfg h |>.2
theorem writeU64_link {s : SvmState} {p v : UInt64} :
    (s.writeU64 p v).linkedCalleeProgs = s.linkedCalleeProgs := rfl
theorem writeU32_link {s : SvmState} {p : UInt64} {v : UInt32} :
    (s.writeU32 p v).linkedCalleeProgs = s.linkedCalleeProgs := rfl
theorem writeU64_priv {s : SvmState} {p v : UInt64} :
    (s.writeU64 p v).callerSlotPrivileges = s.callerSlotPrivileges := rfl
theorem writeU32_priv {s : SvmState} {p : UInt64} {v : UInt32} :
    (s.writeU32 p v).callerSlotPrivileges = s.callerSlotPrivileges := rfl
theorem readsOfMemEq {s t : SvmState} (h : t.mem = s.mem) (p : Ptr) :
    t.readU64 p = s.readU64 p ∧ t.readU8 p = s.readU8 p := by
  simp only [SvmState.readU64, SvmState.readU32, SvmState.readU8, h, and_self]
theorem requireMarketId_ok {p m : Ptr} {s t : SvmState} (h : requireMarketId p m s = .ok () t) :
    t = s ∧ s.readU64 (p + InsPoolOff.marketId) = s.readU64 (m + MktOff.marketId) := by
  simp only [requireMarketId, do_bind_ok_iff, loadU64_ok_iff, require_ok_iff, beq_iff_eq] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, hEq, rfl⟩ := h
  exact ⟨rfl, hEq⟩
theorem poolCashOff_zero : poolCashOff 0 = MktOff.insurance := rfl
theorem poolWithdrawOp_zero : poolWithdrawOp 0 = IxOp.withdrawInsurance := rfl
theorem poolTag_zero : poolTag 0 = TAG_INS_POOL := rfl
theorem poolCashOff_one : poolCashOff 1 = MktOff.buffer := rfl
theorem poolWithdrawOp_one : poolWithdrawOp 1 = IxOp.withdrawBuffer := rfl
theorem poolTag_one : poolTag 1 = TAG_BUF_POOL := rfl
theorem poolCashOff_cases (k : UInt8) : poolCashOff k = MktOff.insurance ∨ poolCashOff k = MktOff.buffer := by
  by_cases h : k = 0
  all_goals simp [poolCashOff, h]
theorem poolCashOff_fit (k : UInt8) : (poolCashOff k).toNat + 8 ≤ MktOff.size.toNat := by
  rcases poolCashOff_cases k with h | h
  all_goals
    rw [h]
    decide
abbrev Kit.poolSignerBytes := @TypedInsCpiForward.insSeedBytes
theorem Kit.poolSeedGroup {sbuf mk cd dl : Ptr} {bump : UInt8} {tag : UInt64} {s s' : SvmState} (hNe : sbuf ≠ 0)
    (hB : sbuf.toNat + 176 ≤ STACK_MEM_HI.toNat) (hMk : inAccMem mk 32) (hCd : inAccMem cd 8)
    (hDl : sbuf.toNat + 176 ≤ dl.toNat ∧ dl.toNat + 8 < 2 ^ 64)
    (h : writeInsPoolPdaSeedsD sbuf mk cd dl bump tag s = .ok () s') :
    (∀ {lo hi s₀}, lo.toNat ≤ sbuf.toNat → sbuf.toNat + 176 ≤ hi.toNat → CpiInvokeAuto.CpiScratchFrame lo hi s₀ s →
      CpiInvokeAuto.CpiScratchFrame lo hi s₀ s') ∧ s'.callerProgramId = s.callerProgramId ∧
      s'.callerSlotPrivileges = s.callerSlotPrivileges ∧
      s'.callerSlotOrigDataLens = s.callerSlotOrigDataLens ∧ s'.linkedCalleeProgs = s.linkedCalleeProgs ∧
      memEqOutside s'.mem s.mem (inSpanNat sbuf 176) ∧ ∀ {s₀ : SvmState},
      memEqOutside s.mem s₀.mem (fun x => x.toNat < STACK_MEM_HI.toNat) → decodeSignerSeedGroup s'.mem
      (s'.readU64 (sbuf + 80)) (s'.readU64 (sbuf + 80 + 8)).toNat = some (poolSignerBytes tag (readPubkey s₀ mk)
      (s₀.readU64 cd) (s.readU64 dl) bump) := by
  have ⟨step, ⟨_, _, link⟩, fr, sd⟩ := TypedInsCpiForward.poolSeedGroup hNe hB hMk hCd hDl h
  unfold writeInsPoolPdaSeedsD writeInsPoolPdaSeeds writeInsPoolPdaSeeds5 at h
  svm_symexec +split h
  all_goals
    subst_vars
    exact ⟨step, rfl, rfl, rfl, link, fr, sd⟩
def Kit.DepositPricing (amount total nav minted newTotal : Nat) : Prop :=
  (total = 0 ∧ DEAD_INS_SHARES.toNat < amount ∧ minted = amount - DEAD_INS_SHARES.toNat ∧ newTotal = nav + amount ∧
    DEAD_INS_SHARES.toNat + minted ≤ newTotal) ∨
  (0 < total ∧ 0 < nav ∧ 0 < minted ∧ minted = (amount * total) / nav ∧ newTotal = total + minted)
theorem Kit.deposit_cpi_trace {core : AccountView} {accs amount : UInt64} {op : UInt8} {s s' : SvmState}
    (h : cpiDepositInsurance core accs amount op s = .ok () s') :
    ∃ inv, s'.cpiTrace.getLast? = some inv ∧ inv.seedsLen = 0 ∧ inv.infos.length = 7 := by
  iterate 25 obtain ⟨_, _, _, h⟩ := (do_bind_ok_iff ..).mp h
  rw [(signedCall_of_checked h).trace]
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or]
  exact ⟨_, rfl, rfl, rfl⟩
theorem Kit.takeAllocation {β : Type} {n : UInt64} {f : Ptr → SolanaM β} {r : β} {s t : SvmState}
    (h : (stackAlloc n >>= f) s = .ok r t) : ∃ p u, f p u = .ok r t := let ⟨p, u, _, h⟩ := (bind_ok_iff ..).mp h
  ⟨p, u, h⟩
theorem peel_optLoad {β : Type} {len n : UInt64} {p off : Ptr} {f : UInt64 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (if len ≥ n then loadU64 p off >>= f else pure 0 >>= f) s = .ok r s') :
    f (if len ≥ n then s.readU64 (p + off) else 0) s = .ok r s' := by
  by_cases c : len ≥ n
  · simpa only [c, ↓reduceIte] using SvmPeel.bind_loadU64_ok (by simpa only [c, ↓reduceIte] using h)
  · simpa only [c, ↓reduceIte, pure_bind] using h
theorem peel_optLoadU8 {β : Type} {len n : UInt64} {p off : Ptr} {f : UInt8 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (if len ≥ n then loadU8 p off >>= f else pure 0 >>= f) s = .ok r s') :
    f (if len ≥ n then s.readU8 (p + off) else 0) s = .ok r s' := by
  by_cases c : len ≥ n
  · simpa only [c, ↓reduceIte] using SvmPeel.bind_loadU8_ok (by simpa only [c, ↓reduceIte] using h)
  · simpa only [c, ↓reduceIte, pure_bind] using h
theorem deposit_at_combined_nav_preserves_both (I F S amt : Nat) :
    let minted := (amt * S) / (I + F)
    (I + F) * (S + minted) ≤ (I + F + amt) * S ∧ I * (S + minted) ≤ (I + amt) * S :=
  (SharePoolAuto.deposit_floor_nonDilutive (Nat.le_add_right I F) rfl).symm
theorem withdraw_cash_only_preserves_both (I F S b : Nat) (hS : 0 < S) (hLe : b ≤ S) :
    let payout := (b * I) / S
    payout ≤ I ∧ I * (S - b) ≤ (I - payout) * S ∧ (I + F) * (S - b) ≤ (I - payout + F) * S ∧
      (0 < F → 0 < b → (I + F) * (S - b) < (I - payout + F) * S) := by
  have hCash : I * (S - b) ≤ (I - (b * I) / S) * S := SharePool.burn_nav_monotone b S I hLe hS
  have hFLe := Nat.mul_le_mul_left F (Nat.sub_le S b)
  simp only [Nat.add_mul]
  refine ⟨SharePool.redemptionOf_le_nav b S I hS hLe, hCash, by omega, fun hF _ => ?_⟩
  have := Nat.mul_lt_mul_of_pos_left (show S - b < S by omega) hF
  omega
theorem withdraw_capped_preserves_both (I F S b p : Nat) (hS : 0 < S) (hLe : b ≤ S) (hp : p ≤ (b * I) / S) :
    p ≤ I ∧ I * (S - b) ≤ (I - p) * S ∧ (I + F) * (S - b) ≤ (I - p + F) * S :=
  let ⟨hP, hC, hComb, _⟩ := withdraw_cash_only_preserves_both I F S b hS hLe
  ⟨Nat.le_trans hp hP, Nat.le_trans hC (Nat.mul_le_mul_right _ (by omega)),
    Nat.le_trans hComb (Nat.mul_le_mul_right _ (by omega))⟩
inductive InsPoolStep (maxFrontBps : Nat) : (Nat × Nat × Nat × Bool) → (Nat × Nat × Nat × Bool) → Prop
  | deposit (I F S amt : Nat) (res : Bool) (hNav : 0 < I + F) :
      InsPoolStep maxFrontBps (I, F, S, res) (I + amt, F, S + (amt * S) / (I + F), res)
  | donate (I F S amt : Nat) (res : Bool) : InsPoolStep maxFrontBps (I, F, S, res) (I + amt, F, S, res)
  | withdraw (I F S b p : Nat) (res : Bool) (hLt : b < S) (hP : p ≤ (b * I) / S) :
      InsPoolStep maxFrontBps (I, F, S, res) (I - p, F, S - b, res)
  | fronting (I F S fromIns : Nat) (hLe : fromIns ≤ I) (hCap : (F + fromIns) * 10_000 ≤ (I + F) * maxFrontBps) :
      InsPoolStep maxFrontBps (I, F, S, false) (I - fromIns, F + fromIns, S, false)
  | repay (I F S rep : Nat) (res : Bool) (hLe : rep ≤ F) :
      InsPoolStep maxFrontBps (I, F, S, res) (I + rep, F - rep, S, res)
  | resolveSweep (I F S : Nat) (res : Bool) : InsPoolStep maxFrontBps (I, F, S, res) (I, 0, S, true)
abbrev InsPoolTrace (maxFrontBps : Nat) : (Nat × Nat × Nat × Bool) → (Nat × Nat × Nat × Bool) → Prop :=
  Star (InsPoolStep maxFrontBps)
theorem InsPoolTrace.single {maxFrontBps : Nat} {st1 st2 : Nat × Nat × Nat × Bool}
    (h : InsPoolStep maxFrontBps st1 st2) : InsPoolTrace maxFrontBps st1 st2 := Star.snoc (.refl st1) h
theorem InsPoolTrace.trans {maxFrontBps : Nat} {st0 st1 st2 : Nat × Nat × Nat × Bool}
    (h1 : InsPoolTrace maxFrontBps st0 st1) (h2 : InsPoolTrace maxFrontBps st1 st2) :
    InsPoolTrace maxFrontBps st0 st2 := by
  induction h2 with
  | refl => exact h1
  | snoc _ hSt ih => exact Star.snoc ih hSt
def cpiMetaInfo (mem : UInt64 → UInt8) (inv : CpiInvocation) (i : Nat) : Option CpiAccountInfo :=
  ((decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[i]?).bind fun m => resolveCpiInfo mem inv m.pubkeyPtr
structure Kit.CashChange where (allowed : UInt64 → UInt64 → Prop) (update : UInt64 → UInt64 → UInt64)
def Kit.credit : CashChange := ⟨fun c a => c.toNat + a.toNat < 2 ^ 64, (· + ·)⟩
def Kit.debit : CashChange := ⟨fun c a => a.toNat ≤ c.toNat, (· - ·)⟩
def Kit.CashChange.contract (change : CashChange) (pid : Pubkey) (handler : VerifyCpiHandler)
    (op : UInt8) (off : UInt64) : Prop :=
  ∀ mem proposed inv info, handler mem inv = (0, proposed) → isProgInv pid mem inv → inv.dataLen = 9 →
    mem inv.dataPtr = op → cpiMetaInfo mem inv 1 = some info → MktOff.size.toNat ≤ info.dataLen.toNat →
    let amount := memReadU64 mem (inv.dataPtr + 1)
    let cash := memReadU64 mem (info.dataPtr + off)
    change.allowed cash amount ∧ memReadU64 proposed (info.dataPtr + off) = change.update cash amount ∧
      memReadU64 proposed (info.dataPtr + MktOff.insFronted) = memReadU64 mem (info.dataPtr + MktOff.insFronted) ∧
      proposed (info.dataPtr + MktOff.status) = mem (info.dataPtr + MktOff.status)
def CoreInsDepositCpiContract (percProgId : Pubkey) (hCpi : VerifyCpiHandler) : Prop :=
  credit.contract percProgId hCpi IxOp.depositInsurance MktOff.insurance
def CoreWithdrawCpiContract (percProgId : Pubkey) (hCpi : VerifyCpiHandler) (op : UInt8) (off : UInt64) : Prop :=
  debit.contract percProgId hCpi op off
abbrev CoreInsWithdrawCpiContract (percProgId : Pubkey) (hCpi : VerifyCpiHandler) : Prop :=
  CoreWithdrawCpiContract percProgId hCpi IxOp.withdrawInsurance MktOff.insurance
abbrev CoreBufWithdrawCpiContract (percProgId : Pubkey) (hCpi : VerifyCpiHandler) : Prop :=
  CoreWithdrawCpiContract percProgId hCpi IxOp.withdrawBuffer MktOff.buffer
theorem compiled_closeReceipt_auth {input : Ptr} {s s' : SvmState}
    (h : InsuranceModule.handleCloseReceipt input s = .ok () s') :
    ∃ (receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict2 input PErr.aliasedAccounts s = .ok (receipt, owner, ix, progId) s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧ accOwner s receipt = readPubkey s progId ∧
      s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = MAGIC_INS_RECPT ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.owner) = accKey s owner ∧
      s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) = 0 ∧
      ((AccountView.dataPtr receipt).toNat + InsRecOff.size.toNat ≤ 2 ^ 64 → (owner + ABI.accLamportsOffset).toNat + 8
      ≤ 2 ^ 64 → (receipt + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 → spansDisjoint (owner + ABI.accLamportsOffset) 8
      (AccountView.dataPtr receipt + InsRecOff.magic) 4 → spansDisjoint (receipt + ABI.accLamportsOffset) 8
      (AccountView.dataPtr receipt + InsRecOff.magic) 4 → s'.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) =
      MAGIC_CLOSED) := by
  unfold InsuranceModule.handleCloseReceipt at h
  svm_symexec h
  exact ⟨receipt, owner, _, progId, hparse, hreq_2, hreq_3, hreq_5, hreq_6, hreq_7, fun _ _ _ _ _ => by svm_frame_close⟩
def accSlotDisjointFrom (s : SvmState) (acc : AccountView) (p : UInt64) (w : Nat) : Prop :=
  let dl := s.readU64 (acc + ABI.accDataLenOffset)
  STACK_MEM_HI.toNat ≤ acc.toNat ∧ dl.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
  acc.toNat + 88 + dl.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
  (acc.toNat + 88 + dl.toNat + MAX_PERMITTED_DATA_INCREASE.toNat ≤ p.toNat ∨ p.toNat + w ≤ acc.toNat)
structure LiquidityLayout (s : SvmState) (pool receipt dex mkt percProg : AccountView)
    (poolViews receiptViews : List AccountView) : Prop where
  poolMem : inAccMem pool (88 + InsPoolOff.size.toNat)
  recMem : inAccMem receipt (88 + InsRecOff.size.toNat)
  mktMem : inAccMem mkt (88 + MktOff.size.toNat)
  percMem : inAccMem percProg 88
  mktDlNW : (s.readU64 (mkt + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64
  poolRecDisj : spansDisjoint (AccountView.dataPtr receipt) InsRecOff.size (AccountView.dataPtr pool) InsPoolOff.size
  recMktDisj : spansDisjoint (AccountView.dataPtr receipt) InsRecOff.size (AccountView.dataPtr mkt) MktOff.size
  poolMktDisj : spansDisjoint (AccountView.dataPtr pool) InsPoolOff.size (AccountView.dataPtr mkt) MktOff.size
  percPoolDisj : spansDisjoint percProg 88 (AccountView.dataPtr pool) InsPoolOff.size
  percRecDisj : spansDisjoint percProg 88 (AccountView.dataPtr receipt) InsRecOff.size
  cpiDisjPool : ∀ a ∈ poolViews, accSlotDisjointFrom s a (pool.dataPtr + InsPoolOff.totalShares) 8
  cpiDisjRec : ∀ a ∈ receiptViews, accSlotDisjointFrom s a receipt.dataPtr InsRecOff.size.toNat
  dexMktKeyNe : accKey s dex ≠ accKey s mkt
end Percolator.Verify.AbstractInsuranceSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsuranceSpecs."
