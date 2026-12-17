/-
  Percolator.Verify.PromiseCoreMatcherFootprints
  Op 23 (`TradeWithMatcher`): caller-stack stability of the matcher CPI and the market frame of the handler.
  PROVED here:
  * `info_miss`: no runtime write window of an account-info record that describes a serialized account slot
    contains a byte between the end of the record and the account region.
  * `matcherCpi_single_stack` / `matcherCpi_three_stack`: a successful matcher CPI (one account, or context +
    extra account + LP portfolio) leaves every byte from the caller's stack pointer up to `ACC_MEM_LO`
    unchanged, for an ARBITRARY CPI handler. The proofs decode the account infos the wrapper wrote and bound
    the runtime writeback window.
  * `twm_tail`: after the matcher CPI, the header check, the stack buffers and the settle loop change account
    memory only inside `SettleW`.
  * `tradeWithMatcher_keeps`: if `handleTradeWithMatcher` succeeds on a serialized transaction, every existing
    `pid`-owned `Market` keeps owner, size and every 8-byte (`byteArrayReadU64`) read contained in a field of
    `F`, for `F` disjoint from the solvent offsets. The matcher CPI can only write the matcher context slot,
    which the handler checked is owned by the matcher program (not `pid`), so it is never a `pid`-owned `Market`.
  ASSUMED: `AgaveTxBounds` only for `tradeWithMatcher_keeps` (no CPI policy is needed for op 23). In the stack
  theorems: 256 bytes of stack room, and for each passed account that its cursor lies in account memory and
  its header, data and growth room do not wrap.
  NOT proved here: anything about the values the trade writes or the matcher's quotes.
-/
import Percolator.Verify.PromiseCoreKernelFootprints
import Percolator.Verify.AbstractTradeAndLiqSpecs
import Percolator.Verify.TypedChainComposition

namespace Percolator.Verify.PromiseCoreMatcherFootprints

open LeanSVM
open LeanSVM.Verify LeanSVM.Verify.SymExec Percolator.Core.TradeAndLiqOps Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractTradeAndLiqSpecs Percolator.Verify.PromiseCoreKernelFootprints

/-! ### The matcher CPI cannot touch the caller's stack above its 256-byte buffer -/

/-- The account-info record at `ip` points at the account slot `a` and carries data length `dl`. -/
def InfoAt (s : SvmState) (ip : Ptr) (a : AccountView) (dl : UInt64) : Prop :=
  s.readU64 (ip + 8) = a + ABI.accLamportsOffset ∧ s.readU64 (ip + 16) = dl ∧
    s.readU64 (ip + 24) = AccountView.dataPtr a ∧ s.readU64 (ip + 32) = AccountView.ownerPtr a

theorem InfoAt.keep {s t : SvmState} {ip : Ptr} {a : AccountView} {dl : UInt64} (h : InfoAt s ip a dl)
    (nw : ip.toNat + 56 ≤ 2 ^ 64) (e : ∀ x, inSpanNat ip 56 x → t.mem x = s.mem x) : InfoAt t ip a dl := by
  have rd (c : UInt64) (hc : c.toNat + 8 ≤ 56) : t.readU64 (ip + c) = s.readU64 (ip + c) := by
    have := u64_add_toNat_noWrap (a := ip) (b := c) (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx => e x (by
      simp only [inSpan, UInt64.reduceToNat] at hx
      exact ⟨by omega, by omega⟩)
  exact ⟨(rd 8 (by decide)).trans h.1, (rd 16 (by decide)).trans h.2.1, (rd 24 (by decide)).trans h.2.2.1,
    (rd 32 (by decide)).trans h.2.2.2⟩

/-- No write window of an account-info record that describes a serialized account slot contains a byte `x`
    between the end of the record and the account region. -/
theorem info_miss {s : SvmState} {prop : UInt64 → UInt8} {inv : CpiInvocation} {mode : CpiWritebackMode}
    {ip : Ptr} {a : AccountView} {dl x : UInt64} (hI : InfoAt s ip a dl) (lo : ACC_MEM_LO.toNat ≤ a.toNat)
    (nw : a.toNat + 88 + dl.toNat + 10240 < 2 ^ 64) (xl : ip.toNat + 56 ≤ x.toNat)
    (xh : x.toNat < ACC_MEM_LO.toNat) :
    (decodeCpiInfos s.mem ip 1).any (cpiAccountWritable s.mem prop inv · x mode) = false := by
  simp only [decodeCpiInfos, List.any_cons, List.any_nil, Bool.or_false, cpiAccountWritable, cpiWriteWindowOf]
  split
  · rfl
  · rename_i w hw
    split at hw
    · cases hw
    · cases hw
      obtain ⟨e1, e2, e3, e4⟩ := hI
      have l72 : ABI.accLamportsOffset.toNat = 72 := rfl
      have m10 : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
      have := x.toNat_lt
      have dp := dataPtr_toNat_of_lt (a := a) (by omega)
      have op := ownerPtr_toNat_of_lt (a := a) (by omega)
      have lp := u64_add_toNat_noWrap (a := a) (b := ABI.accLamportsOffset) (by omega)
      have t8 : (8 : UInt64).toNat = 8 := rfl
      have t16 : (16 : UInt64).toNat = 16 := rfl
      have lp8 := u64_add_toNat_noWrap (a := a + ABI.accLamportsOffset) (b := 8) (by omega)
      have i16 := u64_add_toNat_noWrap (a := ip) (b := 16) (by omega)
      have dm := u64_add_toNat_noWrap (a := dl) (b := MAX_PERMITTED_DATA_INCREASE) (by omega)
      have h5 (m : UInt64) (le : m ≤ dl + MAX_PERMITTED_DATA_INCREASE) : ¬ (x - AccountView.dataPtr a < m) := by
        simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt64.toNat_sub] at le ⊢
        omega
      rw [Bool.eq_false_iff]
      intro hc
      simp only [memReadU64_eq_readU64, e1, e2, e3, e4, CpiWriteWindow.contains, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases hc with ⟨-, hc⟩ | ⟨-, ((hc | hc) | hc) | hc⟩
      · simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, UInt64.reduceToNat] at hc
        omega
      · simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, UInt64.reduceToNat] at hc
        omega
      · simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, UInt64.reduceToNat] at hc
        omega
      · simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, UInt64.reduceToNat] at hc
        omega
      · split at hc
        · exact h5 _ (cpiWritebackDataLen_le (UInt64.le_iff_toNat_le.mpr (by omega))) hc
        · exact h5 0 (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)) hc

theorem infos3_miss {mem : UInt64 → UInt8} {ip : Ptr} {f : CpiAccountInfo → Bool}
    (m0 : (decodeCpiInfos mem ip 1).any f = false) (m1 : (decodeCpiInfos mem (ip + 56) 1).any f = false)
    (m2 : (decodeCpiInfos mem (ip + 112) 1).any f = false) : (decodeCpiInfos mem ip 3).any f = false := by
  simp only [decodeCpiInfos, List.any_cons, List.any_nil, Bool.or_false, UInt64.add_assoc,
    show (56 : UInt64) + 56 = 112 from rfl] at m0 m1 m2 ⊢
  rw [m0, m1, m2]
  rfl

/-- The runtime opens write windows only for the active (deduplicated) infos, which are among the decoded ones. -/
theorem active_miss {mem : UInt64 → UInt8} {inv : CpiInvocation} {f : CpiAccountInfo → Bool}
    (h : (cpiActiveInfos mem inv).any f = true) (m : inv.infos.any f = false) : False :=
  have ⟨i, hi, w⟩ := List.any_eq_true.mp h
  List.any_eq_false.mp m i (cpiActiveInfos_mem hi) w

theorem InfoAt.frame {s t : SvmState} {W : Ptr → Prop} {ip : Ptr} {a : AccountView} {dl : UInt64}
    (h : InfoAt s ip a dl) (f : SymFrame W s t) (lo : s.stackSp.toNat ≤ ip.toNat) (nw : ip.toNat + 56 ≤ 2 ^ 64)
    (av : ∀ x, inSpanNat ip 56 x → ¬ W x) : InfoAt t ip a dl :=
  h.keep nw fun x hx => f.mem x fun hc => hc.elim (fun lt => absurd hx.1 (by omega)) (av x hx)

theorem InfoAt.write {s t : SvmState} {ip : Ptr} {a : AccountView} (nw : ip.toNat + 56 ≤ 2 ^ 64)
    (h : CPI.writeAccountInfo ip a s = .ok () t) : InfoAt t ip a (s.readU64 (a + ABI.accDataLenOffset)) :=
  have w := writeAccountInfo_ok_spec _ _ _ _ nw h
  ⟨w.2.2.2.2.2.1, w.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.1⟩

/-- **Caller stack across the one-account matcher CPI.** Whatever the callee does, no byte between the
    caller's stack pointer and the account region changes. -/
theorem matcherCpi_single_stack {prog ctx req size : Ptr} {s t : SvmState} (hr : 256 ≤ s.stackSp.toNat)
    (hs : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h0 : ACC_MEM_LO.toNat ≤ ctx.toNat)
    (n0 : ctx.toNat + 88 + (s.readU64 (ctx + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64)
    (run : cpiCallMatcher prog ctx 0 0 req ((size <<< 8) ||| 1) s = .ok () t) (x : Ptr)
    (lo : s.stackSp.toNat ≤ x.toNat) (hi : x.toNat < ACC_MEM_LO.toNat) : t.mem x = s.mem x := by
  rw [matcherCpi_single] at run
  unfold callExternalSigned1 callExternalSigned at run
  simp only [show ((1 : UInt64) == 2 || (1 : UInt64) == 3) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    pure_bind] at run
  svm_symexec +split run
  have b40 := u64_add_toNat_noWrap (a := buf) (b := 40) (by
    simp only [UInt64.reduceToNat]
    omega)
  have b88 := u64_add_toNat_noWrap (a := buf) (b := 88) (by
    simp only [UInt64.reduceToNat]
    omega)
  simp only [UInt64.reduceToNat] at b40 b88
  have l80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have c80 := u64_add_toNat_noWrap (a := ctx) (b := ABI.accDataLenOffset) (by omega)
  have sp1 : s₁.stackSp.toNat = buf.toNat := by rw [hs₁, withStackSp_stackSp]
  have dl : s₂.readU64 (ctx + ABI.accDataLenOffset) = s.readU64 (ctx + ABI.accDataLenOffset) :=
    (hF₂.readU64_preserved (by omega) (by omega) fun x ⟨_, _⟩ ⟨_, _⟩ => by omega).trans (hs₁ ▸ rfl)
  have I := (InfoAt.write (by omega) hwriteAccountInfo).frame hF₄ (by
      have := hF₂.spLe
      have := hF₃.spLe
      omega) (by omega) fun x ⟨_, _⟩ ⟨_, _⟩ => by omega
  rw [dl] at I
  refine hframe.mem x fun hc => ?_
  rcases hc with lt | (((h | h) | h) | h)
  · omega
  · have := h.2
    omega
  · have := h.2
    omega
  · have := h.2
    omega
  · simp only [cpiWriteback, cpiAddrWritable, decodeCpiInvocation] at h
    rw [show (1 : UInt64).toNat = 1 from rfl] at h
    exact active_miss h (info_miss I h0 n0 (by omega) hi)

/-- **Caller stack across the three-account matcher CPI** (context, extra account, LP portfolio). -/
theorem matcherCpi_three_stack {prog ctx extra lp req size : Ptr} {s t : SvmState} (hr : 256 ≤ s.stackSp.toNat)
    (hs : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h0 : ACC_MEM_LO.toNat ≤ ctx.toNat)
    (n0 : ctx.toNat + 88 + (s.readU64 (ctx + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64)
    (h1 : ACC_MEM_LO.toNat ≤ extra.toNat)
    (n1 : extra.toNat + 88 + (s.readU64 (extra + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64)
    (h2 : ACC_MEM_LO.toNat ≤ lp.toNat)
    (n2 : lp.toNat + 88 + (s.readU64 (lp + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64)
    (run : cpiCallMatcher prog ctx extra lp req ((size <<< 8) ||| 3) s = .ok () t) (x : Ptr)
    (lo : s.stackSp.toNat ≤ x.toNat) (hi : x.toNat < ACC_MEM_LO.toNat) : t.mem x = s.mem x := by
  rw [matcherCpi_three] at run
  unfold callExternalSigned3 callExternalSigned at run
  simp only [show ((3 : UInt64) == 3) = true from rfl, ↓reduceIte, bind_assoc] at run
  svm_symexec +split run
  have l80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have sp1 : s₁.stackSp.toNat = buf.toNat := by rw [hs₁, withStackSp_stackSp]
  have dl {u : SvmState} (f : SymFrame (inSpanNat buf 256) s₁ u) (a : AccountView) (lo : ACC_MEM_LO.toNat ≤ a.toNat)
      (nw : a.toNat + 88 < 2 ^ 64) : u.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset) := by
    have := u64_add_toNat_noWrap (a := a) (b := ABI.accDataLenOffset) (by omega)
    exact (f.readU64_preserved (by omega) (by omega) fun x ⟨_, _⟩ ⟨_, _⟩ => by omega).trans (hs₁ ▸ rfl)
  have t88 : (88 : UInt64).toNat = 88 := rfl
  have t56 : (56 : UInt64).toNat = 56 := rfl
  have t112 : (112 : UInt64).toNat = 112 := rfl
  have a88 := u64_add_toNat_noWrap (a := buf) (b := 88) (by omega)
  have a144 := u64_add_toNat_noWrap (a := buf + 88) (b := 56) (by omega)
  have a200 := u64_add_toNat_noWrap (a := buf + 88) (b := 112) (by omega)
  have sp3 := Nat.le_trans (show SymFrame (inSpanNat buf 256) s₁ s₃ by svm_frame_close).spLe (Nat.le_of_eq sp1)
  have sp5 := Nat.le_trans (show SymFrame (inSpanNat buf 256) s₁ s₅ by svm_frame_close).spLe (Nat.le_of_eq sp1)
  have sp7 := Nat.le_trans (show SymFrame (inSpanNat buf 256) s₁ s₇ by svm_frame_close).spLe (Nat.le_of_eq sp1)
  have I0 := (InfoAt.write (by omega) hwriteAccountInfo).frame (show SymFrame (fun x => inSpanNat buf 88 x ∨
    inSpanNat (buf + 88 + 56) 112 x) s₃ s₈ by svm_frame_close) (by omega) (by omega) fun x ⟨_, _⟩ hw => by
      rcases hw with ⟨_, _⟩ | ⟨_, _⟩
      all_goals omega
  have I1 := (InfoAt.write (by omega) hwriteAccountInfo_1).frame (show SymFrame (fun x => inSpanNat buf 88 x ∨
    inSpanNat (buf + 88 + 112) 56 x) s₅ s₈ by svm_frame_close) (by omega) (by omega) fun x ⟨_, _⟩ hw => by
      rcases hw with ⟨_, _⟩ | ⟨_, _⟩
      all_goals omega
  have I2 := (InfoAt.write (by omega) hwriteAccountInfo_2).frame hF₈ (by omega) (by omega)
    fun x ⟨_, _⟩ ⟨_, _⟩ => by omega
  rw [dl (by svm_frame_close) ctx h0 (by omega)] at I0
  rw [dl (by svm_frame_close) extra h1 (by omega)] at I1
  rw [dl (by svm_frame_close) lp h2 (by omega)] at I2
  refine (show SymFrame (fun x => inSpanNat buf 256 x ∨ cpiWriteback s₈ buf (buf + 88) 3 0 0 x) s t by
    svm_frame_close).mem x fun hc => ?_
  rcases hc with lt | h | h
  · omega
  · have := h.2
    omega
  · simp only [cpiWriteback, cpiAddrWritable, decodeCpiInvocation, show (3 : UInt64).toNat = 3 from rfl] at h
    exact active_miss h (infos3_miss (info_miss I0 h0 n0 (by omega) hi) (info_miss I1 h1 n1 (by omega) hi)
      (info_miss I2 h2 n2 (by omega) hi))

/-! ### The handler: prep loop, matcher CPI, settle loop -/

variable {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {hCpi : VerifyCpiHandler} {post : SvmState}

/-- **Post-CPI tail of Op 23.** From a state whose market array holds cursors of non-duplicate accounts, the
    header check, the two stack buffers and the settle loop change account memory only inside `SettleW`. -/
theorem twm_tail {input : Ptr} {specs : List SerializedAccSpec} {d tk lp mc seq pidPtr ixPtr after trail : UInt64}
    {ctxBuf mktArr k : UInt64} {sC post : SvmState}
    (gd : ACC_MEM_LO.toNat ≤ d.toNat ∧ d.toNat + 976 ≤ 2 ^ 64)
    (gt : ACC_MEM_LO.toNat ≤ tk.toNat ∧ tk.toNat + 976 ≤ 2 ^ 64)
    (gl : ACC_MEM_LO.toNat ≤ lp.toNat ∧ lp.toNat + 976 ≤ 2 ^ 64)
    (gm : ∀ (n : Nat) (h : n < specs.length), (specs[n]).isDup = false →
      ACC_MEM_LO.toNat ≤ (AccountView.dataPtr (accPtr input specs n)).toNat ∧
        (AccountView.dataPtr (accPtr input specs n)).toNat + 976 ≤ 2 ^ 64)
    (hrC : 60000 ≤ sC.stackSp.toNat) (hc : sC.stackSp.toNat ≤ ctxBuf.toNat)
    (g1 : ctxBuf.toNat + 56 ≤ mktArr.toNat) (g3 : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat) (hk : k ≤ MAX_LEGS)
    (ent : ∀ j, j < k → Ent sC input specs mktArr j)
    (run : (do
      validateMatcherHeader mc seq
      let freshCtx ← stackAlloc 40
      storeU64 freshCtx 0 pidPtr
      storeU64 freshCtx 8 mktArr
      storeU64 freshCtx 16 k
      storeU64 freshCtx 24 after
      storeU64 freshCtx 32 trail
      let argsBuf ← stackAlloc 40
      storeU64 argsBuf 32 freshCtx
      storeU64 ctxBuf 0 ixPtr
      storeU64 ctxBuf 8 mktArr
      storeU64 ctxBuf 16 mc
      storeU64 ctxBuf 24 k
      storeU64 ctxBuf 32 argsBuf
      settleMatcherOffersLoop d tk lp ctxBuf 0 : SolanaM Unit) sC = .ok () post) (x : Ptr)
    (lo : ACC_MEM_LO.toNat ≤ x.toNat) (hx : ¬ SettleW input specs d tk lp x) : post.mem x = sC.mem x := by
  have top : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat ∧ ACC_MEM_LO.toNat < 2 ^ 64 := by decide
  have k8 : k.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hk
  svm_symexec run using [validateMatcherHeader]
  have a1 : argsBuf.toNat + 80 = sC.stackSp.toNat := by svm_frame_arith
  have sp13 : sC₁₃.stackSp.toNat = argsBuf.toNat := by svm_frame_arith
  have d8 : sC₁₃.readU64 (ctxBuf + 8) = mktArr := by svm_frame_close
  have d24 : sC₁₃.readU64 (ctxBuf + 24) = k := by svm_frame_close
  have d32 : sC₁₃.readU64 (ctxBuf + 32) = argsBuf := by svm_frame_close
  have fT : SymFrame (inSpanNat ctxBuf 40) sC sC₁₃ := hframe.weaken_below (by
    foot_sub [UInt64.toNat_sub _ freshCtx, UInt64.toNat_sub _ argsBuf, UInt64.toNat_sub _ ctxBuf, inSpanNat])
  obtain ⟨fS, -⟩ := settle_wall d tk lp ctxBuf 0 sC₁₃ post (arr := mktArr) (args := argsBuf) (k := k)
    ⟨gd, gt, gl, gm, by omega, by omega, by omega⟩ (by
      simp only [UInt64.reduceToNat]
      omega) (by omega) d8 d24 d32 hk (fun j _ hj => by
      obtain ⟨n, hn, nd, e⟩ := ent j hj
      have j8 : j.toNat < 8 := Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp hj) k8
      have ja := cell_toNat (arr := mktArr) j8 (by omega)
      refine ⟨n, hn, nd, (fT.readU64_preserved (by omega) (by omega) fun x hx hw => ?_).trans e⟩
      have := hx.1
      have := hw.2
      omega) run
  refine (fS.mem x fun h => ?_).trans (fT.mem x fun h => ?_)
  · rcases h with h | h | h
    · omega
    · exact hx h
    · have := h.2
      omega
  · rcases h with h | h
    · omega
    · have := h.2
      omega

/-- A serialized slot whose owner key differs from the program id does not hold a `pid`-owned account. -/
theorem owner_ne_of_read (hB : AgaveTxBounds c metas sg ix) {n : Nat} (hn : n < metas.length)
    (nd : ((txAccSpecs c metas sg)[n]'(by simpa only [txAccSpecs_length] using hn)).isDup = false)
    (ne : readPubkey (serializeTxWithCpi c metas sg ix pid hCpi)
        (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) n)) ≠
      readPubkey (serializeTxWithCpi c metas sg ix pid hCpi)
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + UInt64.ofNat ix.size)) :
    (c.acctOrEmpty (metas[n]'hn).key).owner ≠ pid := fun own => by
  rw [serializeTxWithCpi_readPubkey, serializeTxWithCpi_readPubkey] at ne
  exact ne (((serializeTx_slot_info c metas sg ix pid hB hn nd).2.2.2.2.1.trans own).trans
    (serializeTx_progId_eq c metas sg ix pid hB).symm)

/-- The full region of a non-duplicate slot that is not `pid`-owned misses the committed part of every slot
    holding the `pid`-owned `Market` at `key`. -/
theorem foreign_slot_misses (hB : AgaveTxBounds c metas sg ix) {key : Pubkey} {mk : ChainAcct}
    (hOld : c.accts key = some mk) (hMkt : IsMktAcct pid mk) {n j : Nat} (hn : n < metas.length)
    (hj : j < metas.length)
    (nd : ((txAccSpecs c metas sg)[n]'(by simpa only [txAccSpecs_length] using hn)).isDup = false)
    (ndj : ((txAccSpecs c metas sg)[j]'(by simpa only [txAccSpecs_length] using hj)).isDup = false)
    (own : (c.acctOrEmpty (metas[n]'hn).key).owner ≠ pid) (hkj : (metas[j]'hj).key = key) {x : Ptr}
    (h : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas sg) n) (c.acctOrEmpty (metas[n]'hn).key).data.size x) :
    ¬ SlotBody (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) x := by
  have accJ : c.acctOrEmpty (metas[j]'hj).key = mk := by rw [hkj, Chain.acctOrEmpty, hOld]
  have hInc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have h2 := h.2
  refine slot_misses hB hn hj nd ndj (fun e => ?_) (accJ ▸ hMkt.2.1) (x := x) h.1 (by omega)
  subst e
  exact own (accJ ▸ hMkt.1)

/-- **Slot facts after the Op 23 prep loop.** A state that agrees with the serialized input above the stack top
    is a frame of the slot bundle with no dirty slot, and every non-duplicate slot keeps its 88 header bytes and
    has room for its header, data and growth. -/
theorem prep_slots {m : Nat} (b : TxSlotBundle c metas sg ix pid m) {s sP : SvmState} {ixLen : UInt64}
    (hv : ValidSerializedInput s ACC_MEM_LO (txAccSpecs c metas sg) ixLen) (bm : ∀ x : Ptr, b.sPre.mem x = s.mem x)
    (agP : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → sP.mem x = s.mem x) :
    MemStackOr b.sPre sP (b.inDirtySlots []) ∧
    (∀ {n : Nat} (hn : n < (txAccSpecs c metas sg).length), ((txAccSpecs c metas sg)[n]).isDup = false →
      ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c metas sg) n).toNat ∧
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) n).toNat + 88 +
        (sP.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) n + ABI.accDataLenOffset)).toNat + 10240 + 8 <
          2 ^ 64) ∧
    ∀ {n : Nat} (hn : n < (txAccSpecs c metas sg).length), ((txAccSpecs c metas sg)[n]).isDup = false →
      AccMemUnchanged b.sPre sP (b.slotPtr n) 88 := by
  have top : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  refine ⟨fun x hx => (agP x (Nat.le_of_not_lt fun lt => hx (.inl lt))).trans (bm x).symm, fun {n} hn nd => ?_,
    fun hn nd x hx => (bm x).trans (agP x (Nat.le_trans (Nat.le_trans top (slot_room hv hn nd).1) hx.1)).symm⟩
  have r := slot_room hv hn nd
  have l80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) n) (b := ABI.accDataLenOffset)
    (by omega)
  rw [readU64_eq_of_memEqRange (s1 := sP) (s2 := s) (by omega) fun x hx => agP x (by
    have := hx.1
    omega)]
  exact r

/-- **Op 23 (`TradeWithMatcher`).** The handler only writes solvent bytes of the offered markets, the `Dex`
    record, the two portfolios and (through the untrusted matcher CPI) the matcher context account, which is
    owned by the matcher program and so is never a `pid`-owned `Market`. Every existing `Market` keeps its
    owner, size and every 8-byte read (`byteArrayReadU64`) lying wholly inside a field of `F`, for `F` disjoint
    from the solvent offsets. Fields shorter than 8 bytes are not covered. -/
theorem tradeWithMatcher_keeps {written F : List FieldSpan} (hB : AgaveTxBounds c metas sg ix)
    (hDisj : FieldSpan.allDisjoint F written = true) (hFit : ∀ w ∈ written, w.off.toNat + w.size.toNat ≤ 464)
    (hM : ∀ m x, SolventW m x → inFieldSpansOff written (x - m).toNat)
    {key : Pubkey} {mk : ChainAcct} (hOld : c.accts key = some mk) (hMkt : IsMktAcct pid mk)
    (run : handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    ∃ a', (commitTx c metas sg post).accts key = some a' ∧ a'.owner = mk.owner ∧ a'.data.size = mk.data.size ∧
      ∀ f ∈ F, ∀ off : Nat, f.off.toNat ≤ off → off + 8 ≤ f.off.toNat + f.size.toNat →
        byteArrayReadU64 a'.data off = byteArrayReadU64 mk.data off := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas sg ix pid hCpi hB
  have hsp : (serializeTxWithCpi c metas sg ix pid hCpi).stackSp.toNat = STACK_MEM_HI.toNat := rfl
  have top : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat ∧ ACC_MEM_LO.toNat < 2 ^ 64 ∧ 65536 ≤ STACK_MEM_HI.toNat := by
    decide
  generalize hs : serializeTxWithCpi c metas sg ix pid hCpi = s at run hv hsp
  unfold handleTradeWithMatcher at run
  svm_symexec run using [TradeWithMatcherPrefixAccs.unpack, @LeanSVM.Verify.unpack6, getClockSlot_foot]
  rcases a with ⟨a0, a1, a2, a3, a4, a5, ixP, pidP⟩
  obtain ⟨⟨⟩, -⟩ := (pure_ok_iff ..).mp hmatch_1
  obtain ⟨-, hL, rfl, rfl, rfl, rfl, rfl, rfl, -, -, n0, n1, -, n3, -, n5⟩ := hv.parseStrict6_ok hparse_1
  cases hv.parseIxOnly_valid.symm.trans hparse
  obtain ⟨afterMkts, sP, hPrep, run⟩ := (bind_ok_iff ..).mp run
  dsimp only at hcursor hreq_1 hreq_2 hreq_6 hs₁₅ hPrep run howned_1 howned_1_1 howned_1_2 hkey_4 hkeyNe_1
  generalize (s.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + 1)).toUInt64 = k at *
  have c40 : s₁₆.readU64 (ctxBuf + 40) = k := by svm_frame_close
  have g1 : ctxBuf.toNat + 56 = reqBuf.toNat := by svm_frame_arith
  have g2 : reqBuf.toNat + 416 = mktArr.toNat := by svm_frame_arith
  have g3 : mktArr.toNat + 64 ≤ s.stackSp.toNat := by svm_frame_arith
  have g4 : s.stackSp.toNat ≤ mktArr.toNat + 64 + 40 := by svm_frame_arith
  have sp16 : s₁₆.stackSp.toNat = ctxBuf.toNat := by svm_frame_arith
  have c24 : s₁₆.readU64 (ctxBuf + 24) = mktArr := by svm_frame_close
  have c32 : s₁₆.readU64 (ctxBuf + 32) = reqBuf := by svm_frame_close
  have ag16 (x : Ptr) (lo : STACK_MEM_HI.toNat ≤ x.toNat) : s₁₆.mem x = s.mem x :=
    (hframe.weaken_below (V := fun _ => False) (by
      foot_sub [UInt64.toNat_sub _ reqBuf, UInt64.toNat_sub _ ctxBuf])).mem x fun h =>
        h.elim (fun lt => absurd lt (by omega)) id
  have k8 : k.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hreq_1.2
  have lenLt := hv.lenLt64
  have hn : 6 + k.toNat ≤ (txAccSpecs c metas sg).length := by
    have := UInt64.le_iff_toNat_le.mp hreq_2
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt lenLt, show (6 : UInt64).toNat = 6 from rfl,
      Nat.mod_eq_of_lt (by omega)] at this
    exact this
  obtain ⟨fP, spP, rfl, entP⟩ := prep_ent mkt0 ctxBuf 0 s s₁₆ sP afterMkts hv (fun x lo => ag16 x (by omega))
    ⟨by omega, by omega, by omega⟩ (by omega) c24 c32 c40 hreq_1.2 hn
    (SvmStep.ok.inj (hcursor.symm.trans (hv.nextCursor_at (k := 5) (by omega)))).1
    (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)) (fun j hj => (Nat.not_lt_zero _ (UInt64.lt_iff_toNat_lt.mp hj)).elim)
    hPrep
  have agP (x : Ptr) (lo : STACK_MEM_HI.toNat ≤ x.toNat) : sP.mem x = s.mem x :=
    (fP.mem x fun h => h.elim (fun lt => absurd lt (by omega)) fun w => absurd w.2 (by omega)).trans (ag16 x lo)
  have len6 : 6 ≤ metas.length := txAccSpecs_length c metas sg ▸ hL
  let b : TxSlotBundle c metas sg ix pid metas.length := ⟨hB, Nat.le_refl _, fun i =>
    !((txAccSpecs c metas sg)[i.val]'(by simpa only [txAccSpecs_length] using i.isLt)).isDup, fun i h => by
      simpa only [Bool.not_eq_true'] using h⟩
  have bm (x : Ptr) : b.sPre.mem x = s.mem x := hs ▸ rfl
  have bnd {i : Fin metas.length} (h : ((txAccSpecs c metas sg)[i.val]'(by
      simpa only [txAccSpecs_length] using i.isLt)).isDup = false) : b.nonDup i = true := by
    show (!_) = true
    rw [h]
    rfl
  obtain ⟨hPre, room, hHdr⟩ := prep_slots b hv bm agP
  have dpr {n : Nat} (hn : n < (txAccSpecs c metas sg).length) (nd : ((txAccSpecs c metas sg)[n]).isDup = false) :
      ACC_MEM_LO.toNat ≤ (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) n)).toNat ∧
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) n)).toNat + 976 ≤ 2 ^ 64 := by
    have r := slot_room hv hn nd
    have := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) n) (by omega)
    omega
  have r5 := room (n := 5) (by omega) n5
  have r3 := room (n := 3) (by omega) n3
  have spP : sP.stackSp.toNat = ctxBuf.toNat := (congrArg UInt64.toNat spP).trans sp16
  split at run
  case' isTrue =>
    rename_i hge
    svm_symexec run using [isNonDupAcc]
    obtain ⟨_, sC, hCall, run⟩ := (bind_ok_iff ..).mp run
    have hlt : 6 + k.toNat < (txAccSpecs c metas sg).length := by
      have := UInt64.le_iff_toNat_le.mp hge
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt lenLt, show (7 : UInt64).toNat = 7 from rfl,
        Nat.mod_eq_of_lt (by omega)] at this
      omega
    have nd6 := nonDup_of_marker_on_validInput hv hlt ((agP _ (by
      have := hv.accPtr_toNat (Nat.le_of_lt hlt)
      omega)).symm.trans hreq_7)
    have r6 := room hlt nd6
    have stk := matcherCpi_three_stack (by omega) (by omega) r5.1 (by omega) r6.1 (by omega) r3.1 (by omega) hCall
    have cf := b.callExternalSigned3_bundle_preserves_other_slots (i0 := ⟨5, by omega⟩)
      (i1 := ⟨6 + k.toNat, txAccSpecs_length c metas sg ▸ hlt⟩) (i2 := ⟨3, by omega⟩)
      (bnd n5) (bnd nd6) (bnd n3) hPre (hHdr (n := 5) (by omega) n5) (hHdr hlt nd6) (hHdr (n := 3) (by omega) n3)
      (by omega) (by omega) (matcherCpi_three ▸ hCall)
    have acc : MemStackOr sP sC (b.inDirtySlots [5]) := cf.2.2.2.2.1
    have spC := cf.1
  case' isFalse =>
    obtain ⟨_, sC, hCall, run⟩ := (bind_ok_iff ..).mp run
    have stk := matcherCpi_single_stack (by omega) (by omega) r5.1 (by omega) hCall
    have cf := b.callExternalSigned1_bundle_preserves_other_slots (i0 := ⟨5, by omega⟩)
      (bnd n5) hPre (hHdr (n := 5) (by omega) n5) (by omega) (by omega) (matcherCpi_single ▸ hCall)
    have acc : MemStackOr sP sC (b.inDirtySlots [5]) := cf.2.2.2.2.1
    have spC := cf.1
  all_goals
    have spCn : sC.stackSp.toNat + 256 = sP.stackSp.toNat := by
      rw [spC, u64_sub_toNat_noWrap (by
        simp only [UInt64.reduceToNat]
        omega)]
      simp only [UInt64.reduceToNat]
      omega
    have hrC : 60000 ≤ sC.stackSp.toNat := by omega
    have tail := twm_tail (input := ACC_MEM_LO) (specs := txAccSpecs c metas sg) (dpr (n := 0) (by omega) n0)
      (dpr (n := 1) (by omega) n1) (dpr (n := 3) (by omega) n3) (fun n hn nd => dpr hn nd) hrC (by omega) (by omega)
      (by omega) hreq_1.2 (fun j hj => by
        obtain ⟨n, hn, nd, e⟩ := entP j hj
        have j8 : j.toNat < 8 := Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp hj) k8
        have ja := cell_toNat (arr := mktArr) j8 (by omega)
        refine ⟨n, hn, nd, (readU64_eq_of_memEqRange (by omega) fun x hx => stk x ?_ ?_).trans e⟩
        · have := hx.1
          omega
        · have := hx.2
          simp only [UInt64.reduceToNat] at this
          omega) run
    subst hs
    refine slotWall_keeps (pid := pid) (hCpi := hCpi) (M := SolventW) (E := b.inDirtySlots [5]) hB hDisj hFit hM hOld
      hMkt.2.1 hMkt.2.2 (fun j hj ndj hkj x hx hb => ?_) fun x lo hx => ?_
    · obtain ⟨⟨iv, il⟩, hi, -, hin⟩ := hx
      simp only [List.mem_singleton] at hi
      subst hi
      exact foreign_slot_misses hB hOld hMkt (by omega) hj n5 ndj
        (owner_ne_of_read hB (by omega) n5 fun e => hkeyNe_1 (hkey_4.symm.trans e)) hkj hin hb
    · refine (tail x lo fun w => hx (.inl ?_)).trans ((acc x fun h => h.elim (fun lt => absurd lt (by omega))
        fun h => hx (.inr h)).trans (agP x (by omega)))
      rcases w with ⟨n, hn, nd, h⟩ | h | h | h
      · exact ⟨n, hn, nd, .inl h⟩
      · exact ⟨0, by omega, n0, .inr (.inr ⟨.inl (howned_1 ▸ by decide), .inl (rec_mono (by decide) h)⟩)⟩
      · exact ⟨1, by omega, n1, .inr (.inr ⟨.inl (howned_1_1 ▸ by decide), .inl h⟩)⟩
      · exact ⟨3, by omega, n3, .inr (.inr ⟨.inl (howned_1_2 ▸ by decide), .inl h⟩)⟩

end Percolator.Verify.PromiseCoreMatcherFootprints
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreMatcherFootprints."
