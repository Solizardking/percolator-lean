import Percolator.Verify.TypedVaultWithdrawCpi
import LeanSVM.Verify.SplTransport
/-! Shared transfer table and account frame operations. -/
namespace Percolator.Verify.TypedVaultWithdrawFinal
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open Percolator Percolator.PercolatorVault LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem inAccMem_sub)
open Percolator.Verify.TypedReduceOnlyForward Percolator.Verify.TypedReduceOnlyForwardStep
open Percolator.Verify.TypedVaultWithdrawExists Percolator.Verify.TypedVaultWithdrawCpi

/-- The seven accounts of the Core `WithdrawCollateral` CPI. -/
abbrev Seven (a : Accs) : List AccountView :=
  [a.dex, a.vaultPfl, a.vaultAuthPda, a.destTok, a.mint, a.dexVault, a.tokProg]

/-- Accounts whose header words the Core payment premises read. -/
abbrev Hdrs (a : Accs) : List AccountView := Seven a ++ [a.vault, a.percProg]

/-- The memory-dependent premises of the Core payment (account keys, writability, geometry), at a state. -/
structure CpiMemH (a : Accs) (bump : UInt8) (s : SvmState) : Prop where
  nodup : ((Seven a).map (accKey s)).Nodup
  wDex : SplTokenSpecs.accCallerWritable s a.dex = true
  wPfl : SplTokenSpecs.accCallerWritable s a.vaultPfl = true
  wDest : SplTokenSpecs.accCallerWritable s a.destTok = true
  wDexV : SplTokenSpecs.accCallerWritable s a.dexVault = true
  pdaEq : pdaDerive (pda3SeedsBytes TAG_PV_AUTH (readPubkey s (AccountView.keyPtr a.vault)) bump)
    s.callerProgramId = pubkeyToBytes (accKey s a.vaultAuthPda)
  offCurve : ConcreteIsOffCurvePda (accKey s a.vaultAuthPda)
  link : s.linkedCalleeProgs.contains (pubkeyToBytes (accKey s a.percProg)) = true
  geom : VtGeom s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg

theorem avoid_sub {acc off len : UInt64} {W : Ptr → Prop} (m : inAccMem acc 88) (av : CpiBufAuto.Avoids acc 88 W)
    (h : off.toNat + len.toNat ≤ 88) : CpiBufAuto.Avoids (acc + off) len W := by
  exact av.sub m.2 h

theorem hdr_byte {s P : SvmState} {W : Ptr → Prop} {acc : AccountView} (f : MemStackOr s P W)
    (m : inAccMem acc 88) (av : CpiBufAuto.Avoids acc 88 W) {off : UInt64} (h : off.toNat < 88) :
    P.mem (acc + off) = s.mem (acc + off) := by
  have m1 : inAccMem (acc + off) 1 := inAccMem_sub m (off := off) (w := 1) (by omega)
  have e1 : (1 : UInt64).toNat = 1 := rfl
  have a1 := avoid_sub (off := off) (len := 1) m av (by omega)
  exact CpiBufAuto.readU8_outside_writes f m1 a1

theorem writ_frame {s P : SvmState} {W : Ptr → Prop} {acc : AccountView} (f : MemStackOr s P W)
    (pl : P.callerSlotPrivileges = s.callerSlotPrivileges) (m : inAccMem acc 88)
    (av : CpiBufAuto.Avoids acc 88 W) (h : SplTokenSpecs.accCallerWritable s acc = true) :
    SplTokenSpecs.accCallerWritable P acc = true := by
  have b := hdr_byte f m av (off := ABI.accIsWritableOffset) (by decide)
  unfold SplTokenSpecs.accCallerWritable at h ⊢
  rw [pl, b]
  exact h

/-- The caller state just before `cpiVaultTransfer7`: a 56-byte stack table of the seven account pointers. -/
def stk7 (a : Accs) (u : SvmState) : SvmState :=
  let sp := u.stackSp - 56
  ((((((({ u with stackSp := sp }.writeU64 (sp + 0) a.dex).writeU64 (sp + 8) a.vaultPfl).writeU64 (sp + 16)
    a.vaultAuthPda).writeU64 (sp + 24) a.destTok).writeU64 (sp + 32) a.mint).writeU64 (sp + 40)
    a.dexVault).writeU64 (sp + 48) a.tokProg)

theorem hwCpi_eq (a : Accs) (pay mk nm : UInt64) (u : SvmState) (hp : pay > 0) :
    hwCpi a pay mk nm u = (cpiVaultTransfer7 a.percProg (u.stackSp - 56) IxOp.withdrawCollateral pay
      (AccountView.keyPtr a.vault) ((stk7 a u).readU8 (AccountView.dataPtr a.vault + PvOff.pdaBump)) 1 mk nm >>=
      fun _ => hwGate a pay) (stk7 a u) := by
  unfold hwCpi
  simp only [hp, ↓reduceIte]
  rfl

theorem rd_other (t : SvmState) (sp : UInt64) (hsp : sp.toNat + 56 ≤ 2 ^ 64) (i j : UInt64) (hi : i.toNat ≤ 48)
    (hj : j.toNat ≤ 48) (hd : i.toNat + 8 ≤ j.toNat ∨ j.toNat + 8 ≤ i.toNat) (v : UInt64) :
    (t.writeU64 (sp + i) v).readU64 (sp + j) = t.readU64 (sp + j) := by
  have e1 : (sp + i).toNat = sp.toNat + i.toNat := u64_add_toNat_noWrap (by omega)
  have e2 : (sp + j).toNat = sp.toNat + j.toNat := u64_add_toNat_noWrap (by omega)
  have e8 : (8 : UInt64).toNat = 8 := rfl
  refine readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) ?_
  unfold spansDisjoint
  omega

theorem stk7_table (a : Accs) (u : SvmState) (hr : StackRoom u 56) :
    (stk7 a u).readU64 (u.stackSp - 56 + 0) = a.dex ∧ (stk7 a u).readU64 (u.stackSp - 56 + 8) = a.vaultPfl ∧
    (stk7 a u).readU64 (u.stackSp - 56 + 16) = a.vaultAuthPda ∧ (stk7 a u).readU64 (u.stackSp - 56 + 24) = a.destTok ∧
    (stk7 a u).readU64 (u.stackSp - 56 + 32) = a.mint ∧ (stk7 a u).readU64 (u.stackSp - 56 + 40) = a.dexVault ∧
    (stk7 a u).readU64 (u.stackSp - 56 + 48) = a.tokProg := by
  have hs : (u.stackSp - 56).toNat = u.stackSp.toNat - 56 := u64_sub_toNat_noWrap (a := u.stackSp) (b := 56) (by
    have e : (56 : UInt64).toNat = 56 := rfl
    have := hr.1
    omega)
  have hsp : (u.stackSp - 56).toNat + 56 ≤ 2 ^ 64 := by
    have := hr.1
    have := hr.2
    have := UInt64.toNat_lt STACK_MEM_HI
    omega
  unfold stk7
  simp (disch := decide) only [rd_other _ _ hsp, SvmState.readU64_writeU64_same]
  exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem stk7_plain (a : Accs) (u : SvmState) : Plain u (stk7 a u) := ⟨_, _, rfl⟩

theorem stk7_frame (a : Accs) (u : SvmState) (hr : StackRoom u 56) : MemStackOr u (stk7 a u) (fun _ => False) := by
  have hs : (u.stackSp - 56).toNat = u.stackSp.toNat - 56 := u64_sub_toNat_noWrap (a := u.stackSp) (b := 56) (by
    have e : (56 : UInt64).toNat = 56 := rfl
    have := hr.1
    omega)
  have w : ∀ (t : SvmState) (k v : UInt64), k.toNat ≤ 48 →
      MemStackOr t (t.writeU64 (u.stackSp - 56 + k) v) (fun _ => False) := by
    intro t k v hk
    have e : (u.stackSp - 56 + k).toNat = (u.stackSp - 56).toNat + k.toNat :=
      u64_add_toNat_noWrap (by
        have := hr.2
        have := UInt64.toNat_lt STACK_MEM_HI
        omega)
    refine CpiBufAuto.stackOnly_writeU64 v ?_
    have h1 := hr.1
    have h2 := hr.2
    omega
  have z0 : MemStackOr u { u with stackSp := u.stackSp - 56 } (fun _ => False) := fun _ _ => rfl
  unfold stk7
  have c1 := z0.trans_same (w _ 0 a.dex (by decide))
  have c2 := c1.trans_same (w _ 8 a.vaultPfl (by decide))
  have c3 := c2.trans_same (w _ 16 a.vaultAuthPda (by decide))
  have c4 := c3.trans_same (w _ 24 a.destTok (by decide))
  have c5 := c4.trans_same (w _ 32 a.mint (by decide))
  have c6 := c5.trans_same (w _ 40 a.dexVault (by decide))
  have c7 := c6.trans_same (w _ 48 a.tokProg (by decide))
  exact c7

theorem hwGate_pos (a : Accs) (pay : UInt64) (w : SvmState)
    (g : GateWords w.readU64 (AccountView.dataPtr a.vaultPfl)) : hwGate a pay w = .ok () w := by
  obtain ⟨g1, fit⟩ := g
  unfold hwGate pvRequireExitGate
  have p : ((pay == 0 || w.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.totalIm) == 0) ||
      decide (w.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.totalIm) ≤
        (w.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.capital) +
          w.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.totalLockedMm)) / 5)) = true := by
    rcases g1 with h | h
    · simp [h]
    · simp [h]
  svm_fwd

theorem bal_mem {s : SvmState} {acc : AccountView} (m : inAccMem acc 88)
    (hs : acc.dataPtr.toNat + (s.readU64 (acc + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (fit : SPL_TOKEN_AMOUNT_OFF.toNat + 8 ≤ (s.readU64 (acc + ABI.accDataLenOffset)).toNat) :
    inAccMem (AccountView.dataPtr acc + SPL_TOKEN_AMOUNT_OFF) 8 := by
  have e88 : ABI.accDataOffset.toNat = 88 := rfl
  have ed : AccountView.dataPtr acc = acc + ABI.accDataOffset := rfl
  have h1 := m.1
  have h2 := m.2
  have a1 : (acc + ABI.accDataOffset).toNat = acc.toNat + 88 := u64_add_toNat_noWrap (by omega)
  have dpn : (AccountView.dataPtr acc).toNat = acc.toNat + 88 := by
    rw [ed]
    exact a1
  have a2 : (AccountView.dataPtr acc + SPL_TOKEN_AMOUNT_OFF).toNat =
      (AccountView.dataPtr acc).toNat + SPL_TOKEN_AMOUNT_OFF.toNat := u64_add_toNat_noWrap (by omega)
  exact ⟨by omega, by omega⟩

theorem av_sub {b n p l : UInt64} {F : Ptr → Prop} (h : CpiBufAuto.Avoids b n F) (h1 : b.toNat ≤ p.toNat)
    (h2 : p.toNat + l.toNat ≤ b.toNat + n.toNat) : CpiBufAuto.Avoids p l F := by
  exact fun x hx => h x (inSpan_mono h1 h2 hx)

/-- A word of an account's data region avoids a footprint that avoids the whole account. -/
theorem av_data {r : AccountView} {F : Ptr → Prop} {off len : UInt64} (m : inAccMem r 88)
    (mD : inAccMem (AccountView.dataPtr r) 152) (h : CpiBufAuto.Avoids r 240 F)
    (ho : off.toNat + len.toNat ≤ 152) : CpiBufAuto.Avoids (AccountView.dataPtr r + off) len F := by
  have e240 : (240 : UInt64).toNat = 240 := rfl
  have e88 : ABI.accDataOffset.toNat = 88 := rfl
  have ed : (AccountView.dataPtr r).toNat = r.toNat + 88 :=
    m.add_toNat (off := ABI.accDataOffset) (by decide)
  have ep := mD.add_toNat (off := off) (by omega)
  exact av_sub h (by omega) (by omega)

theorem RecFactsV.frame {a : Accs} {burn curSh : UInt64} {s u v : SvmState} {F : Ptr → Prop}
    (rf : RecFactsV a burn curSh s u) (f : MemStackOr u v F)
    (mR : inAccMem (AccountView.dataPtr a.receipt) 152) (mHr : inAccMem a.receipt 88) (mHo : inAccMem a.owner 88)
    (avR : CpiBufAuto.Avoids a.receipt 240 F) (avO : CpiBufAuto.Avoids a.owner 88 F) :
    RecFactsV a burn curSh s v := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := rec_offs
  have om : PvRecOff.magic.toNat = 0 := by decide
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have e4 : (4 : UInt64).toNat = 4 := rfl
  have e88 : (88 : UInt64).toNat = 88 := rfl
  have e240 : (240 : UInt64).toNat = 240 := rfl
  have sh : v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares) =
      u.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares) :=
    CpiBufAuto.readU64_outside_writes f (CpiBufAuto.inAccMem_sub mR (off := PvRecOff.shares) (w := 8) (by omega))
      (av_data mHr mR avR (by omega))
  have mg : v.readU32 (AccountView.dataPtr a.receipt + PvRecOff.magic) =
      u.readU32 (AccountView.dataPtr a.receipt + PvRecOff.magic) :=
    CpiBufAuto.readU32_outside_writes f (CpiBufAuto.inAccMem_sub mR (off := PvRecOff.magic) (w := 4) (by omega))
      (av_data mHr mR avR (by omega))
  have lo : v.readU64 (a.owner + ABI.accLamportsOffset) = u.readU64 (a.owner + ABI.accLamportsOffset) :=
    CpiBufAuto.readU64_outside_writes f (CpiBufAuto.inAccMem_hdr_lamports mHo)
      (avoid_sub mHo avO (by decide))
  have lr : v.readU64 (a.receipt + ABI.accLamportsOffset) = u.readU64 (a.receipt + ABI.accLamportsOffset) :=
    CpiBufAuto.readU64_outside_writes f (CpiBufAuto.inAccMem_hdr_lamports mHr)
      (avoid_sub mHr (av_sub avR (by omega) (by omega)) (by decide))
  unfold RecFactsV at rf ⊢
  rw [sh, mg, lo, lr]
  exact rf

theorem foot_frame {s u : SvmState} {W : Ptr → Prop} (f : MemStackOr s u W) {accs : List AccountView}
    (mem : ∀ x ∈ accs, inAccMem x 88) (av : ∀ x ∈ accs, CpiBufAuto.Avoids x 88 W) {x : Ptr}
    (h : CpiFoot u accs x) : CpiFoot s accs x := by
  obtain ⟨y, hy, h1, h2⟩ := h
  refine ⟨y, hy, h1, ?_⟩
  rw [← CpiBufAuto.readU64_outside_writes f (CpiBufAuto.inAccMem_hdr_dataLen (mem y hy))
    (avoid_sub (mem y hy) (av y hy) (by decide))]
  exact h2

/-- The payout of the flat withdrawal: `floor (burn * capital / totalShares)`. -/
def payoutOf (a : Accs) (ix : LeanSVM.ByteSlice) (s : SvmState) : UInt64 :=
  UInt64.ofNat (floorMulDiv (s.readU64 (ix.ptr + 1)).toNat (capOf a s).toNat
    (s.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)).toNat)

/-- The token-balance words of the destination and the DEX vault: in account memory and untouched by the prefix. -/
structure BalHyps (a : Accs) : Prop where
  mDest : inAccMem (AccountView.dataPtr a.destTok + SPL_TOKEN_AMOUNT_OFF) 8
  mDexV : inAccMem (AccountView.dataPtr a.dexVault + SPL_TOKEN_AMOUNT_OFF) 8
  avDest : CpiBufAuto.Avoids (AccountView.dataPtr a.destTok + SPL_TOKEN_AMOUNT_OFF) 8 (Wall a)
  avDexV : CpiBufAuto.Avoids (AccountView.dataPtr a.dexVault + SPL_TOKEN_AMOUNT_OFF) 8 (Wall a)

/-- The premises of the Core `WithdrawCollateral` payment, stated at the caller state `s`. -/
structure PayHyps (a : Accs) (ix : LeanSVM.ByteSlice) (s : SvmState) : Prop where
  mem : ∀ x ∈ Hdrs a, inAccMem x 88
  slots : ∀ x ∈ Seven a, CallerAccount s x
  mems : CpiMemH a (s.readU8 (AccountView.dataPtr a.vault + PvOff.pdaBump)) s
  callerLen : s.callerProgramId.length = 32
  noBase : s.cpiBaselineMem = none
  avW : ∀ x ∈ Hdrs a, CpiBufAuto.Avoids x 88 (Wall a)
  avF : ∀ x, CpiFoot s (Seven a) x → ¬ inSpan a.receipt 240 x ∧ ¬ inSpan a.owner 88 x ∧
    ¬ inSpan (AccountView.dataPtr a.vault) PvOff.size x

/-- Core's payment contract, stable under any prefix-permitted memory (`Wall a`) and stack (`136`-byte) changes. -/
def PayContract (a : Accs) (ix : LeanSVM.ByteSlice) (s : SvmState) : Prop :=
  ∀ P, MemStackOr s P (Wall a) → Plain s P → StackStep s P 136 →
    CoreVaultWithdrawPaymentContract P a.percProg a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault
      a.tokProg (payoutOf a ix s)

/-- The post-state facts of the flat withdrawal inside footprint `F`, including exact non-wrapping natural-number
    token balance transfers (`destTok + payout`, `dexVault - payout`). -/
def WithdrawPost (a : Accs) (ix : LeanSVM.ByteSlice) (s v : SvmState) (F : Ptr → Prop) : Prop :=
  MemStackOr s v F ∧
  v.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares) =
    s.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares) - s.readU64 (ix.ptr + 1) ∧
  v.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares) =
    s.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares) -
      (if s.readU64 (ix.ptr + 1) ≥ s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
        then s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
        else s.readU64 (ix.ptr + 1)) ∧
  RecFactsV a (s.readU64 (ix.ptr + 1)) (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares)) s v ∧
  splBalance v a.destTok = splBalance s a.destTok + payoutOf a ix s ∧
  splBalance v a.dexVault = splBalance s a.dexVault - payoutOf a ix s ∧
  (splBalance v a.destTok).toNat = (splBalance s a.destTok).toNat + (payoutOf a ix s).toNat ∧
  (splBalance v a.dexVault).toNat + (payoutOf a ix s).toNat = (splBalance s a.dexVault).toNat

theorem payoutOf_toNat (a : Accs) (ix : LeanSVM.ByteSlice) (s : SvmState) (h : B1Hyp a ix (capOf a s) s) :
    (payoutOf a ix s).toNat = floorMulDiv (s.readU64 (ix.ptr + 1)).toNat (capOf a s).toNat
      (s.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)).toNat := by
  have hb := h.hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  exact AbstractVaultWithdrawPricing.prorate_nat (UInt64.le_trans hb.1.1.2 hb.1.2) _

end Percolator.Verify.TypedVaultWithdrawFinal

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultWithdrawFinal."
