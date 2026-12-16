import Percolator.Verify.AbstractVaultWithdrawCpi
import LeanSVM.Verify.SplTransport
/-! Shared transfer table and account frame operations. -/
namespace Percolator.Verify.AbstractVaultWithdrawFinal
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open Percolator Percolator.PercolatorVault LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem inAccMem_sub)
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultWithdrawCpi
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
    (h : off.toNat + len.toNat ≤ 88) : CpiBufAuto.Avoids (acc + off) len W :=
  av.sub m.2 h
theorem hdr_byte {s P : SvmState} {W : Ptr → Prop} {acc : AccountView} (f : MemStackOr s P W)
    (m : inAccMem acc 88) (av : CpiBufAuto.Avoids acc 88 W) {off : UInt64} (h : off.toNat < 88) :
    P.mem (acc + off) = s.mem (acc + off) :=
  CpiBufAuto.readU8_outside_writes f (inAccMem_sub m (off := off) (w := 1) (by omega)) (avoid_sub (len := 1) m av h)
theorem writ_frame {s P : SvmState} {W : Ptr → Prop} {acc : AccountView} (f : MemStackOr s P W)
    (pl : P.callerSlotPrivileges = s.callerSlotPrivileges) (m : inAccMem acc 88)
    (av : CpiBufAuto.Avoids acc 88 W) (h : SplTokenSpecs.accCallerWritable s acc = true) :
    SplTokenSpecs.accCallerWritable P acc = true := by
  unfold SplTokenSpecs.accCallerWritable at h ⊢
  rwa [pl, hdr_byte f m av (off := ABI.accIsWritableOffset) (by decide)]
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
  have hs : (u.stackSp - 56).toNat = u.stackSp.toNat - 56 := u64_sub_toNat_noWrap (a := u.stackSp) (b := 56) hr.1
  have hsp : (u.stackSp - 56).toNat + 56 ≤ 2 ^ 64 := by
    have := hr.1
    have := u.stackSp.toNat_lt
    omega
  unfold stk7
  simp (disch := decide) only [rd_other _ _ hsp, SvmState.readU64_writeU64_same, and_self]
theorem stk7_plain (a : Accs) (u : SvmState) : Plain u (stk7 a u) := ⟨_, _, rfl⟩
theorem stk7_frame (a : Accs) (u : SvmState) (hr : StackRoom u 56) : MemStackOr u (stk7 a u) (fun _ => False) := by
  obtain ⟨h1, h2⟩ := hr
  have hs : (u.stackSp - 56).toNat = u.stackSp.toNat - 56 := u64_sub_toNat_noWrap (a := u.stackSp) (b := 56) h1
  have lt := u.stackSp.toNat_lt
  have w : ∀ (t : SvmState) (k v : UInt64), k.toNat ≤ 48 →
      MemStackOr t (t.writeU64 (u.stackSp - 56 + k) v) (fun _ => False) := fun t k v hk => by
    have e : (u.stackSp - 56 + k).toNat = (u.stackSp - 56).toNat + k.toNat := u64_add_toNat_noWrap (by omega)
    exact CpiBufAuto.stackOnly_writeU64 v (by omega)
  have z0 : MemStackOr u { u with stackSp := u.stackSp - 56 } (fun _ => False) := fun _ _ => rfl
  unfold stk7
  have c1 := z0.trans_same (w _ 0 a.dex (by decide))
  have c2 := c1.trans_same (w _ 8 a.vaultPfl (by decide))
  have c3 := c2.trans_same (w _ 16 a.vaultAuthPda (by decide))
  have c4 := c3.trans_same (w _ 24 a.destTok (by decide))
  have c5 := c4.trans_same (w _ 32 a.mint (by decide))
  have c6 := c5.trans_same (w _ 40 a.dexVault (by decide))
  exact c6.trans_same (w _ 48 a.tokProg (by decide))
theorem hwGate_pos (a : Accs) (pay : UInt64) (w : SvmState)
    (g : GateWords w.readU64 (AccountView.dataPtr a.vaultPfl)) : hwGate a pay w = .ok () w := by
  obtain ⟨g1, fit⟩ := g
  unfold hwGate pvRequireExitGate
  have p : ((pay == 0 || w.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.totalIm) == 0) ||
      decide (w.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.totalIm) ≤
        (w.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.capital) +
          w.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.totalLockedMm)) / 5)) = true := by
    rcases g1 with h | h
    all_goals simp [h]
  svm_fwd
theorem bal_mem {s : SvmState} {acc : AccountView} (m : inAccMem acc 88)
    (hs : acc.dataPtr.toNat + (s.readU64 (acc + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (fit : SPL_TOKEN_AMOUNT_OFF.toNat + 8 ≤ (s.readU64 (acc + ABI.accDataLenOffset)).toNat) :
    inAccMem (AccountView.dataPtr acc + SPL_TOKEN_AMOUNT_OFF) 8 := by
  have ge := inAccMem_dataPtr_ge m
  have := u64_add_toNat_noWrap (a := acc.dataPtr) (b := SPL_TOKEN_AMOUNT_OFF) (by omega)
  exact ⟨by omega, by omega⟩
theorem av_sub {b n p l : UInt64} {F : Ptr → Prop} (h : CpiBufAuto.Avoids b n F) (h1 : b.toNat ≤ p.toNat)
    (h2 : p.toNat + l.toNat ≤ b.toNat + n.toNat) : CpiBufAuto.Avoids p l F :=
  fun x hx => h x (inSpan_mono h1 h2 hx)
/-- A word of an account's data region avoids a footprint that avoids the whole account. -/
theorem av_data {r : AccountView} {F : Ptr → Prop} {off len : UInt64} (m : inAccMem r 88)
    (mD : inAccMem (AccountView.dataPtr r) 152) (h : CpiBufAuto.Avoids r 240 F)
    (ho : off.toNat + len.toNat ≤ 152) : CpiBufAuto.Avoids (AccountView.dataPtr r + off) len F := by
  have e240 : (240 : UInt64).toNat = 240 := rfl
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
  unfold RecFactsV at rf ⊢
  rwa [CpiBufAuto.readU64_outside_writes f (CpiBufAuto.inAccMem_sub mR (off := PvRecOff.shares) (w := 8) (by omega))
      (av_data mHr mR avR (by omega)),
    CpiBufAuto.readU32_outside_writes f (CpiBufAuto.inAccMem_sub mR (off := PvRecOff.magic) (w := 4) (by omega))
      (av_data mHr mR avR (by omega)),
    CpiBufAuto.readU64_outside_writes f (CpiBufAuto.inAccMem_hdr_lamports mHo) (avoid_sub mHo avO (by decide)),
    CpiBufAuto.readU64_outside_writes f (CpiBufAuto.inAccMem_hdr_lamports mHr)
      (avoid_sub mHr (av_sub avR (Nat.le_refl _) (Nat.add_le_add_left (by decide) _)) (by decide))]
theorem foot_frame {s u : SvmState} {W : Ptr → Prop} (f : MemStackOr s u W) {accs : List AccountView}
    (mem : ∀ x ∈ accs, inAccMem x 88) (av : ∀ x ∈ accs, CpiBufAuto.Avoids x 88 W) {x : Ptr}
    (h : CpiFoot u accs x) : CpiFoot s accs x := by
  obtain ⟨y, hy, h1, h2⟩ := h
  refine ⟨y, hy, h1, ?_⟩
  rwa [← CpiBufAuto.readU64_outside_writes f (CpiBufAuto.inAccMem_hdr_dataLen (mem y hy))
    (avoid_sub (mem y hy) (av y hy) (by decide))]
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
end Percolator.Verify.AbstractVaultWithdrawFinal
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultWithdrawFinal."
