import Percolator.Verify.TypedVaultQueueCpiDepNav
import Percolator.Verify.TypedVaultQueueNiReadback
import LeanSVM.Verify.Hygiene

/-!
Key-pinning, `ValidSerializedInput`, and handler-entry helpers for compiled
`PercolatorVault.dispatch` Op 2 (`DepositVault`) on `serializeTxWithLinkedCpi`.
-/

namespace Percolator.Verify.TypedVaultQueueCpiDepKeys

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.TxCommitFrame
open Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerVaultDeposit
open Percolator.Verify.TypedVaultQueueNiReadback

private theorem validInput_of_mem_eq {s1 s2 : SvmState} {input : Ptr}
    {accs : List SerializedAccSpec} {ixLen : UInt64} (hMem : s2.mem = s1.mem)
    (hV : ValidSerializedInput s1 input accs ixLen) :
    ValidSerializedInput s2 input accs ixLen := by
  have h8 (a : Ptr) : s2.readU8 a = s1.readU8 a := by simp only [SvmState.readU8, hMem]
  have h64 (a : Ptr) : s2.readU64 a = s1.readU64 a := by
    simp only [SvmState.readU64, SvmState.readU32, hMem]
  have hPk (a : Ptr) : readPubkey s2 a = readPubkey s1 a := by simp only [readPubkey, h64]
  refine ⟨hV.aboveAccLo, hV.noWrap, hV.lenLt64, (h64 _).trans hV.numAccsEq, ?_, (h64 _).trans hV.ixLenEq⟩
  intro k hk
  have hs := hV.slotsValid k hk
  unfold ValidAccSlot at hs ⊢
  cases hDup : (accs[k]'hk).isDup
  · simp only [hDup, Bool.false_eq_true, ↓reduceIte] at hs ⊢
    refine ⟨(h8 _).trans hs.1, (h8 _).trans hs.2.1, (h8 _).trans hs.2.2.1, (h8 _).trans hs.2.2.2.1,
      (hPk _).trans hs.2.2.2.2.1, (hPk _).trans hs.2.2.2.2.2.1, (h64 _).trans hs.2.2.2.2.2.2.1,
      (h64 _).trans hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2⟩
  · simp only [hDup, ↓reduceIte] at hs ⊢
    exact ⟨(h8 _).trans hs.1, hs.2⟩

theorem validInput_linkedCpi {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {hCpi : VerifyCpiHandler} {linked : List (List UInt8)}
    (bounds : AgaveTxBounds c metas sg ix) :
    ValidSerializedInput (serializeTxWithLinkedCpi c metas sg ix progId hCpi linked)
      ACC_MEM_LO (txAccSpecs c metas sg) (UInt64.ofNat ix.size) :=
  validInput_of_mem_eq (s1 := serializeTxWithCpi c metas sg ix progId hCpi) rfl
    (serializeTxWithCpi_valid_input_of_bounds c metas sg ix progId hCpi bounds)

theorem dep_dispatch_to_handler {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {linked : List (List UInt8)}
    {post : SvmState} (bounds : AgaveTxBounds c metas sg ix) (hIx : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = 2)
    (run : PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithLinkedCpi c metas sg ix progId hCpi linked) = .ok () post) :
    handleDepositVault ACC_MEM_LO
      (serializeTxWithLinkedCpi c metas sg ix progId hCpi linked) = .ok () post := by
  have hV := validInput_linkedCpi (hCpi := hCpi) (linked := linked) (progId := progId) bounds
  have hRd := ChainLiveness.serializeTx_ix_readU8 c metas sg ix progId bounds 0 hIx
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, hOp] at hRd
  exact vault_dispatch_deposit_run hV.parseIxOnly_valid hRd run

theorem dep_handler_perc_eq {input : Ptr} {s t : SvmState}
    {a : DepositAccounts} (adm : DepositAdmission a input s)
    (run : handleDepositVault input s = .ok () t) :
    readPubkey s (AccountView.keyPtr a.percProg) = readPubkey s (a.vault.dataPtr + PvOff.percProg) := by
  unfold handleDepositVault at run
  svm_symexec run using [checkPvVault, PercolatorVault.requireNonDup, checkSplTokenProg]
  have hP := (SvmStep.ok.inj (adm.parsed.symm.trans hparse)).1
  have hV : vault = a.vault := (congrArg (fun r => r.2.1) hP).symm
  subst hV
  have h1 : receipt = a.receipt := (SvmStep.ok.inj (adm.next0.symm.trans hcursor)).1.symm
  subst h1
  have h2 : depositor = a.depositor := (SvmStep.ok.inj (adm.next1.symm.trans hcursor_1)).1.symm
  subst h2
  have h3 : depositorTok = a.depositorTok := (SvmStep.ok.inj (adm.next2.symm.trans hcursor_2)).1.symm
  subst h3
  have h4 : dex = a.dex := (SvmStep.ok.inj (adm.next3.symm.trans hcursor_3)).1.symm
  subst h4
  have h5 : vaultPfl = a.vaultPfl := (SvmStep.ok.inj (adm.next4.symm.trans hcursor_4)).1.symm
  subst h5
  have h6 : mint = a.mint := (SvmStep.ok.inj (adm.next5.symm.trans hcursor_5)).1.symm
  subst h6
  have h7 : dexVault = a.dexVault := (SvmStep.ok.inj (adm.next6.symm.trans hcursor_6)).1.symm
  subst h7
  have h8 : tokProg = a.tokProg := (SvmStep.ok.inj (adm.next7.symm.trans hcursor_7)).1.symm
  subst h8
  have h9 : percProg = a.percProg := (SvmStep.ok.inj (adm.next8.symm.trans hcursor_8)).1.symm
  subst h9
  assumption

private theorem writeU64_mem_out (st : SvmState) (p v x : Ptr) (h : ¬ inSpan p 8 x)
    (hNW : p.toNat + 8 ≤ 2 ^ 64) : (st.writeU64 p v).mem x = st.mem x := by
  have hNe (k : Nat) (hk : k < 8) : (x == p + UInt64.ofNat k) = false :=
    beq_false_of_ne (fun he => h (by
      unfold inSpan
      have hAdd : (p + UInt64.ofNat k).toNat = p.toNat + k := u64_add_ofNat_toNat_noWrap (by omega)
      rw [he, hAdd]
      change p.toNat ≤ p.toNat + k ∧ p.toNat + k < p.toNat + 8
      omega))
  have h0 : (x == p) = false := by
    simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] using hNe 0 (by decide)
  have h1 : (x == p + 1) = false := hNe 1 (by decide)
  have h2 : (x == p + 2) = false := hNe 2 (by decide)
  have h3 : (x == p + 2 + 1) = false := by
    rw [u64_add_assoc]
    exact hNe 3 (by decide)
  have h4 : (x == p + 4) = false := hNe 4 (by decide)
  have h5 : (x == p + 4 + 1) = false := by
    rw [u64_add_assoc]
    exact hNe 5 (by decide)
  have h6 : (x == p + 4 + 2) = false := by
    rw [u64_add_assoc]
    exact hNe 6 (by decide)
  have h7 : (x == p + 4 + 2 + 1) = false := by
    rw [u64_add_assoc, u64_add_assoc]
    exact hNe 7 (by decide)
  simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8,
    h0, h1, h2, h3, h4, h5, h6, h7, Bool.false_eq_true, ↓reduceIte]

theorem dep_prefix_pfl_eq {a : DepositAccounts} {amount minOut slot nav : UInt64}
    {s t : SvmState} (room : MathSpecs.StackRoom s 2400)
    (hSpPflK : SpanValid (AccountView.keyPtr a.vaultPfl) 32)
    (hSpV : SpanValid a.vault.dataPtr PvOff.size)
    (run : depositPrefix a amount s = .ok (minOut, slot, nav) t) :
    readPubkey s (AccountView.keyPtr a.vaultPfl) =
      readPubkey s (a.vault.dataPtr + PvOff.vaultPortfolio) := by
  unfold depositPrefix at run
  obtain ⟨opt, u, hOpt, run⟩ := (bind_ok_iff ..).mp run
  have hP1 : PureM (OracleAmmMatcher.ammOptIxU64 a.ix 17 9) := by
    unfold OracleAmmMatcher.ammOptIxU64
    exact SvmPeel.PureOp.pureM
  rw [hP1 s opt u hOpt] at run
  obtain ⟨sl, u1, hClk, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨cnt, u2, hCnt, _⟩ := (bind_ok_iff ..).mp run
  unfold pvDepositMktCount at hCnt
  svm_symexec hCnt 4
  have hEqU1 : readPubkey u1 (AccountView.keyPtr a.vaultPfl) =
      readPubkey u1 (a.vault.dataPtr + PvOff.vaultPortfolio) := hreq
  have hClkMem : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → u1.mem x = s.mem x := by
    unfold PercolatorVault.getClockSlot at hClk
    obtain ⟨buf, s1, hAl, hClk⟩ := (bind_ok_iff ..).mp hClk
    obtain ⟨rc, s2, hSys, hClk⟩ := (bind_ok_iff ..).mp hClk
    obtain ⟨_, s3, hRq, hLd⟩ := (bind_ok_iff ..).mp hClk
    cases hAl
    have hEq2 : s2 = u1 := by
      have h1 : s3 = s2 := by
        unfold SolanaM.require at hRq
        split at hRq
        · cases hRq
          rfl
        · cases hRq
      have h2 : u1 = s3 := by
        unfold loadU64 at hLd
        cases hLd
        rfl
      rw [h2, h1]
    subst hEq2
    intro x hx
    unfold sysGetClock at hSys
    split at hSys
    · cases hSys
      rfl
    · split at hSys
      · cases hSys
      · cases hSys
        have hLo := room.1
        have hHi := room.2
        have hMax : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
        have hB : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := by
          rw [UInt64.toNat_sub_of_le s.stackSp 40 (UInt64.le_iff_toNat_le.mpr (by
            change 40 ≤ s.stackSp.toNat
            omega))]
          rfl
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have hOut (st0 : SvmState) (k v : UInt64) (hk : k.toNat + 8 ≤ 40) :
            (st0.writeU64 (s.stackSp - 40 + k) v).mem x = st0.mem x := by
          have hAdd : (s.stackSp - 40 + k).toNat = (s.stackSp - 40).toNat + k.toNat :=
            u64_add_toNat_noWrap (by omega)
          exact writeU64_mem_out st0 (s.stackSp - 40 + k) v x (fun hIn => by
            unfold inSpan at hIn
            rw [hAdd, h8] at hIn
            omega) (by omega)
        have h40 : ((40 : UInt64) + 7 &&& (18446744073709551608 : UInt64)) = 40 := by decide
        rw [h40, hOut _ 32 _ (by decide), hOut _ 24 _ (by decide), hOut _ 16 _ (by decide),
          hOut _ 8 _ (by decide)]
        exact writeU64_mem_out _ (s.stackSp - 40) _ x (fun hIn => by
          unfold inSpan at hIn
          rw [hB, h8] at hIn
          omega) (by omega)
  have hEqPk {p : Ptr} (hAb : STACK_MEM_HI.toNat ≤ p.toNat) (hNW : p.toNat + 32 ≤ 2 ^ 64) :
      readPubkey u1 p = readPubkey s p :=
    readPubkey_eq_of_memEqRange hNW (fun x hx => by
      unfold inSpan at hx
      exact hClkMem x (by omega))
  have hVP := hSpV.subspan (off := PvOff.vaultPortfolio) (subSz := 32) (by decide)
  have h1 := hEqPk hSpPflK.1 (Nat.le_of_lt hSpPflK.2)
  have h2 := hEqPk hVP.1 (Nat.le_of_lt hVP.2)
  exact h1.symm.trans (hEqU1.trans h2)

theorem slot0_readPubkey_pre {progId vaultKey : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {linked : List (List UInt8)}
    {n : Nat} (b : TxSlotBundle c metas sg ix progId n) (hn : 0 < n)
    (hNd0 : b.nonDup ⟨0, hn⟩ = true) (hK0 : b.key ⟨0, hn⟩ = vaultKey)
    (hSz0 : (b.acct ⟨0, hn⟩).data.size = PvOff.size.toNat)
    (off : UInt64) (hFit : off.toNat + 32 ≤ PvOff.size.toNat) :
    readPubkey (serializeTxWithLinkedCpi c metas sg ix progId hCpi linked) (b.dataPtr 0 + off) =
      byteArrayReadPubkey (c.acctOrEmpty vaultKey).data off.toNat := by
  let s0 := serializeTxWithLinkedCpi c metas sg ix progId hCpi linked
  have hW (k : Nat) (hk : k < 4) :
      s0.readU64 (b.dataPtr 0 + off + UInt64.ofNat (8 * k)) =
        byteArrayReadU64 (c.acctOrEmpty vaultKey).data (off.toNat + 8 * k) := by
    have hS := serializeTx_slot_readU64 c metas sg ix progId b.hB
      (Nat.lt_of_lt_of_le hn b.hLen) (b.hNonDup ⟨0, hn⟩ hNd0) (off.toNat + 8 * k)
      (by change off.toNat + 8 * k + 8 ≤ (b.acct ⟨0, hn⟩).data.size
          rw [hSz0]
          omega)
    have hOffEq : b.dataPtr 0 + off + UInt64.ofNat (8 * k) =
        b.dataPtr 0 + UInt64.ofNat (off.toNat + 8 * k) := by
      rw [u64_add_assoc, UInt64.ofNat_add, UInt64.ofNat_toNat]
    rw [hOffEq]
    have hRdEq : s0.readU64 (b.dataPtr 0 + UInt64.ofNat (off.toNat + 8 * k)) =
        (serializeTx c metas sg ix progId).readU64
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) +
            UInt64.ofNat (off.toNat + 8 * k)) := rfl
    rw [hRdEq, hS]
    have hM0 : (metas[0]'(Nat.lt_of_lt_of_le hn b.hLen)).key = vaultKey := hK0
    rw [hM0]
  unfold readPubkey byteArrayReadPubkey
  have h0 := hW 0 (by decide)
  have h1 := hW 1 (by decide)
  have h2 := hW 2 (by decide)
  have h3 := hW 3 (by decide)
  simp only [Nat.mul_zero, Nat.add_zero, show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at h0
  simp only [show UInt64.ofNat (8 * 1) = 8 from rfl, show 8 * 1 = 8 from rfl] at h1
  simp only [show UInt64.ofNat (8 * 2) = 16 from rfl, show 8 * 2 = 16 from rfl] at h2
  simp only [show UInt64.ofNat (8 * 3) = 24 from rfl, show 8 * 3 = 24 from rfl] at h3
  change Pubkey.mk (s0.readU64 (b.dataPtr 0 + off)) (s0.readU64 (b.dataPtr 0 + off + 8))
    (s0.readU64 (b.dataPtr 0 + off + 16)) (s0.readU64 (b.dataPtr 0 + off + 24)) = _
  rw [h0, h1, h2, h3]

#print axioms validInput_linkedCpi
#print axioms dep_dispatch_to_handler
#print axioms dep_handler_perc_eq
#print axioms dep_prefix_pfl_eq
#print axioms slot0_readPubkey_pre

end Percolator.Verify.TypedVaultQueueCpiDepKeys

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueCpiDepKeys."
