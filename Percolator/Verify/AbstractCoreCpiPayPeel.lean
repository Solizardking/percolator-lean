import Percolator.Verify.AbstractCoreCpiCalleeOk

/-! Peeling the compiled pool body and reading the committed payout back in the caller. -/

namespace Percolator.Verify.AbstractCoreCpiDischarge

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe
  getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.Core Percolator.InsuranceModule

def poolWrite3 (cs : SvmState) (c0 c1 : AccountView) (mCashOff dTotOff payout : UInt64) : SvmState :=
  let s1 := cs.writeU64 (AccountView.dataPtr c1 + mCashOff) (cs.readU64 (AccountView.dataPtr c1 + mCashOff) - payout)
  let s2 := s1.writeU64 (AccountView.dataPtr c0 + dTotOff) (s1.readU64 (AccountView.dataPtr c0 + dTotOff) - payout)
  s2.writeU64 (AccountView.dataPtr c0 + DexOff.vaultBalance)
    (s2.readU64 (AccountView.dataPtr c0 + DexOff.vaultBalance) - payout)

private abbrev CorePoolPeelConcl (cs cs' : SvmState) (c0 c1 c3 c4 c5 c6 : AccountView)
    (mCashOff dTotOff payout : UInt64) : Prop :=
  ∃ cs3, cs3 = poolWrite3 cs c0 c1 mCashOff dTotOff payout ∧
  CPI.tokenTransferCheckedSigned c6 c5 c4 c3 c5 payout
    (cs3.mem (AccountView.dataPtr c0 + DexOff.decimals))
    TAG_DEX_VAULT (AccountView.keyPtr c0)
    (cs3.mem (AccountView.dataPtr c0 + DexOff.vaultBump)) cs3 = .ok () cs' ∧
  accKey cs c5 ≠ accKey cs c3 ∧ accKey cs c6 = splTokenProgId ∧
  cs.readU64 (c0 + ABI.accDataLenOffset) = DexOff.size ∧
  cs.readU64 (c1 + ABI.accDataLenOffset) = MktOff.size

theorem core_pool_peel {kind : UInt8} {cs cs' : SvmState}
    {c0 c1 c2 c3 c4 c5 c6 : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr} {payout : UInt64}
    (hTokId : accKey cs c6 = splTokenProgId)
    (hPix : Input.parseIxOnly ACC_MEM_LO cs = .ok (7, c0, ix, pid) cs) (hIx1 : 1 ≤ ix.len.toNat)
    (hOp : cs.readU8 ix.ptr = poolWithdrawOp kind)
    (hUnp : VaultOps.VaultTransferAccs.unpack ACC_MEM_LO cs = .ok (c0, c1, c2, c3, c4, c5, c6, ix, pid) cs)
    (hAmt : cs.readU64 (ix.ptr + 1) = payout) (hDisp : Core.dispatch ACC_MEM_LO cs = .ok () cs') :
    CorePoolPeelConcl cs cs' c0 c1 c3 c4 c5 c6 (poolCashOff kind)
      (if kind == 0 then DexOff.totalInsurance else DexOff.totalBuffer) payout := by
  have hBody : ∀ {mAuthOff mCashOff dTotOff err1 err2 err3 : UInt64},
      corePoolBody ACC_MEM_LO mAuthOff mCashOff dTotOff err1 err2 err3 cs = .ok () cs' →
      CorePoolPeelConcl cs cs' c0 c1 c3 c4 c5 c6 mCashOff dTotOff payout :=
    fun {mAuthOff mCashOff dTotOff err1 err2 err3} hB => by
    obtain ⟨_, _, hU, hR0⟩ := (bind_ok_iff ..).mp hB
    rw [hUnp] at hU
    cases hU
    dsimp only at hR0
    svm_peel_ext_all hR0
    simp only [bind_ok_iff, subU64At_ok_iff, loadU8_ok_iff] at hR0
    rcases hR0 with ⟨_, _, ⟨_, rfl, _, rfl⟩, _, _, ⟨_, rfl, _, rfl⟩, _, _, ⟨_, rfl, _, rfl⟩,
      _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, hSpl⟩
    rw [hAmt] at hSpl
    exact ⟨_, rfl, hSpl, ‹accKey cs c3 ≠ accKey cs c5›.symm, hTokId,
      ‹_ ∧ cs.readU64 (c0 + ABI.accDataLenOffset) = DexOff.size ∧ _›.2.1,
      ‹_ ∧ cs.readU64 (c1 + ABI.accDataLenOffset) = MktOff.size ∧ _›.2.1⟩
  rw [TypedChainComposition.dispatch_eq_route hPix hIx1, hOp] at hDisp
  by_cases hk0 : kind = 0
  · subst hk0
    rw [show poolWithdrawOp 0 = IxOp.withdrawInsurance from rfl, route_withdrawInsurance] at hDisp
    unfold VaultOps.handleWithdrawInsurance Market.ptr_insuranceAuth Market.get_insurance
      Market.sub_insurance Dex.sub_totalInsurance Dex.sub_vaultBalance Dex.get_decimals Dex.get_vaultBump at hDisp
    exact hBody hDisp
  · have hKB : (kind == 0) = false := beq_false_of_ne hk0
    rw [show poolWithdrawOp kind = IxOp.withdrawBuffer by simp [poolWithdrawOp, hKB], route_withdrawBuffer] at hDisp
    unfold VaultOps.handleWithdrawBuffer Market.ptr_bufferAuth Market.get_buffer
      Market.sub_buffer Dex.sub_totalBuffer Dex.sub_vaultBalance Dex.get_decimals Dex.get_vaultBump at hDisp
    simpa only [poolCashOff, hKB, Bool.false_eq_true, ↓reduceIte] using hBody hDisp

/-- Committed readback of a writable slot word (`k ∈ {0, 1, 3, 5}`) of the seven-account Core CPI, together with
    the marshalled pre-state word: shared by the pool (`PayContract`) and vault (`committed_word`) discharges. -/
theorem cpi7_commit_word {s u cs cs' : SvmState} {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView} {calleeId : Pubkey}
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (mems : ∀ a ∈ cpi7V dex mkt pool destTok mint vault tokProg, inAccMem a 88)
    (nodup : ((cpi7V dex mkt pool destTok mint vault tokProg).map (accKey s)).Nodup)
    (lens : ∀ a ∈ cpi7V dex mkt pool destTok mint vault tokProg,
      a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
      s.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN)
    (slotsDisj : (cpi7V dex mkt pool destTok mint vault tokProg).Pairwise fun a b =>
      a.toNat + 88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat ≤ b.toNat ∨
      b.toNat + 88 + (s.readU64 (b + ABI.accDataLenOffset)).toNat ≤ a.toNat)
    (wire : CpiInvokeSpec s u call percProg ix
      (cpi7E dex mkt pool destTok mint vault tokProg) (cpi7V dex mkt pool destTok mint vault tokProg))
    (hm : marshalCpiCalleeState calleeId u.mem (call.inv u) = some cs)
    (priv : cpiPrivilegesValid u.mem (call.inv u) = true)
    (k : Nat) (hk : k < 7) (v : AccountView)
    (idx : (cpi7V dex mkt pool destTok mint vault tokProg)[k]? = some v)
    (kw : k = 0 ∨ k = 1 ∨ k = 3 ∨ k = 5)
    (off : UInt64) (fit : off.toNat + 8 ≤ (s.readU64 (v + ABI.accDataLenOffset)).toNat) :
    memReadU64 (commitCpiCalleeWritable u.mem (call.inv u) cs') (v.dataPtr + off) =
      cs'.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k) + off) ∧
    cs.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k) + off) =
      memReadU64 u.mem (v.dataPtr + off) := by
  have wins : ∀ a ∈ cpi7V dex mkt pool destTok mint vault tokProg, AccWindow a :=
    fun a ha => AccWindow.of_inAccMem88 (mems a ha)
  obtain ⟨res, len, _, nd, infos⟩ := cpi7_resolve_positional wire hi wins nodup
  obtain ⟨sh, dj, _⟩ := cpi7_views_geom hi mems lens slotsDisj wire len infos
  have ki : k < (call.inv u).infos.length := len.symm ▸ hk
  have hIn : v ∈ cpi7V dex mkt pool destTok mint vault tokProg := List.mem_of_getElem? idx
  have := (lens v hIn).1
  have := inAccMem_dataPtr_ge (mems v hIn)
  have := u64_add_toNat_noWrap (a := v.dataPtr) (b := off) (by omega)
  have ve : (cpi7V dex mkt pool destTok mint vault tokProg)[k]'hk = v :=
    Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans idx)
  have dp : ((call.inv u).infos[k]'ki).dataPtr = v.dataPtr := by rw [(sh k ki).dataEq, ve]
  have dl : ((call.inv u).infos[k]'ki).dataLen = s.readU64 (v + ABI.accDataLenOffset) := by
    rw [getElem_eq_of_eq infos ki, expectedCpiInfosList_getElem_dataLen, ve]
  have hIk := congrArg (·[k]?) infos
  have hMk := congrArg (·[k]?) wire.metas
  rcases kw with rfl | rfl | rfl | rfl
  all_goals
    cases idx
    refine ⟨?_, ?_⟩
    · simpa only [dp] using CpiCommitAuto.commitCpiCalleeWritable_slot_data_u64 (cs' := cs') res nd
        (mkAutoGeom (views := cpi7V dex mkt pool destTok mint vault tokProg) len sh dj) ki
        (cpi7_slot_allows_write wire hi wins nodup priv hk hMk hIk ki) (dl.symm ▸ fit)
    · rw [memReadU64_eq_readU64 u, cpi7_above_u64 wire hi (by omega) (by omega)]
      exact cpi7_readU64_data wire hi mems nodup hm _ hk rfl hIk fit (by omega)

end Percolator.Verify.AbstractCoreCpiDischarge

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreCpiDischarge."
