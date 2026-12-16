import Percolator.Verify.AbstractResolveRewardReachable
import Percolator.Verify.AbstractCpiWitnessKit
import LeanSVM.Verify.Hygiene

/-!
Concrete fixture, fast-serialized entry state, `CompleteRewardDbInv`, `CompleteRewardDbTrace`,
and `SinkPre` proof for the Percolator #147 native wSOL sink (`burnMode = 1`) non-vacuity witness.
-/
set_option autoImplicit false
namespace Percolator.Verify.AbstractResolveRewardSinkFixture

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.WitnessAuto LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.RewardModule
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountTrace Percolator.Verify.AbstractRewardAccountComplete
open Percolator.Verify.AbstractRewardSinkPre Percolator.Verify.AbstractCpiWitnessKit
open Percolator.Verify.AbstractRewardSettleAndTrace (GeoS)

def wk (n : UInt64) : Pubkey := ⟨n, 0, 0, 0⟩
def wProg : Pubkey := wk 10
def wCfgKey : Pubkey := wk 1
def wEpKey : Pubkey := wk 2
def wEscKey : Pubkey := wk 4
def wMintKey : Pubkey := wk 5
def wSinkKey : Pubkey := wk 6
def wQuoteKey : Pubkey := wk 8
def wRcKey : Pubkey := wk 9
def wQuoteMintKey : Pubkey := wk 11
def wBidderKey : Pubkey := wk 12
def wBump : UInt8 := 254
def wAuth : Pubkey :=
  ⟨16839397861022227046, 1431982242848585962, 5111176291653626390, 12691960584889573172⟩
def wCfgPieces : List BufPiece :=
  [.u32 MAGIC_REWARD, .u8 wBump, .u8 1, .zeros 1, .u8 9, .zeros 96, .pub wQuoteMintKey,
   .pub wQuoteKey, .pub wMintKey, .pub wEscKey, .pub splTokenProgId, .pub wSinkKey, .pub wEpKey,
   .zeros 16, .word 1000000, .zeros 8, .word 1000, .zeros 32]
def wEpPieces : List BufPiece :=
  [.u32 MAGIC_EPOCH, .zeros 4, .pub wCfgKey, .word 1, .word 1000, .word 100, .word 100,
   .zeros 16, .word 1, .zeros 16]
def wRcPieces : List BufPiece :=
  [.u32 MAGIC_BID, .zeros 4, .pub wCfgKey, .pub wEpKey, .pub wBidderKey, .word 1, .word 100]
def wTokPieces (mint owner : Pubkey) (amt : UInt64) (native : UInt8) : List BufPiece :=
  [.pub mint, .pub owner, .word amt, .zeros 36, .u8 1, .u8 native, .zeros 55]
def wMintPieces : List BufPiece := [.zeros 44, .u8 9, .u8 1, .zeros 36]
def wCfgData : ByteArray := baOfPieces wCfgPieces
def wEpData : ByteArray := baOfPieces wEpPieces
def wRcData : ByteArray := baOfPieces wRcPieces
def wTokData (mint owner : Pubkey) (amt : UInt64) (native : UInt8) : ByteArray :=
  baOfPieces (wTokPieces mint owner amt native)
def wMintData : ByteArray := baOfPieces wMintPieces
def wAccts : List ChainAcct :=
  [mkAcct wCfgKey wProg 0 wCfgData, mkAcct wEpKey wProg 0 wEpData, mkAcct wRcKey wProg 0 wRcData,
   mkAcct wEscKey splTokenProgId 2039380 (wTokData wMintKey wAuth 100 1),
   mkAcct wSinkKey splTokenProgId 2039280 (wTokData wMintKey wSinkKey 0 1),
   mkAcct wQuoteKey splTokenProgId 0 (wTokData wQuoteMintKey wAuth 1000 0),
   mkAcct wMintKey splTokenProgId 0 wMintData]
def wDb0 : AccountDb := mkChain 0 wAccts
def wDb : AccountDb := { wDb0 with slot := 1 }
def wLayout : RewardDbLayout :=
  { progId := wProg, cfgKey := wCfgKey, quoteVaultKey := wQuoteKey, targetEscrowKey := wEscKey,
    activeEpoch? := some wEpKey, activeReceipts := [wRcKey], settledEpochs := [] }
def wTx : RewardDbTxn :=
  { metas := [⟨wCfgKey, true⟩, ⟨wEpKey, true⟩, ⟨wAuth, false⟩, ⟨wEscKey, true⟩,
      ⟨wMintKey, true⟩, ⟨splTokenProgId, false⟩, ⟨wSinkKey, true⟩,
      ⟨wQuoteKey, false⟩, ⟨wRcKey, false⟩]
    signers := [], ix := ⟨#[3]⟩ }

private def mkWSpec (k own : Pubkey) (wrt : UInt8) (lam dlen : UInt64) : SerializedAccSpec :=
  { isDup := false, dupIdx := ABI.nonDupMarker, isSigner := 0, isWritable := wrt,
    isExecutable := 0, key := k, owner := own, lamports := lam, dataLen := dlen }

def wSpecs : List SerializedAccSpec :=
  [mkWSpec wCfgKey wProg 1 0 400, mkWSpec wEpKey wProg 1 0 112,
   mkWSpec wAuth systemProgId 0 0 0, mkWSpec wEscKey splTokenProgId 1 2039380 165,
   mkWSpec wMintKey splTokenProgId 1 0 82, mkWSpec splTokenProgId systemProgId 0 0 0,
   mkWSpec wSinkKey splTokenProgId 1 2039280 165,
   mkWSpec wQuoteKey splTokenProgId 0 0 165, mkWSpec wRcKey wProg 0 0 120]

def wDpairs : List (List BufPiece × Nat × SerializedAccSpec) :=
  ([(wCfgPieces, 400), (wEpPieces, 112), ([], 0), (wTokPieces wMintKey wAuth 100 1, 165),
    (wMintPieces, 82), ([], 0), (wTokPieces wMintKey wSinkKey 0 1, 165),
    (wTokPieces wQuoteMintKey wAuth 1000 0, 165), (wRcPieces, 120)].zip wSpecs).map
    fun (a, b) => (a.1, a.2, b)

abbrev wS : SvmState := wTx.serialize wLayout wDb
def wFast : SvmState :=
  fastSerializeTxWithCpi wDb wSpecs wDpairs 9 (totalAccsBytes wSpecs) wTx.ix wProg defaultCpiHandler
abbrev wPtr (i : Nat) : AccountView := accPtr ACC_MEM_LO wSpecs i

theorem wSer_eq : wS = wFast := by
  unfold wS RewardDbTxn.serialize
  apply fastSerializeMem_eq_serializeTxWithCpi wDb wTx.metas wTx.signers wTx.ix wProg
    defaultCpiHandler wSpecs wDpairs 9 (totalAccsBytes wSpecs) (by decide +kernel) (by decide) ?_
    (by decide) rfl
  intro j _ _
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => exact ⟨by decide +revert +kernel, rfl, rfl⟩

def wView (k : Pubkey) : AccountView :=
  if k == wCfgKey then wPtr 0
  else if k == wEpKey then wPtr 1
  else if k == wEscKey then wPtr 3
  else if k == wQuoteKey then wPtr 7
  else if k == wRcKey then wPtr 8
  else wPtr 0

theorem wView_cfg : wView wCfgKey = wPtr 0 := rfl
theorem wView_ep : wView wEpKey = wPtr 1 := rfl
theorem wView_esc : wView wEscKey = wPtr 3 := rfl
theorem wView_quote : wView wQuoteKey = wPtr 7 := rfl
theorem wView_rc : wView wRcKey = wPtr 8 := rfl

private theorem wDb0_owner_prog {k : Pubkey} (h : dbOwner wDb0 k = wProg) :
    k = wCfgKey ∨ k = wEpKey ∨ k = wRcKey := by
  by_cases h1 : k = wCfgKey
  · exact Or.inl h1
  · by_cases h2 : k = wEpKey
    · exact Or.inr (Or.inl h2)
    · by_cases h3 : k = wRcKey
      · exact Or.inr (Or.inr h3)
      · exfalso
        have hne : dbOwner wDb0 k ≠ wProg := by
          unfold dbOwner Chain.acctOrEmpty wDb0
          rw [mkChain_accts, wAccts,
            find?_key_miss (h := rfl) (by simpa [beq_iff_eq, mkAcct] using Ne.symm h1),
            find?_key_miss (h := rfl) (by simpa [beq_iff_eq, mkAcct] using Ne.symm h2),
            find?_key_miss (h := rfl) (by simpa [beq_iff_eq, mkAcct] using Ne.symm h3)]
          simp only [List.find?_cons, List.find?_nil, mkAcct]
          cases wEscKey == k
          · cases wSinkKey == k
            · cases wQuoteKey == k
              · cases wMintKey == k
                · exact show Pubkey.zero ≠ wProg by decide
                · exact show splTokenProgId ≠ wProg by decide
              · exact show splTokenProgId ≠ wProg by decide
            · exact show splTokenProgId ≠ wProg by decide
          · exact show splTokenProgId ≠ wProg by decide
        exact hne h

private theorem wBound_eq_rc {rc ep : Pubkey} {epId : UInt64}
    (hb : RewardReceiptBound wLayout wDb0 rc ep epId) : rc = wRcKey ∧ ep = wEpKey := by
  rcases wDb0_owner_prog hb.1 with rfl | rfl | rfl
  · exact absurd hb.2.1 (by decide +kernel)
  · exact absurd hb.2.1 (by decide +kernel)
  · exact ⟨rfl, hb.2.2.2.1.symm.trans (by decide +kernel)⟩

theorem wPda : pdaDerive (pda3SeedsBytes TAG_REW_AUTH wCfgKey wBump)
    (pubkeyToBytes wProg) = pubkeyToBytes wAuth := by decide +kernel
theorem wOffCurve : ConcreteIsOffCurvePda wAuth := by
  change ed25519IsOffCurve wAuth = true
  decide +kernel

theorem wInv0 : CompleteRewardDbInv wAuth wLayout wDb0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨by decide +kernel, ?_, ?_, ?_, (fun h => by cases h), (fun _ h => by cases h),
      Nat.zero_le _, by decide, by decide, (fun h => by cases h), ?_⟩
    · intro _ h
      cases Option.some.inj h
      decide +kernel
    · intro _ h
      cases Option.some.inj h
      decide +kernel
    · intro _ h
      cases Option.some.inj h
      decide +kernel
    · refine ⟨by decide, by decide, by decide +kernel, by decide +kernel, Or.inl (by decide +kernel),
        ?_, (fun _ h => by cases h), ?_, by decide +kernel, by decide +kernel⟩
      · intro _ h
        cases Option.some.inj h
        decide +kernel
      · intro rc hrc
        simp only [RewardDbLayout.receipts, wLayout, List.flatMap_nil, List.append_nil, List.mem_singleton] at hrc
        exact hrc ▸ by decide +kernel
  · refine ⟨?_, ?_, (fun h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h), ?_⟩
    · intro ep h rc
      cases Option.some.inj h
      refine ⟨fun hmem => ?_, fun hb => List.mem_singleton.mpr (wBound_eq_rc hb).1⟩
      cases List.mem_singleton.mp hmem
      exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · intro ep h rc _ hb
      cases Option.some.inj h
      exact List.mem_singleton.mpr (wBound_eq_rc hb).1
    · intro ep hne _ _ _ hb
      exact hne (congrArg some (wBound_eq_rc hb).2.symm)
  · refine ⟨by decide +kernel, ?_, (fun _ h => by cases h), by decide⟩
    intro _ h
    cases Option.some.inj h
    decide +kernel
  · refine ⟨?_, wOffCurve, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, ?_, ?_, ?_⟩
    · simpa only [wLayout, show dbByte wDb0 wCfgKey RewOff.pdaBump = wBump by decide +kernel] using wPda
    all_goals decide +kernel

theorem wTrace : CompleteRewardDbTrace wAuth wLayout wDb0 wLayout wDb :=
  (CompleteRewardDbTrace.refl wLayout wDb0).step (.slot wLayout wDb0 1 (by decide))

def wN : SvmState := over wFast (slotRegions wSpecs wDpairs)
private theorem wN_ok : regionsOk wFast.mem (slotRegions wSpecs wDpairs) = true := by decide +kernel
theorem wSerN_eq : wS = wN := wSer_eq.trans (over_eq wN_ok).symm

private theorem wReadsFast : RewardDbReadback wLayout wDb wView wN := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ?_, ?_, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  · intro _ h
    cases Option.some.inj h
    decide +kernel
  · intro _ h
    cases Option.some.inj h
    decide +kernel

theorem wPre : SinkPre wAuth wEpKey wLayout wDb wTx wView (wPtr 2) (wPtr 4) (wPtr 5) (wPtr 6) := by
  have hSer : wTx.serialize wLayout wDb = wN := wSerN_eq
  have hGeo : GeoS (wPtr 0) (wPtr 1) (wPtr 2) (wPtr 3) (wPtr 4) (wPtr 5) (wPtr 6) :=
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
     by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hCur : AccountView.nextCursor (wPtr 5) wN = .ok (wPtr 6) wN :=
    (nextCursor_ok_iff (wPtr 5) (wPtr 6) wN wN).mpr ⟨rfl, by decide +kernel⟩
  have hCall : ∀ x ∈ [wPtr 3, wPtr 4, wPtr 6, wPtr 2], CallerAccount wN x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hNd : [accKey wN (wPtr 3), accKey wN (wPtr 4), accKey wN (wPtr 6), wAuth].Nodup :=
    keysDistinct_nodup (by decide +kernel)
  have hPriv : ∀ x ∈ [wPtr 3, wPtr 6], ∃ b, wN.callerSlotPrivileges (x + 72) = some (b, true) := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals exact ⟨false, by decide +kernel⟩
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hSer]
    exact wReadsFast
  all_goals try simp only [hSer, wView_cfg, wView_ep, wView_esc,
    show wLayout.cfgKey = wCfgKey from rfl, show wLayout.targetEscrowKey = wEscKey from rfl]
  all_goals try first
    | exact hGeo
    | exact hCur
    | exact hCall
    | exact hNd
    | exact hPriv
    | exact pkEqb_eq (by decide +kernel)
  all_goals decide +kernel

private theorem skipStep (n : UInt64) (hn : n ≠ 0) {c nxt after : Ptr}
    (hNc : AccountView.nextCursor c wN = .ok nxt wN)
    (hRest : Input.skipAccounts nxt (n - 1) wN = .ok after wN) :
    Input.skipAccounts c n wN = .ok after wN := by
  unfold Input.skipAccounts
  simp only [hn, ↓reduceDIte, Bind.bind, SolanaM.bind, hNc, hRest]

theorem wParseN : Input.parseIxOnly ACC_MEM_LO wN =
    .ok (9, wPtr 0, ⟨afterAccsPtr ACC_MEM_LO wSpecs + 8, 1⟩,
      afterAccsPtr ACC_MEM_LO wSpecs + 8 + 1) wN := by
  have nc {p q : Ptr} (h : q = if wN.readU8 p == ABI.nonDupMarker then
      p + ((wN.readU64 (p + ABI.accDataLenOffset) + ABI.accStrideRoundAdd) &&& ABI.align8Mask)
      else p + 8) : AccountView.nextCursor p wN = .ok q wN :=
    (nextCursor_ok_iff p q wN wN).mpr ⟨rfl, h⟩
  have hSkip : Input.skipAccounts (wPtr 0) 9 wN = .ok (afterAccsPtr ACC_MEM_LO wSpecs) wN := by
    refine skipStep 9 (by decide) (nc (q := wPtr 1) (by decide +kernel)) ?_
    refine skipStep 8 (by decide) (nc (q := wPtr 2) (by decide +kernel)) ?_
    refine skipStep 7 (by decide) (nc (q := wPtr 3) (by decide +kernel)) ?_
    refine skipStep 6 (by decide) (nc (q := wPtr 4) (by decide +kernel)) ?_
    refine skipStep 5 (by decide) (nc (q := wPtr 5) (by decide +kernel)) ?_
    refine skipStep 4 (by decide) (nc (q := wPtr 6) (by decide +kernel)) ?_
    refine skipStep 3 (by decide) (nc (q := wPtr 7) (by decide +kernel)) ?_
    refine skipStep 2 (by decide) (nc (q := wPtr 8) (by decide +kernel)) ?_
    refine skipStep 1 (by decide) (nc (q := afterAccsPtr ACC_MEM_LO wSpecs) (by decide +kernel)) ?_
    unfold Input.skipAccounts
    have h0 : (1 - 1 : UInt64) = 0 := by decide
    simp only [h0, ↓reduceDIte]
    rfl
  have hNum : Input.numAccounts ACC_MEM_LO wN = .ok 9 wN :=
    congrArg (SvmStep.ok · wN) (by decide +kernel)
  have hLen : rawLoadU64 (afterAccsPtr ACC_MEM_LO wSpecs) wN = .ok 1 wN :=
    congrArg (SvmStep.ok · wN) (by decide +kernel)
  unfold Input.parseIxOnly
  simp only [Bind.bind, SolanaM.bind, hNum, show Input.firstAccount ACC_MEM_LO = wPtr 0 by decide +kernel,
    hSkip, hLen, Pure.pure, SolanaM.pure]

end Percolator.Verify.AbstractResolveRewardSinkFixture

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveRewardSinkFixture."
