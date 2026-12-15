import Percolator.Verify.TypedAuthenticPoolWitnessPriv

/-!
Callee `AccSpec` and full `marshalCpiCalleeState concreteTypedWorld.progId sPre.mem witInv = some witCoreCs`
proof for the concrete 7-account Core CPI in the funded deposit witness.
-/
namespace Percolator.Verify.TypedAuthenticPoolWitnessSpecs

open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Input LeanSVM.Verify.AgaveAuto
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiStaging
open Percolator Percolator.Core Percolator.InsuranceModule AccountView
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedAuthenticCoreReplayPrims Percolator.Verify.TypedAuthenticCorePoolFrame
open Percolator.Verify.AbstractAuthenticLinkedCommitWriteback
open Percolator.Verify.TypedAuthenticPoolWitnessSetup Percolator.Verify.TypedAuthenticPoolWitnessCore
open Percolator.Verify.TypedAuthenticPoolWitnessCoreRun Percolator.Verify.TypedAuthenticPoolWitnessMod
open Percolator.Verify.TypedAuthenticPoolWitnessPre Percolator.Verify.TypedAuthenticPoolWitnessWrites
open Percolator.Verify.TypedAuthenticPoolWitnessCpi Percolator.Verify.TypedAuthenticPoolWitnessPriv
open ConstructiveAuto TxForward SymExec FrameAuto

theorem wit_callee_specs {sW sPre : SvmState}
    (hMPre : MemStackOr witFlatInit sPre witPreWrite)
    (hWire : CpiInvokeSpec sW sPre witCpiLayout.call (witA 9) ⟨witBuf + 544, 9⟩
      witCpiEntries witCpiViews)
    (hInvEq : witCpiLayout.call.inv sPre = witInv) :
    cpiCalleeAccSpecs sPre.mem witInv = witCoreSpecs ∧
    cpiCalleeMarshalBoundsBool sPre.mem witInv = true := by
  obtain ⟨hRes, _, hWAll, hSAll⟩ := wit_resolve_priv_wr hMPre hWire hInvEq
  obtain ⟨hK2, hK3, hK4, hK5, hK6, hK7, hK8⟩ := wit_keys hMPre
  have hPk (p : Ptr) (v : Pubkey) (hLo : (witA 2).toNat ≤ p.toNat) (hHi : p.toNat + 32 ≤ 2 ^ 64)
      (hv : memReadPubkey witModMem p = v) : memReadPubkey sPre.mem p = v :=
    (mem_ge_readPubkey hMPre p hLo hHi).trans hv
  have hU64 (p : Ptr) (v : UInt64) (hLo : (witA 2).toNat ≤ p.toNat) (hHi : p.toNat + 8 ≤ 2 ^ 64)
      (hv : memReadU64 witModMem p = v) : memReadU64 sPre.mem p = v :=
    (mem_ge_readU64 hMPre p hLo hHi).trans hv
  have hB (p : Ptr) (v : UInt8) (hLo : (witA 2).toNat ≤ p.toNat) (hv : witModMem p = v) :
      sPre.mem p = v := (mem_ge_witA2 hMPre p hLo).trans hv
  have hSub (j : Nat) (h : witA j + 8 - 8 = witA j) : witA j + 8 - 8 = witA j := h
  have hSpecs : cpiCalleeAccSpecs sPre.mem witInv = witCoreSpecs := by
    unfold cpiCalleeAccSpecs
    rw [hRes]
    dsimp only [witInvInfos]
    simp only [cpiCalleeAccSpecsOf, cpiCalleeAccSpecsAux, cpiInfoKey, cpiCalleeAccSpec,
      hWAll.1, hWAll.2.1, hWAll.2.2.1, hWAll.2.2.2.1, hWAll.2.2.2.2.1, hWAll.2.2.2.2.2.1,
      hWAll.2.2.2.2.2.2, hSAll.1, hSAll.2.1, hSAll.2.2.1, hSAll.2.2.2.1, hSAll.2.2.2.2.1,
      hSAll.2.2.2.2.2.1, hSAll.2.2.2.2.2.2]
    dsimp only [mkInfo]
    have hO8 : ABI.accKeyOffset = 8 := rfl
    have hO3 : ABI.accIsExecutableOffset = 3 := rfl
    simp only [hO8, hO3, hSub 2 (by decide), hSub 3 (by decide), hSub 4 (by decide),
      hSub 5 (by decide), hSub 6 (by decide), hSub 7 (by decide), hSub 8 (by decide),
      hK2, hK3, hK4, hK5, hK6, hK7, hK8,
      hPk (ownerPtr (witA 2)) systemProgId (by decide) (by decide) (by decide),
      hPk (ownerPtr (witA 3)) concreteTypedWorld.progId (by decide) (by decide) (by decide),
      hPk (ownerPtr (witA 4)) concreteTypedWorld.progId (by decide) (by decide) (by decide),
      hPk (ownerPtr (witA 5)) splTokenProgId (by decide) (by decide) (by decide),
      hPk (ownerPtr (witA 6)) splTokenProgId (by decide) (by decide) (by decide),
      hPk (ownerPtr (witA 7)) splTokenProgId (by decide) (by decide) (by decide),
      hPk (ownerPtr (witA 8)) systemProgId (by decide) (by decide) (by decide),
      hU64 (witA 2 + ABI.accLamportsOffset) 1000 (by decide) (by decide) (by decide),
      hU64 (witA 3 + ABI.accLamportsOffset) 1000 (by decide) (by decide) (by decide),
      hU64 (witA 4 + ABI.accLamportsOffset) 1000 (by decide) (by decide) (by decide),
      hU64 (witA 5 + ABI.accLamportsOffset) 1000 (by decide) (by decide) (by decide),
      hU64 (witA 6 + ABI.accLamportsOffset) 1000 (by decide) (by decide) (by decide),
      hU64 (witA 7 + ABI.accLamportsOffset) 1000 (by decide) (by decide) (by decide),
      hU64 (witA 8 + ABI.accLamportsOffset) 1000 (by decide) (by decide) (by decide),
      hB (witA 2) ABI.nonDupMarker (by decide) (by decide),
      hB (witA 3) ABI.nonDupMarker (by decide) (by decide),
      hB (witA 4) ABI.nonDupMarker (by decide) (by decide),
      hB (witA 5) ABI.nonDupMarker (by decide) (by decide),
      hB (witA 6) ABI.nonDupMarker (by decide) (by decide),
      hB (witA 7) ABI.nonDupMarker (by decide) (by decide),
      hB (witA 8) ABI.nonDupMarker (by decide) (by decide),
      hB (witA 2 + 3) 0 (by decide) (by decide), hB (witA 3 + 3) 0 (by decide) (by decide),
      hB (witA 4 + 3) 0 (by decide) (by decide), hB (witA 5 + 3) 0 (by decide) (by decide),
      hB (witA 6 + 3) 0 (by decide) (by decide), hB (witA 7 + 3) 0 (by decide) (by decide),
      hB (witA 8 + 3) 1 (by decide) (by decide)]
    decide
  have hBnd : cpiCalleeMarshalBoundsBool sPre.mem witInv = true := by
    unfold cpiCalleeMarshalBoundsBool
    rw [hRes, hSpecs]
    decide
  exact ⟨hSpecs, hBnd⟩

private theorem witModMem_data (j : Nat) (hj : j < 10) (acct : ChainAcct)
    (hAcct : witChain0.accts (witMetas[j]'(by
      simp only [witMetas, List.length_cons, List.length_nil]
      omega)).key = some acct)
    (d : Nat) (hd : d < acct.data.size) :
    witModMem (dataPtr (witA j) + UInt64.ofNat d) = byteArrayRead acct.data d := by
  have hML : j < witMetas.length := by
    simp only [witMetas, List.length_cons, List.length_nil]
    omega
  have hNd : ((txAccSpecs witChain0 witMetas [witUserKey])[j]'(by
      rw [txAccSpecs_length]
      exact hML)).isDup = false := by
    simp only [witSpecs_eq]
    match j, hj with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => rfl
  have hOr : witChain0.acctOrEmpty (witMetas[j]'hML).key = acct := by
    unfold Chain.acctOrEmpty
    rw [hAcct]
  have hR := serializeTx_slot_readU8 witChain0 witMetas [witUserKey] witIx witModId witBounds
    hML hNd d (by
      rw [hOr]
      exact hd)
  change serializeMem witChain0 witMetas [witUserKey] witIx witModId _ = _ at hR
  rw [witInitState_mem_eq, witSpecs_eq, hOr] at hR
  exact hR

private theorem if_eq_if {c : Prop} [Decidable c] {a b x y : UInt8}
    (ht : c → a = x) (hf : ¬ c → b = y) : (if c then a else b) = (if c then x else y) := by
  by_cases h : c
  · simp only [h, ↓reduceIte]
    exact ht h
  · simp only [h, ↓reduceIte]
    exact hf h

private theorem cpiSlotByte_eq_core {mem : UInt64 → UInt8} {spec : SerializedAccSpec}
    {info : CpiAccountInfo} {fn : Nat → UInt8}
    (hNd : spec.isDup = false) (hLen : info.dataLen = spec.dataLen)
    (hDat : ∀ d, d < spec.dataLen.toNat → mem (info.dataPtr + UInt64.ofNat d) = fn d) (off : Nat) :
    cpiSlotByte mem spec info off =
      if off == 0 then ABI.nonDupMarker else if off == 1 then spec.isSigner
      else if off == 2 then spec.isWritable else if off == 3 then spec.isExecutable
      else if off < 8 then 0 else if off < 40 then pubkeyByte spec.key (off - 8)
      else if off < 72 then pubkeyByte spec.owner (off - 40)
      else if off < 80 then u64Byte spec.lamports (off - 72)
      else if off < 88 then u64Byte spec.dataLen (off - 80)
      else if off < 88 + spec.dataLen.toNat then fn (off - 88) else 0 := by
  unfold cpiSlotByte
  simp only [hNd, Bool.false_eq_true, ↓reduceIte, hLen]
  refine if_eq_if (fun _ => rfl) fun _ => ?_
  refine if_eq_if (fun _ => rfl) fun _ => ?_
  refine if_eq_if (fun _ => rfl) fun _ => ?_
  refine if_eq_if (fun _ => rfl) fun _ => ?_
  refine if_eq_if (fun _ => rfl) fun _ => ?_
  refine if_eq_if (fun _ => rfl) fun _ => ?_
  refine if_eq_if (fun _ => rfl) fun _ => ?_
  refine if_eq_if (fun _ => rfl) fun _ => ?_
  refine if_eq_if (fun _ => rfl) fun _ => ?_
  exact if_eq_if (fun h => hDat (off - 88) (by omega)) (fun _ => rfl)

private theorem memReadBytes_eq_at (mem : UInt64 → UInt8) :
    ∀ (n : Nat) (p : Ptr) (k : Nat), k < n →
      (memReadBytes mem p n)[k]? = some (mem (p + UInt64.ofNat k))
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, p, 0, _ => by
    simp only [memReadBytes, List.getElem?_cons_zero, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]
  | n + 1, p, k + 1, hk => by
    simp only [memReadBytes, List.getElem?_cons_succ]
    rw [memReadBytes_eq_at mem n (p + 1) k (by omega), u64_add_assoc]
    congr 2
    rw [show (1 : UInt64) = UInt64.ofNat 1 from rfl, ← UInt64.ofNat_add, Nat.add_comm]

theorem wit_marshal_eq {sW sPre : SvmState}
    (hMPre : MemStackOr witFlatInit sPre witPreWrite)
    (hWire : CpiInvokeSpec sW sPre witCpiLayout.call (witA 9) ⟨witBuf + 544, 9⟩
      witCpiEntries witCpiViews)
    (hBr : BytesReady sPre (witBuf + 544) ([IxOp.depositInsurance] ++ u64ToLeBytes 100))
    (hInvEq : witCpiLayout.call.inv sPre = witInv) :
    marshalCpiCalleeState concreteTypedWorld.progId sPre.mem witInv = some witCoreCs := by
  obtain ⟨hRes, _, _, _⟩ := wit_resolve_priv_wr hMPre hWire hInvEq
  obtain ⟨hSpecs, hBnd⟩ := wit_callee_specs hMPre hWire hInvEq
  have hDatSlot (j : Nat) (hj : j < 10) (hLo : (witA 2).toNat ≤ (dataPtr (witA j)).toNat)
      (hHi : (dataPtr (witA j)).toNat + 500 < 2 ^ 64)
      (n : Nat) (hn : n ≤ 500) (fn : Nat → UInt8) (acct : ChainAcct)
      (hAcct : witChain0.accts (witMetas[j]'(by
        simp only [witMetas, List.length_cons, List.length_nil]
        omega)).key = some acct)
      (hADat : acct.data = mkBytes n fn) (d : Nat) (hd : d < n) :
      sPre.mem (dataPtr (witA j) + UInt64.ofNat d) = fn d := by
    have hAdd : (dataPtr (witA j) + UInt64.ofNat d).toNat = (dataPtr (witA j)).toNat + d :=
      u64_add_ofNat_toNat_noWrap (by omega)
    have hSz : d < acct.data.size := by
      rw [hADat, mkBytes_size]
      exact hd
    rw [mem_ge_witA2 hMPre _ (by omega), witModMem_data j hj acct hAcct d hSz,
      hADat, byteArrayRead_mkBytes]
    simp only [hd, ↓reduceIte]
  have hD3 := hDatSlot 3 (by decide) (by decide) (by decide) 136 (by decide) _ witDexAcct rfl rfl
  have hD4 := hDatSlot 4 (by decide) (by decide) (by decide) 464 (by decide) _ witMktAcct rfl rfl
  have hD5 := hDatSlot 5 (by decide) (by decide) (by decide) 165 (by decide) _ witUserTokAcct rfl rfl
  have hD6 := hDatSlot 6 (by decide) (by decide) (by decide) 82 (by decide) _ witMintAcct rfl rfl
  have hD7 := hDatSlot 7 (by decide) (by decide) (by decide) 165 (by decide) _ witVaultAcct rfl rfl
  have hIxB (k : Nat) (hk : k < 9) :
      sPre.mem (witBuf + 544 + UInt64.ofNat k) =
        if k == 0 then IxOp.depositInsurance else u64Byte 100 (k - 1) := by
    have hG := (memReadBytes_eq_at sPre.mem 9 (witBuf + 544) k hk).symm.trans
      (congrArg (fun l => l[k]?) hBr.2)
    have hRhs : ([IxOp.depositInsurance] ++ u64ToLeBytes 100)[k]? =
        some (if k == 0 then IxOp.depositInsurance else u64Byte 100 (k - 1)) := by
      match k, hk with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl
    exact Option.some.inj (hG.trans hRhs)
  have hMem : marshalCpiCalleeMem concreteTypedWorld.progId sPre.mem witInv = witCoreMem := by
    funext addr
    unfold marshalCpiCalleeMem witCoreMem
    rw [hRes, hSpecs]
    dsimp only [Option.getD, witInv]
    refine if_eq_if (fun _ => rfl) fun h1 => ?_
    refine if_eq_if (fun _ => rfl) fun h2 => ?_
    refine if_eq_if (fun _ => ?_) fun h3 => ?_
    · dsimp only [witInvInfos, witCoreSpecs, witCoreDataFns, List.zip, List.zipWith,
        readCpiAccsMem, mkInfo]
      refine if_eq_if ?_ fun _ => ?_
      · intro _
        refine cpiSlotByte_eq_core (fn := witDexFn) rfl rfl ?_ _
        exact hD3
      refine if_eq_if ?_ fun _ => ?_
      · intro _
        refine cpiSlotByte_eq_core (fn := witMktFn) rfl rfl ?_ _
        exact hD4
      refine if_eq_if ?_ fun _ => ?_
      · intro _
        exact cpiSlotByte_eq_core (fn := fun _ => 0) rfl rfl (fun _ h => absurd h (Nat.not_lt_zero _)) _
      refine if_eq_if ?_ fun _ => ?_
      · intro _
        refine cpiSlotByte_eq_core (fn := witTokFn witUserKey 1000) rfl rfl ?_ _
        exact hD5
      refine if_eq_if ?_ fun _ => ?_
      · intro _
        refine cpiSlotByte_eq_core (fn := witMintFn) rfl rfl ?_ _
        exact hD6
      refine if_eq_if ?_ fun _ => ?_
      · intro _
        refine cpiSlotByte_eq_core (fn := witTokFn concreteTypedWorld.vaultKey 4000) rfl rfl ?_ _
        exact hD7
      refine if_eq_if ?_ fun _ => rfl
      · intro _
        exact cpiSlotByte_eq_core (fn := fun _ => 0) rfl rfl (fun _ h => absurd h (Nat.not_lt_zero _)) _
    · refine if_eq_if (fun _ => rfl) fun h4 => ?_
      refine if_eq_if (fun h5 => ?_) fun _ => rfl
      have h9 : (9 : UInt64).toNat = 9 := rfl
      have hK : addr.toNat - ACC_MEM_LO.toNat - (8 + totalAccsBytes witCoreSpecs + 8) < 9 := by
        omega
      exact hIxB _ hK
  unfold marshalCpiCalleeState marshalCpiCalleeStateWith
  rw [hBnd, hMem, hSpecs]
  rfl

end Percolator.Verify.TypedAuthenticPoolWitnessSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticPoolWitnessSpecs."
