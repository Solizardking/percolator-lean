import Percolator.Verify.TypedVaultDepositWitness

/-!
A downstream no-dilution certificate for the serialized open-vault fixture.
Namespace aliases reuse the fixture's internal certificates and account image.
-/

open LeanSVM LeanSVM.Verify Percolator
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator.PercolatorVault
open Percolator.Verify.TypedVaultDepositNoDilution Percolator.Verify.TypedVaultDepositNavPost
open LeanSVM.Verify.SymExec LeanSVM.Verify.CpiInvokeAuto

namespace Percolator.Verify.TypedVaultDepositWitnessFinal

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns ← getCurrNamespace
  for (name, _) in env.constants.toList do
    if name.toString.startsWith "_private.Percolator.Verify.TypedVaultDepositNavPost.0." &&
        name.toString.endsWith ".dispatch_pricing_mint" then
      modifyEnv fun current => Lean.addAlias current (ns ++ `dispatch_pricing_mint) name
  let helpers :=
    ["percKey", "s0", "vault", "depositor", "token", "dex", "vaultPfl", "mint", "dexVault", "tokProg", "perc",
     "sPost", "prefixFrame", "staged", "call", "infos", "inv", "cSpecs", "wireMem", "stageWire", "cdex", "cpfl",
     "cowner", "ctoken", "cmint", "cvault", "ctp", "cix", "cpid", "cA", "account0", "account1", "account2",
     "account3", "account4", "account5", "account6", "handler", "program", "getMemBytes", "getLeBytes", "readByte",
     "addNat", "marshaledValid", "valid", "specAt", "nondup", "writable", "OutsideInfo", "oneReadOnly",
     "oneOutside", "oneLamRead", "oneOwnerByte", "expand", "programKey", "owned", "lamports", "aligned",
     "ownerInitial", "oneSlotLenWord", "readKeyByte", "fastCallee", "headerFields", "slotLenInitial", "receipt",
     "mkt", "pricing", "readLayout", "mintRun", "receiptRun", "scanInputs", "sPre", "supplyLayout", "navGeometry"]
  for (name, _) in env.constants.toList do
    if name.toString.startsWith "_private.Percolator.Verify.TypedVaultDepositWitness.0." then
      let short := name.toString.splitOn "." |>.getLast!
      if helpers.contains short then
        modifyEnv fun current => Lean.addAlias current (ns ++ Name.mkSimple short) name

private theorem handlerPost : sPost.cpiHandler = s0.cpiHandler := by
  run_tac do
    let g ← Lean.Elab.Tactic.getMainGoal
    let some (_, _, rhs) := (← g.getType).eq? | throwError "expected equality"
    g.assign (← Lean.Meta.mkEqRefl rhs)

private theorem linkedPost : sPost.linkedCalleeProgs = [pubkeyToBytes percKey] := by
  decide +kernel

private theorem bind_at {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {s t : SvmState} {a : α} (run : m s = .ok a t) : (m >>= f) s = f a t := by
  simp only [Bind.bind, SolanaM.bind, run]

private theorem reqNondup {cs : SvmState} (hv : ValidSerializedInput cs ACC_MEM_LO cSpecs 9) (i : Fin 7) :
    AccountView.requireNonDup (accPtr ACC_MEM_LO cSpecs i.1) PErr.aliasedAccounts cs = .ok () cs := by
  have h := hv.slotsValid i.1 i.isLt
  rw [ValidAccSlot, nondup i] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  unfold AccountView.requireNonDup
  rw [bind_at (show rawLoadU8 (accPtr ACC_MEM_LO cSpecs i.1) cs =
      .ok (cs.readU8 (accPtr ACC_MEM_LO cSpecs i.1)) cs from rfl), h.1]
  rfl

private theorem unpacked {cs : SvmState} (hv : ValidSerializedInput cs ACC_MEM_LO cSpecs 9) :
    Core.VaultOps.VaultTransferAccs.unpack ACC_MEM_LO cs =
      .ok (cdex, cpfl, cowner, ctoken, cmint, cvault, ctp, cix, cpid) cs := by
  unfold Core.VaultOps.VaultTransferAccs.unpack unpack7 Input.parseStrict7
  simp only [bind_assoc]
  rw [bind_at (hv.parse7_valid (by decide))]
  dsimp only
  rw [← account0, ← account1, ← account2, ← account3, ← account4, ← account5, ← account6,
    bind_at (reqNondup hv ⟨0, by decide⟩), bind_at (reqNondup hv ⟨1, by decide⟩),
    bind_at (reqNondup hv ⟨2, by decide⟩), bind_at (reqNondup hv ⟨3, by decide⟩),
    bind_at (reqNondup hv ⟨4, by decide⟩), bind_at (reqNondup hv ⟨5, by decide⟩),
    bind_at (reqNondup hv ⟨6, by decide⟩)]
  rfl

private def inputs {cs : SvmState} (hv : ValidSerializedInput cs ACC_MEM_LO cSpecs 9)
    (sp : cs.stackSp = STACK_MEM_HI) (op : cs.readU8 (cix.ptr + 0) = IxOp.depositCollateral) :
    CoreDepositInputs cs where
  dex := cdex
  pfl := cpfl
  owner := cowner
  token := ctoken
  mint := cmint
  vault := cvault
  tokProg := ctp
  ix := cix
  pid := cpid
  n := 7
  first := cdex
  parseIx := hv.parseIxOnly_valid
  opcode := op
  unpack := unpacked hv
  room := by
    unfold MathSpecs.StackRoom
    rw [sp]
    decide +kernel
  transfer := by
    have slotF (i : Fin 7) := by
      have h := hv.slotsValid i.1 i.isLt
      rw [ValidAccSlot, nondup i] at h
      exact h
    refine ⟨by decide +kernel, by decide +kernel, (slotF ⟨6, by decide⟩).2.2.2.2.1, by decide +kernel, ?_,
      by decide +kernel, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · rw [show cs.readU64 (ctoken + ABI.accDataLenOffset) = 165 from (slotF ⟨3, by decide⟩).2.2.2.2.2.2.2.1]
      decide +kernel
    · rw [show cs.readU64 (cvault + ABI.accDataLenOffset) = 165 from (slotF ⟨5, by decide⟩).2.2.2.2.2.2.2.1]
      decide +kernel
  tokenDisj := fun _ => by
    unfold spansDisjoint
    decide +kernel
  valid := by
    unfold SpanValid
    decide +kernel
  dexValid := by
    unfold SpanValid
    decide +kernel
  disj := by
    unfold spansDisjoint
    decide +kernel
  above := by
    rw [sp]
    decide +kernel
  avoid := by
    intro x hx dirty
    dsimp [AgaveAuto.transferWrites, SplTokenSpecs.SplTransferFootprintGen,
      inSpan, inSpanNat, cpfl, ctoken, cvault, AccountView.dataPtr, ABI.accDataOffset,
      PflOff.size, ABI.accLamportsOffset] at hx dirty
    rcases dirty with low | other
    · change x.toNat < 17179869184 at low
      omega
    · omega

private def infosAt (q : Ptr) : List CpiAccountInfo :=
  [⟨q + 0, 17179911168, 17179911232, 136, 17179911248, 17179911200, false, true⟩,
   ⟨q + 56, 17179921640, 17179921704, 976, 17179921720, 17179921672, false, true⟩,
   ⟨q + 112, 17179890328, 17179890392, 0, 17179890408, 17179890360, true, false⟩,
   ⟨q + 168, 17179900664, 17179900728, 165, 17179900744, 17179900696, false, true⟩,
   ⟨q + 224, 17179932952, 17179933016, 82, 17179933032, 17179932984, false, false⟩,
   ⟨q + 280, 17179943376, 17179943440, 165, 17179943456, 17179943408, false, true⟩,
   ⟨q + 336, 17179953880, 17179953944, 0, 17179953960, 17179953912, false, false⟩]
private theorem expectedActual (q : Ptr) :
    expectedCpiInfosList staged q [dex, vaultPfl, depositor, token, mint, dexVault, tokProg] = infosAt q := by
  simp only [expectedCpiInfosList, expectedCpiInfo, infosAt, SvmState.readU64]
  rw [stageWire]
  simp only [List.cons.injEq, CpiAccountInfo.mk.injEq, u64_add_assoc, UInt64.reduceAdd,
    UInt64.add_zero]
  decide +kernel

private def HighAgree (s t : SvmState) : Prop :=
  ∀ p : Ptr, 17179890320 ≤ p.toNat → s.mem p = t.mem p

private theorem highWord {s t : SvmState} (agree : HighAgree s t) {p : Ptr}
    (lo : 17179890320 ≤ p.toNat) (nw : p.toNat + 8 < 2 ^ 64) : s.readU64 p = t.readU64 p :=
  readU64_eq_of_memEqRange (Nat.le_of_lt nw) fun x hx => agree x (Nat.le_trans lo hx.1)

private theorem highKey {s t : SvmState} (agree : HighAgree s t) {p : Ptr}
    (lo : 17179890320 ≤ p.toNat) (nw : p.toNat + 32 < 2 ^ 64) : readPubkey s p = readPubkey t p :=
  readPubkey_eq_of_memEqRange (Nat.le_of_lt nw) fun x hx => agree x (Nat.le_trans lo hx.1)

private theorem infoAgree {s t : SvmState} (agree : HighAgree s t) {acc : AccountView} {q : Ptr}
    (lo : 17179890320 ≤ acc.toNat) (nw : acc.toNat + 88 < 2 ^ 64) :
    expectedCpiInfo s q acc = expectedCpiInfo t q acc := by
  have field (off : Nat) (fit : off < 88) : (acc + UInt64.ofNat off).toNat = acc.toNat + off :=
    u64_add_ofNat_toNat_noWrap (by omega)
  have h80 := field 80 (by decide)
  have h1 := field 1 (by decide)
  have h2 := field 2 (by decide)
  unfold expectedCpiInfo
  rw [highWord agree (p := acc + ABI.accDataLenOffset)
        (by rw [show ABI.accDataLenOffset = UInt64.ofNat 80 from rfl, h80]
            omega)
        (by rw [show ABI.accDataLenOffset = UInt64.ofNat 80 from rfl, h80]
            omega),
    agree _ (by rw [show ABI.accIsSignerOffset = UInt64.ofNat 1 from rfl, h1]
                omega),
    agree _ (by rw [show ABI.accIsWritableOffset = UInt64.ofNat 2 from rfl, h2]
                omega)]

private theorem infosAgree {s t : SvmState} (agree : HighAgree s t) (q : Ptr) :
    expectedCpiInfosList s q [dex, vaultPfl, depositor, token, mint, dexVault, tokProg] =
      expectedCpiInfosList t q [dex, vaultPfl, depositor, token, mint, dexVault, tokProg] := by
  simp only [expectedCpiInfosList]
  rw [infoAgree agree (acc := dex) (by decide) (by decide),
    infoAgree agree (acc := vaultPfl) (by decide) (by decide),
    infoAgree agree (acc := depositor) (by decide) (by decide),
    infoAgree agree (acc := token) (by decide) (by decide),
    infoAgree agree (acc := mint) (by decide) (by decide),
    infoAgree agree (acc := dexVault) (by decide) (by decide),
    infoAgree agree (acc := tokProg) (by decide) (by decide)]

private theorem tableHigh {table : SvmState} (frame : SymFrame (fun _ => False) sPost table) :
    HighAgree table staged := by
  intro p above
  have before : table.mem p = s0.mem p := by
    apply (prefixFrame.trans_false_right frame).mem
    rintro (low | rec | sh | dep)
    · change p.toNat < 8589938688 at low
      omega
    · change 17179879920 ≤ p.toNat ∧ p.toNat < 17179880072 at rec
      omega
    · change 17179869432 ≤ p.toNat ∧ p.toNat < 17179869440 at sh
      omega
    · change 17179869552 ≤ p.toNat ∧ p.toNat < 17179869560 at dep
      omega
  have actual : staged.mem p = s0.mem p := by
    rw [stageWire]
    unfold wireMem
    rw [ite_eq_left above]
  exact before.trans actual.symm

private theorem wireHigh {table u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {es : List MetaEntry} {vs : List AccountView}
    (frame : SymFrame (fun _ => False) sPost table) (step : MathSpecs.StackStep sPost table 56)
    (spec : CpiInvokeSpec table u call program ix es vs) : HighAgree u staged :=
  fun p above =>
    (spec.above p (by have sp := Nat.le_trans step.2 prefixFrame.spLe
                      have h0 : s0.stackSp.toNat ≤ 17179890320 := by decide
                      omega)).trans (tableHigh frame p above)

private def infoAt (q : Ptr) (i : Fin 7) : CpiAccountInfo :=
  { (infos[i.1]'i.isLt) with infoPtr := q + UInt64.ofNat (56 * i.1) }

private def metaAt (i : Fin 7) : CpiAccountMeta :=
  ⟨(infos[i.1]'i.isLt).keyPtr, (cSpecs[i.1]'i.isLt).isWritable != 0,
    (cSpecs[i.1]'i.isLt).isSigner != 0⟩

private theorem infoKey {u : SvmState} (agree : HighAgree u staged) (q : Ptr) (i : Fin 7) :
    cpiInfoKey u.mem (infoAt q i) = (cSpecs[i.1]'i.isLt).key :=
  (highKey agree ((by decide +kernel : ∀ i : Fin 7, 17179890320 ≤ (infos[i.1]'i.isLt).keyPtr.toNat) i)
    ((by decide +kernel : ∀ i : Fin 7, (infos[i.1]'i.isLt).keyPtr.toNat + 32 < 2 ^ 64) i)).trans
    (congrArg SerializedAccSpec.key (specAt i).symm)

private theorem infoKeysEq {u : SvmState} (agree : HighAgree u staged) (q : Ptr) :
    (infosAt q).map (cpiInfoKey u.mem) = List.ofFn (fun i : Fin 7 => (cSpecs[i.1]'i.isLt).key) := by
  change (List.ofFn (infoAt q)).map (cpiInfoKey u.mem) = _
  rw [List.map_ofFn]
  exact congrArg List.ofFn (funext (infoKey agree q))

private theorem infoKeys {u : SvmState} (agree : HighAgree u staged) (q : Ptr) :
    ((infosAt q).map (cpiInfoKey u.mem)).Nodup := by
  rw [infoKeysEq agree q]
  decide +kernel

private theorem resolve {u : SvmState} {inv : CpiInvocation} (agree : HighAgree u staged) (q : Ptr)
    (inf : inv.infos = infosAt q)
    (metas : decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat = List.ofFn metaAt) :
    resolveCpiInfos u.mem inv = some (infosAt q) := by
  have keys : (List.ofFn metaAt).map (cpiMetaKey u.mem) = (infosAt q).map (cpiInfoKey u.mem) := by
    rw [infoKeysEq agree q, List.map_ofFn]
    exact congrArg List.ofFn (funext fun i => infoKey agree 0 i)
  unfold resolveCpiInfos
  rw [inf, metas, keys]
  exact cpi_resolveKeys_positional_of_nodup _ _ (infoKeys agree q)

private theorem anySelect {u : SvmState} (agree : HighAgree u staged) (q : Ptr) (i : Fin 7)
    (select : CpiAccountMeta → Bool) :
    (List.ofFn metaAt).any (fun m => select m && memEq32 u.mem (infoAt q i).keyPtr m.pubkeyPtr) =
      select (metaAt i) := by
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  constructor
  · rintro ⟨m, member, accepted⟩
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp member
    obtain ⟨selected, same⟩ := (Bool.and_eq_true _ _).mp accepted
    have key := (memEq32_iff_memReadPubkey ..).mp same
    change cpiInfoKey u.mem (infoAt q i) = cpiMetaKey u.mem (metaAt j) at key
    rw [infoKey agree, show cpiMetaKey u.mem (metaAt j) = _ from infoKey agree 0 j] at key
    have ij := ((by decide +kernel : ∀ i j : Fin 7,
      (cSpecs[i.1]'i.isLt).key = (cSpecs[j.1]'j.isLt).key ↔ i = j) i j).mp key
    subst j
    exact selected
  · intro selected
    refine ⟨metaAt i, List.mem_ofFn.mpr ⟨i, rfl⟩, (Bool.and_eq_true _ _).mpr ⟨selected, ?_⟩⟩
    apply (memEq32_iff_memReadPubkey ..).mpr
    change cpiInfoKey u.mem (infoAt q i) = cpiMetaKey u.mem (metaAt i)
    rw [infoKey agree, show cpiMetaKey u.mem (metaAt i) = _ from infoKey agree 0 i]

private theorem metaLookup {u : SvmState} {inv : CpiInvocation} (agree : HighAgree u staged) (q : Ptr)
    (inf : inv.infos = infosAt q)
    (metas : decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat = List.ofFn metaAt) (i : Fin 7) :
    cpiMetaInfo u.mem inv i.1 = some (infoAt q i) := by
  have hmIdx : (decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat)[i.1]? = some (metaAt i) := by
    rw [metas]
    simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte]
  have hiIdx : (infosAt q)[i.1]? = some (infoAt q i) := by
    change (List.ofFn (infoAt q))[i.1]? = some (infoAt q i)
    simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte]
  obtain ⟨hm, hmEq⟩ := List.getElem?_eq_some_iff.mp hmIdx
  obtain ⟨hi, hiEq⟩ := List.getElem?_eq_some_iff.mp hiIdx
  have look := resolveCpiInfos_getElem (resolve agree q inf metas) hm hi
  rw [hmEq, hiEq] at look
  unfold cpiMetaInfo
  rw [hmIdx]
  exact look

private theorem rights {u : SvmState} {inv : CpiInvocation} (agree : HighAgree u staged) (q : Ptr)
    (inf : inv.infos = infosAt q)
    (metas : decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat = List.ofFn metaAt)
    (priv : cpiPrivilegesValid u.mem inv = true) (i : Fin 7) :
    CpiMetaSpec u.mem inv i.1 (metaAt i) (infoAt q i) := by
  have hmIdx : (decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat)[i.1]? = some (metaAt i) := by
    rw [metas]
    simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte]
  obtain ⟨info, found, facts⟩ := resolveMeta priv hmIdx
  have eq : info = infoAt q i := Option.some.inj (found.symm.trans (metaLookup agree q inf metas i))
  subst info
  exact facts

private theorem writeFlag {u : SvmState} {inv : CpiInvocation} (agree : HighAgree u staged) (q : Ptr)
    (inf : inv.infos = infosAt q)
    (metas : decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat = List.ofFn metaAt)
    (priv : cpiPrivilegesValid u.mem inv = true) (i : Fin 7) :
    cpiMetaAllowsWrite u.mem inv (infoAt q i) = (metaAt i).isWritable := by
  cases h : (metaAt i).isWritable with
  | false =>
    unfold cpiMetaAllowsWrite
    rw [metas, anySelect agree q i (·.isWritable), h]
    simp only [ite_self]
  | true => exact (rights agree q inf metas priv i).writeAllowed h

private theorem signFlag {u : SvmState} {inv : CpiInvocation} (agree : HighAgree u staged) (q : Ptr)
    (inf : inv.infos = infosAt q)
    (metas : decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat = List.ofFn metaAt)
    (priv : cpiPrivilegesValid u.mem inv = true) (i : Fin 7) :
    cpiMetaAllowsSign u.mem inv (infoAt q i) = (metaAt i).isSigner := by
  cases h : (metaAt i).isSigner with
  | false =>
    unfold cpiMetaAllowsSign
    rw [metas, anySelect agree q i (·.isSigner), h]
    simp only [Bool.and_false, ite_self]
  | true => exact (rights agree q inf metas priv i).signAllowed h

private theorem specNormalized {u : SvmState} {inv0 : CpiInvocation} (agree : HighAgree u staged) (q : Ptr)
    (inf : inv0.infos = infosAt q)
    (metas : decodeCpiMetas u.mem inv0.metasPtr inv0.metasLen.toNat = List.ofFn metaAt)
    (priv : cpiPrivilegesValid u.mem inv0 = true) (i : Fin 7) :
    cpiCalleeAccSpec u.mem inv0 (infoAt q i) = (cSpecs[i.1]'i.isLt) := by
  have hOldSign : cpiMetaAllowsSign staged.mem inv (infos[i.1]'i.isLt) = (metaAt i).isSigner := by
    have hR : ∀ b : Bool, ((if b then (1 : UInt8) else 0) != 0) = b := by decide
    have hS := congrArg (fun s : SerializedAccSpec => s.isSigner != 0) (specAt i)
    dsimp only [cpiCalleeAccSpec] at hS
    rw [hR] at hS
    exact hS.symm
  have sg := (signFlag agree q inf metas priv i).trans hOldSign.symm
  have wr := (writeFlag agree q inf metas priv i).trans (writable i).symm
  have b0 := agree _ ((by decide +kernel : ∀ i : Fin 7,
    17179890320 ≤ ((infos[i.1]'i.isLt).keyPtr - ABI.accKeyOffset).toNat) i)
  have b3 := agree _ ((by decide +kernel : ∀ i : Fin 7,
    17179890320 ≤ ((infos[i.1]'i.isLt).keyPtr - ABI.accKeyOffset + ABI.accIsExecutableOffset).toNat) i)
  have hK : memReadPubkey u.mem (infos[i.1]'i.isLt).keyPtr =
      memReadPubkey staged.mem (infos[i.1]'i.isLt).keyPtr :=
    highKey agree ((by decide +kernel : ∀ i : Fin 7, 17179890320 ≤ (infos[i.1]'i.isLt).keyPtr.toNat) i)
      ((by decide +kernel : ∀ i : Fin 7, (infos[i.1]'i.isLt).keyPtr.toNat + 32 < 2 ^ 64) i)
  have hO : memReadPubkey u.mem (infos[i.1]'i.isLt).ownerPtr =
      memReadPubkey staged.mem (infos[i.1]'i.isLt).ownerPtr :=
    highKey agree ((by decide +kernel : ∀ i : Fin 7, 17179890320 ≤ (infos[i.1]'i.isLt).ownerPtr.toNat) i)
      ((by decide +kernel : ∀ i : Fin 7, (infos[i.1]'i.isLt).ownerPtr.toNat + 32 < 2 ^ 64) i)
  have hL : memReadU64 u.mem (infos[i.1]'i.isLt).lamportsPtr =
      memReadU64 staged.mem (infos[i.1]'i.isLt).lamportsPtr :=
    highWord agree ((by decide +kernel : ∀ i : Fin 7, 17179890320 ≤ (infos[i.1]'i.isLt).lamportsPtr.toNat) i)
      ((by decide +kernel : ∀ i : Fin 7, (infos[i.1]'i.isLt).lamportsPtr.toNat + 8 < 2 ^ 64) i)
  have hEq : cpiCalleeAccSpec u.mem inv0 (infoAt q i) =
      cpiCalleeAccSpec staged.mem inv (infos[i.1]'i.isLt) := by
    unfold cpiCalleeAccSpec
    rw [sg, wr]
    dsimp only [infoAt]
    rw [b0, b3, hK, hO, hL]
    rfl
  exact hEq.trans (specAt i).symm

private theorem normalized {u : SvmState} {inv : CpiInvocation} (agree : HighAgree u staged) (q : Ptr)
    (inf : inv.infos = infosAt q)
    (metas : decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat = List.ofFn metaAt)
    (priv : cpiPrivilegesValid u.mem inv = true) : cpiCalleeAccSpecs u.mem inv = cSpecs := by
  unfold cpiCalleeAccSpecs
  rw [resolve agree q inf metas]
  dsimp only
  rw [cpiCalleeAccSpecsOf_eq_map_of_nodup _ _ _ (infoKeys agree q)]
  change (List.ofFn (infoAt q)).map (cpiCalleeAccSpec u.mem inv) = List.ofFn (fun i : Fin 7 => (cSpecs[i.1]'i.isLt))
  rw [List.map_ofFn]
  exact congrArg List.ofFn (funext (specNormalized agree q inf metas priv))

private def lay (table : SvmState) : CpiBufLayout :=
  depositLayout (table.stackSp - 1208) dex vaultPfl depositor token mint dexVault tokProg

private abbrev Wire (table u : SvmState) :=
  CpiInvokeSpec table u (lay table).call perc ⟨table.stackSp - 1208 + 1120, 9⟩
    (lay table).entries (lay table).views

private theorem wireInfos {table u : SvmState} (frame : SymFrame (fun _ => False) sPost table)
    (spec : Wire table u) : ((lay table).call.inv u).infos = infosAt (lay table).call.infosPtr :=
  spec.infos.trans ((infosAgree (tableHigh frame) _).trans (expectedActual _))

private theorem wireMetas {table u : SvmState} (spec : Wire table u) :
    decodeCpiMetas u.mem ((lay table).call.inv u).metasPtr ((lay table).call.inv u).metasLen.toNat =
      List.ofFn metaAt := spec.metas

private theorem wireSpecs {table u : SvmState} (frame : SymFrame (fun _ => False) sPost table)
    (step : MathSpecs.StackStep sPost table 56) (spec : Wire table u)
    (priv : cpiPrivilegesValid u.mem ((lay table).call.inv u) = true) :
    cpiCalleeAccSpecs u.mem ((lay table).call.inv u) = cSpecs :=
  normalized (wireHigh frame step spec) _ (wireInfos frame spec) (wireMetas spec) priv

private theorem tableProgram {table : SvmState} (frame : SymFrame (fun _ => False) sPost table) :
    accKey table perc = percKey := by
  have hp : perc.keyPtr = inv.progKeyPtr := by decide +kernel
  change memReadPubkey table.mem perc.keyPtr = percKey
  rw [hp]
  exact (highKey (tableHigh frame) (by decide +kernel) (by decide +kernel)).trans programKey

private theorem tableHi {table : SvmState} (step : MathSpecs.StackStep sPost table 56) :
    table.stackSp.toNat ≤ STACK_MEM_HI.toNat :=
  Nat.le_trans (Nat.le_trans step.2 prefixFrame.spLe) (by decide)

private theorem wireProgramKey {table u : SvmState} (step : MathSpecs.StackStep sPost table 56) (spec : Wire table u) :
    memReadPubkey u.mem ((lay table).call.inv u).progKeyPtr = accKey table perc :=
  spec.programKey (by constructor
                      all_goals decide +kernel) (tableHi step)

private theorem mode {table u : SvmState} (frame : SymFrame (fun _ => False) sPost table)
    (step : MathSpecs.StackStep sPost table 56) (cfg : CpiStaging.CfgKept sPost table)
    (stagedCfg : CpiStaging.CfgKept table u) (spec : Wire table u) :
    cpiModeOf u ((lay table).call.inv u) = .committed := by
  have bytes : memReadBytes u.mem ((lay table).call.inv u).progKeyPtr 32 = pubkeyToBytes percKey := by
    rw [memReadBytes_32_eq_pubkeyToBytes_mem, wireProgramKey step spec, tableProgram frame]
  unfold cpiModeOf
  rw [stagedCfg.2.2, cfg.2.2, linkedPost, bytes]
  decide +kernel

private theorem inputsFromWire {table u cs : SvmState} (frame : SymFrame (fun _ => False) sPost table)
    (step : MathSpecs.StackStep sPost table 56) (spec : Wire table u)
    (priv : cpiPrivilegesValid u.mem ((lay table).call.inv u) = true)
    (bytes : memReadBytes u.mem ((lay table).call.inv u).dataPtr 9 =
      [IxOp.depositCollateral] ++ u64ToLeBytes 1000)
    (marshal : marshalCpiCalleeState (accKey table perc) u.mem ((lay table).call.inv u) = some cs) :
    ∃ I : CoreDepositInputs cs,
      I.pfl = accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem ((lay table).call.inv u)) 1 ∧
      cs.readU64 (I.ix.ptr + 1) = 1000 := by
  have specs := wireSpecs frame step spec priv
  have hv := marshaledValid marshal
  rw [specs, spec.dataLen] at hv
  have copyAt (n : Nat) (hn : n < 9) : cs.mem (cix.ptr + UInt64.ofNat n) =
      u.mem (((lay table).call.inv u).dataPtr + UInt64.ofNat n) := by
    have h9 : n < ((lay table).call.inv u).dataLen.toNat := by
      rw [spec.dataLen]
      exact hn
    have c := marshalCpiCalleeState_ix_byte marshal (off := n) h9
    rw [specs] at c
    exact c
  have op : cs.readU8 (cix.ptr + 0) = IxOp.depositCollateral := by
    have head := congrArg (fun xs : List UInt8 => xs[0]?) bytes
    rw [getMemBytes _ _ 9 0 (by decide)] at head
    exact (copyAt 0 (by decide)).trans (Option.some.inj head)
  have amount : cs.readU64 (cix.ptr + 1) = 1000 := by
    apply u64ToLeBytes_injective
    rw [← memReadU64_eq_readU64, ← memReadBytes_8_eq_u64ToLeBytes]
    apply List.ext_getElem?
    intro k
    by_cases hk : k < 8
    · rw [getMemBytes cs.mem (cix.ptr + 1) 8 k hk, getLeBytes 1000 k hk]
      have head := congrArg (fun xs : List UInt8 => xs[k + 1]?) bytes
      rw [getMemBytes _ _ 9 (k + 1) (by omega)] at head
      change some (u.mem (((lay table).call.inv u).dataPtr + UInt64.ofNat (k + 1))) = (u64ToLeBytes 1000)[k]? at head
      rw [getLeBytes 1000 k hk] at head
      have addr : cix.ptr + 1 + UInt64.ofNat k = cix.ptr + UInt64.ofNat (k + 1) := by
        simpa only [Nat.add_comm, show UInt64.ofNat 1 = (1 : UInt64) from rfl] using addNat cix.ptr 1 k
      rw [addr, copyAt (k + 1) (by omega), Option.some.inj head]
    · rw [List.getElem?_eq_none (by change 8 ≤ k
                                    omega), List.getElem?_eq_none (by change 8 ≤ k
                                                                      omega)]
  refine ⟨inputs hv (marshalCpiCalleeState_fields marshal).2.2.1 op, ?_, amount⟩
  change cpfl = accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem ((lay table).call.inv u)) 1
  rw [specs]
  exact account1.symm

private theorem infoAddr (q : Ptr) (j : Fin 7) (bound : q.toNat + 392 ≤ STACK_MEM_HI.toNat) :
    ((infoAt q j).infoPtr + 16).toNat = q.toNat + 56 * j.1 + 16 := by
  have hi : STACK_MEM_HI.toNat = 12884901888 := rfl
  have first : (q + UInt64.ofNat (56 * j.1)).toNat = q.toNat + 56 * j.1 :=
    u64_add_ofNat_toNat_noWrap (by omega)
  change (q + UInt64.ofNat (56 * j.1) + 16).toNat = _
  rw [u64_add_toNat_noWrap (by
    rw [first]
    change q.toNat + 56 * j.1 + 16 < 2 ^ 64
    omega), first]
  rfl

private theorem infoLow {q p len : Ptr} {j : Fin 7} (bound : q.toNat + 392 ≤ STACK_MEM_HI.toNat)
    (lo : STACK_MEM_HI.toNat ≤ p.toNat) : spansDisjoint ((infoAt q j).infoPtr + 16) 8 p len := by
  apply Or.inl
  rw [infoAddr q j bound]
  change q.toNat + 56 * j.1 + 16 + 8 ≤ p.toNat
  have hj := j.isLt
  omega

private def FixedOutside (info : CpiAccountInfo) (p len : Ptr) : Prop :=
  spansDisjoint info.ownerPtr 32 p len ∧ spansDisjoint (info.lamportsPtr + 8) 8 p len ∧
    spansDisjoint info.dataPtr info.dataLen p len ∧ spansDisjoint info.lamportsPtr 8 p len

private theorem outsideInfo {q p len : Ptr} {j : Fin 7} (bound : q.toNat + 392 ≤ STACK_MEM_HI.toNat)
    (lo : STACK_MEM_HI.toNat ≤ p.toNat) (fixed : FixedOutside (infoAt q j) p len) :
    OutsideInfo (infoAt q j) p len :=
  ⟨fixed.1, infoLow bound lo, fixed.2.1, fixed.2.2.1, fixed.2.2.2⟩

private theorem headerOutside {q : Ptr} (bound : q.toNat + 392 ≤ STACK_MEM_HI.toNat) (j : Fin 7) (ne : j.1 ≠ 1) :
    OutsideInfo (infoAt q j) vaultPfl 88 :=
  outsideInfo bound (by decide) ((by
    unfold FixedOutside spansDisjoint
    decide +kernel : ∀ j : Fin 7, j.1 ≠ 1 → FixedOutside (infos[j.1]'j.isLt) vaultPfl 88) j ne)

private theorem dataOutside {q : Ptr} (bound : q.toNat + 392 ≤ STACK_MEM_HI.toNat) (j : Fin 7) (ne : j.1 ≠ 1) :
    OutsideInfo (infoAt q j) vaultPfl.dataPtr PflOff.size :=
  outsideInfo bound (by decide) ((by
    unfold FixedOutside spansDisjoint
    decide +kernel : ∀ j : Fin 7, j.1 ≠ 1 → FixedOutside (infos[j.1]'j.isLt) vaultPfl.dataPtr PflOff.size) j ne)

private theorem prefixOutside {q : Ptr} (bound : q.toNat + 392 ≤ STACK_MEM_HI.toNat) :
    OutsideInfo (infoAt q ⟨1, by decide⟩) vaultPfl 40 :=
  outsideInfo bound (by decide) (by
    change FixedOutside (infos[1]'(by decide)) vaultPfl 40
    unfold FixedOutside spansDisjoint
    decide +kernel)

private def model (mem : Ptr → UInt8) (inv : CpiInvocation) (ct : SvmState) (q : Ptr) : Ptr → UInt8 :=
  commitOneCpiAccount mem inv ct (cA 5) (infoAt q ⟨5, by decide⟩)
    (commitOneCpiAccount mem inv ct (cA 3) (infoAt q ⟨3, by decide⟩)
    (commitOneCpiAccount mem inv ct (cA 1) (infoAt q ⟨1, by decide⟩)
    (commitOneCpiAccount mem inv ct (cA 0) (infoAt q ⟨0, by decide⟩) mem)))

private theorem wireCommitEq {mem : Ptr → UInt8} {inv : CpiInvocation} {q : Ptr}
    (res : resolveCpiInfos mem inv = some (infosAt q)) (specs : cpiCalleeAccSpecs mem inv = cSpecs)
    (wr : ∀ i : Fin 7, cpiMetaAllowsWrite mem inv (infoAt q i) = (metaAt i).isWritable)
    (ct : SvmState) : commitCpiCalleeWritable mem inv ct = model mem inv ct q := by
  have hOf : cpiCalleeAccSpecsOf mem inv (infosAt q) = cSpecs := by
    unfold cpiCalleeAccSpecs at specs
    rw [res] at specs
    exact specs
  unfold commitCpiCalleeWritable
  rw [res]
  dsimp only
  have hcs : cSpecs = [cSpecs[0]'(by decide), cSpecs[1]'(by decide), cSpecs[2]'(by decide),
      cSpecs[3]'(by decide), cSpecs[4]'(by decide), cSpecs[5]'(by decide), cSpecs[6]'(by decide)] := rfl
  have his : infosAt q = [infoAt q ⟨0, by decide⟩, infoAt q ⟨1, by decide⟩, infoAt q ⟨2, by decide⟩,
      infoAt q ⟨3, by decide⟩, infoAt q ⟨4, by decide⟩, infoAt q ⟨5, by decide⟩, infoAt q ⟨6, by decide⟩] := rfl
  rw [hOf, hcs, his, expand mem inv ct (infoAt q ⟨0, by decide⟩) (infoAt q ⟨1, by decide⟩) (infoAt q ⟨2, by decide⟩)
    (infoAt q ⟨3, by decide⟩) (infoAt q ⟨4, by decide⟩) (infoAt q ⟨5, by decide⟩) (infoAt q ⟨6, by decide⟩)
    (cSpecs[0]'(by decide)) (cSpecs[1]'(by decide)) (cSpecs[2]'(by decide)) (cSpecs[3]'(by decide))
    (cSpecs[4]'(by decide)) (cSpecs[5]'(by decide)) (cSpecs[6]'(by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    ← hcs, oneReadOnly ((wr ⟨6, by decide⟩).trans rfl), oneReadOnly ((wr ⟨4, by decide⟩).trans rfl),
    oneReadOnly ((wr ⟨2, by decide⟩).trans rfl)]
  rfl

private theorem addInside {p len : Ptr} (nw : p.toNat + len.toNat < 2 ^ 64) (k : Nat) (hk : k < len.toNat) :
    inSpan p len (p + UInt64.ofNat k) := by
  change p.toNat ≤ _ ∧ _ < p.toNat + len.toNat
  rw [u64_add_ofNat_toNat_noWrap (by omega)]
  omega

private theorem selfLamSep (q : Ptr) : spansDisjoint (infoAt q ⟨1, by decide⟩).lamportsPtr 8
    vaultPfl.dataPtr PflOff.size := by
  change spansDisjoint (infos[1]'(by decide)).lamportsPtr 8 vaultPfl.dataPtr PflOff.size
  unfold spansDisjoint
  decide +kernel

private theorem laterStrong {q : Ptr} (bound : q.toNat + 392 ≤ STACK_MEM_HI.toNat)
    (j : Nat) (hj : j < (infosAt q).length) (after : 1 < j) (off : Nat) (fit : off < PflOff.size.toNat) :
    ¬ inSpanNat ((infosAt q)[j]'hj).ownerPtr 32 (vaultPfl.dataPtr + UInt64.ofNat off) ∧
    ¬ inSpanNat (((infosAt q)[j]'hj).infoPtr + 16) 8 (vaultPfl.dataPtr + UInt64.ofNat off) ∧
    ¬ inSpanNat (((infosAt q)[j]'hj).lamportsPtr + 8) 8 (vaultPfl.dataPtr + UInt64.ofNat off) ∧
    ¬ inSpanNat ((infosAt q)[j]'hj).dataPtr ((infosAt q)[j]'hj).dataLen.toNat
      (vaultPfl.dataPtr + UInt64.ofNat off) ∧
    ¬ inSpan ((infosAt q)[j]'hj).lamportsPtr 8 (vaultPfl.dataPtr + UInt64.ofNat off) := by
  have hAt : (infosAt q)[j]'hj = infoAt q ⟨j, hj⟩ := by
    match j, hj with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | 5, _ => rfl
    | 6, _ => rfl
    | _ + 7, hj =>
      have : (infosAt q).length = 7 := rfl
      omega
  rw [hAt]
  have out := dataOutside bound ⟨j, hj⟩ (by
    change j ≠ 1
    omega)
  have inside := addInside (p := vaultPfl.dataPtr) (len := PflOff.size) (by decide +kernel) off fit
  exact ⟨not_inSpan_of_spansDisjoint out.1 inside, not_inSpan_of_spansDisjoint out.2.1 inside,
    not_inSpan_of_spansDisjoint out.2.2.1 inside, not_inSpan_of_spansDisjoint out.2.2.2.1 inside,
    not_inSpan_of_spansDisjoint out.2.2.2.2 inside⟩

private def geometry {mem : Ptr → UInt8} {inv : CpiInvocation} {q : Ptr}
    (res : resolveCpiInfos mem inv = some (infosAt q)) (specs : cpiCalleeAccSpecs mem inv = cSpecs)
    (wr : cpiMetaAllowsWrite mem inv (infoAt q ⟨1, by decide⟩) = true)
    (owned : memEq32 mem (infoAt q ⟨1, by decide⟩).ownerPtr inv.progKeyPtr = true)
    (bound : q.toNat + 392 ≤ STACK_MEM_HI.toNat) : PortfolioCommitGeometry mem inv vaultPfl where
  resolved := infosAt q
  resolve := res
  index := by
    change 1 < 7
    decide
  dataPtr := rfl
  nonDup := by
    have h := congrArg (fun xs : List SerializedAccSpec => xs[1]?.map SerializedAccSpec.isDup) specs
    rw [List.getElem?_eq_getElem (l := cpiCalleeAccSpecs mem inv) _,
      List.getElem?_eq_getElem (l := cSpecs) (by decide)] at h
    exact (Option.some.inj h).trans (nondup ⟨1, by decide⟩)
  writable := wr
  owned := owned
  sourceBound := by
    change 17179921720 + 976 ≤ 2 ^ 64
    decide
  slotBound := by
    rw [specs]
    decide +kernel
  fit := by
    change 88 + 8 ≤ 976
    decide
  selfLam := fun k hk =>
    not_inSpan_of_spansDisjoint (selfLamSep q) (addInside (p := vaultPfl.dataPtr) (len := PflOff.size)
      (by decide +kernel) (PflOff.capital.toNat + k) (by
        change 88 + k < 976
        omega))
  later := fun j hj after _ _ k hk =>
    laterStrong bound j hj after (PflOff.capital.toNat + k) (by
      change 88 + k < 976
      omega)
  allFit := by
    change 976 ≤ 976
    decide
  selfLamAll := fun off fit =>
    not_inSpan_of_spansDisjoint (selfLamSep q) (addInside (p := vaultPfl.dataPtr) (len := PflOff.size)
      (by decide +kernel) off fit)
  laterAll := fun j hj after _ _ off fit => laterStrong bound j hj after off fit

private theorem offsetSplit (p : Ptr) (n a : Nat) (ha : a ≤ n) :
    p + UInt64.ofNat n = p + UInt64.ofNat a + UInt64.ofNat (n - a) := by
  rw [addNat, show a + (n - a) = n from by omega]

private theorem outsideByte {orig cur : Ptr → UInt8} {inv : CpiInvocation} {ct : SvmState}
    {slot x p len : Ptr} {info : CpiAccountInfo}
    (out : OutsideInfo info p len) (inside : inSpan p len x) :
    commitOneCpiAccount orig inv ct slot info cur x = cur x :=
  oneOutside (not_inSpan_of_spansDisjoint out.1 inside) (not_inSpan_of_spansDisjoint out.2.1 inside)
    (not_inSpan_of_spansDisjoint out.2.2.1 inside) (not_inSpan_of_spansDisjoint out.2.2.2.1 inside)
    (not_inSpan_of_spansDisjoint out.2.2.2.2 inside)

private def inner (mem : Ptr → UInt8) (inv : CpiInvocation) (ct : SvmState) (q : Ptr) : Ptr → UInt8 :=
  commitOneCpiAccount mem inv ct (cA 1) (infoAt q ⟨1, by decide⟩)
    (commitOneCpiAccount mem inv ct (cA 0) (infoAt q ⟨0, by decide⟩) mem)

private theorem outerEq (mem : Ptr → UInt8) (inv : CpiInvocation) (ct : SvmState) {q : Ptr}
    (bound : q.toNat + 392 ≤ STACK_MEM_HI.toNat) (n : Nat) (hn : n < 88) :
    model mem inv ct q (vaultPfl + UInt64.ofNat n) = inner mem inv ct q (vaultPfl + UInt64.ofNat n) := by
  have inside := addInside (p := vaultPfl) (len := 88) (by decide) n hn
  unfold model inner
  rw [outsideByte (headerOutside bound ⟨5, by decide⟩ (by decide)) inside,
    outsideByte (headerOutside bound ⟨3, by decide⟩ (by decide)) inside]

private theorem byteOfWord {m n : Ptr → UInt8} {p q : Ptr} (word : memReadU64 m p = memReadU64 n q)
    (k : Nat) (hk : k < 8) : m (p + UInt64.ofNat k) = n (q + UInt64.ofNat k) :=
  (readByte m p k hk).symm.trans ((congrArg (fun v => u64Byte v k) word).trans (readByte n q k hk))

private theorem headerSource {table u cs : SvmState}
    (frame : SymFrame (fun _ => False) sPost table)
    (step : MathSpecs.StackStep sPost table 56) (spec : Wire table u)
    (priv : cpiPrivilegesValid u.mem ((lay table).call.inv u) = true)
    (marshal : marshalCpiCalleeState (accKey table perc) u.mem ((lay table).call.inv u) = some cs)
    (n : Nat) (lo : 40 ≤ n) (hi : n < 88) :
    cs.mem (cA 1 + UInt64.ofNat n) = u.mem (vaultPfl + UInt64.ofNat n) := by
  have specs := wireSpecs frame step spec priv
  have hv := marshaledValid marshal
  rw [specs, spec.dataLen] at hv
  have hs := hv.slotsValid 1 (by decide)
  have hnd1 : (cSpecs[1]'(by decide)).isDup = false := nondup ⟨1, by decide⟩
  rw [ValidAccSlot, hnd1] at hs
  simp only [Bool.false_eq_true, ↓reduceIte] at hs
  have agree := wireHigh frame step spec
  by_cases own : n < 72
  · have key : memReadPubkey cs.mem (cA 1 + 40) = memReadPubkey u.mem (vaultPfl + 40) :=
      hs.2.2.2.2.2.1.trans ((highKey agree (p := vaultPfl + 40) (by decide) (by decide)).trans
        (ownerInitial ⟨1, by decide⟩)).symm
    rw [offsetSplit (cA 1) n 40 lo, offsetSplit vaultPfl n 40 lo]
    exact (readKeyByte cs.mem (cA 1 + 40) (n - 40) (by omega)).symm.trans
      ((congrArg (fun k => pubkeyByte k (n - 40)) key).trans
        (readKeyByte u.mem (vaultPfl + 40) (n - 40) (by omega)))
  · by_cases lam : n < 80
    · have word : memReadU64 cs.mem (cA 1 + 72) = memReadU64 u.mem (vaultPfl + 72) :=
        hs.2.2.2.2.2.2.1.trans ((highWord agree (p := vaultPfl + 72) (by decide) (by decide)).trans
          (congrArg SerializedAccSpec.lamports (specAt ⟨1, by decide⟩).symm)).symm
      rw [offsetSplit (cA 1) n 72 (by omega), offsetSplit vaultPfl n 72 (by omega)]
      exact byteOfWord word (n - 72) (by omega)
    · have word : memReadU64 cs.mem (cA 1 + 80) = memReadU64 u.mem (vaultPfl + 80) :=
        hs.2.2.2.2.2.2.2.1.trans ((highWord agree (p := vaultPfl + 80) (by decide) (by decide)).trans
          (slotLenInitial ⟨1, by decide⟩)).symm
      rw [offsetSplit (cA 1) n 80 (by omega), offsetSplit vaultPfl n 80 (by omega)]
      exact byteOfWord word (n - 80) (by omega)

private theorem headerGeometry {table u : SvmState}
    (frame : SymFrame (fun _ => False) sPost table)
    (step : MathSpecs.StackStep sPost table 56) (spec : Wire table u)
    (priv : cpiPrivilegesValid u.mem ((lay table).call.inv u) = true) :
    PortfolioHeaderGeometry u.mem ((lay table).call.inv u) vaultPfl (accKey table perc) := by
  have specs := wireSpecs frame step spec priv
  have agree := wireHigh frame step spec
  have res := resolve agree _ (wireInfos frame spec) (wireMetas spec)
  have wr := writeFlag agree _ (wireInfos frame spec) (wireMetas spec) priv
  have bound : (lay table).call.infosPtr.toNat + 392 ≤ STACK_MEM_HI.toNat := spec.infosEnd
  constructor
  · rw [specs]
    unfold SpanValid
    decide +kernel
  · intro cs marshal n lo hi
    rw [specs]
    exact headerSource frame step spec priv marshal n lo hi
  · intro ct n hi
    rw [wireCommitEq res specs wr ct, specs, outerEq _ _ _ bound n hi]
    by_cases pref : n < 40
    · rw [ite_eq_left pref]
      unfold inner
      rw [outsideByte (prefixOutside bound) (addInside (p := vaultPfl) (len := 40) (by decide) n pref),
        outsideByte (headerOutside bound ⟨0, by decide⟩ (by decide))
          (addInside (p := vaultPfl) (len := 88) (by decide) n (by change n < 88
                                                                   omega))]
    · rw [ite_eq_right pref]
      by_cases own : n < 72
      · have inside := addInside (p := (infoAt (lay table).call.infosPtr ⟨1, by decide⟩).ownerPtr) (len := 32)
          (by change 17179921672 + 32 < 2 ^ 64
              decide) (n - 40) (by change n - 40 < 32
                                   omega)
        have fixed : spansDisjoint ((infos[1]'(by decide)).lamportsPtr + 8) 8 (infos[1]'(by decide)).ownerPtr 32 ∧
            spansDisjoint (infos[1]'(by decide)).dataPtr (infos[1]'(by decide)).dataLen
              (infos[1]'(by decide)).ownerPtr 32 ∧
            spansDisjoint (infos[1]'(by decide)).lamportsPtr 8 (infos[1]'(by decide)).ownerPtr 32 := by
          unfold spansDisjoint
          decide +kernel
        have low := infoLow (j := ⟨1, by decide⟩) (p := (infoAt (lay table).call.infosPtr ⟨1, by decide⟩).ownerPtr)
          (len := 32) bound (by change STACK_MEM_HI.toNat ≤ (vaultPfl + 40).toNat
                                decide)
        have byte := oneOwnerByte (ct := ct) (slot := cA 1)
          (cur := commitOneCpiAccount u.mem ((lay table).call.inv u) ct (cA 0)
            (infoAt (lay table).call.infosPtr ⟨0, by decide⟩) u.mem)
          (wr ⟨1, by decide⟩) (show n - 40 < 32 from by omega) (by change 17179921672 + 32 ≤ 2 ^ 64
                                                                   decide)
          (not_inSpan_of_spansDisjoint low inside) (not_inSpan_of_spansDisjoint fixed.1 inside)
          (not_inSpan_of_spansDisjoint fixed.2.1 inside) (not_inSpan_of_spansDisjoint fixed.2.2 inside)
        unfold inner
        rw [offsetSplit vaultPfl n 40 (by omega)]
        exact byte.trans (congrArg ct.mem (offsetSplit (cA 1) n 40 (by omega)).symm)
      · by_cases lam : n < 80
        · have word := oneLamRead (ct := ct) (slot := cA 1)
            (cur := commitOneCpiAccount u.mem ((lay table).call.inv u) ct (cA 0)
              (infoAt (lay table).call.infosPtr ⟨0, by decide⟩) u.mem)
            (wr ⟨1, by decide⟩) (by change 17179921704 + 8 ≤ 2 ^ 64
                                    decide)
          unfold inner
          rw [offsetSplit vaultPfl n 72 (by omega)]
          exact (byteOfWord (n := ct.mem) word (n - 72) (by omega)).trans
            (congrArg ct.mem (offsetSplit (cA 1) n 72 (by omega)).symm)
        · have word := oneSlotLenWord (ct := ct) (slot := cA 1)
            (cur := commitOneCpiAccount u.mem ((lay table).call.inv u) ct (cA 0)
              (infoAt (lay table).call.infosPtr ⟨0, by decide⟩) u.mem)
            (wr ⟨1, by decide⟩) (by change 17179921712 + 8 ≤ 2 ^ 64
                                    decide) (by change spansDisjoint 17179921720 976 17179921712 8 ∧
                                                  spansDisjoint 17179921704 8 17179921712 8
                                                unfold spansDisjoint
                                                decide +kernel)
          unfold inner
          rw [offsetSplit vaultPfl n 80 (by omega)]
          exact (byteOfWord (n := ct.mem) word (n - 80) (by omega)).trans
            (congrArg ct.mem (offsetSplit (cA 1) n 80 (by omega)).symm)
  · intro cs marshal I hp
    have hv := marshaledValid marshal
    rw [specs, spec.dataLen] at hv
    have eq := I.unpack.symm.trans (unpacked hv)
    simp only [SvmStep.ok.injEq, Prod.mk.injEq, and_true] at eq
    obtain ⟨hd, hf, ho, ht, hm, hvault, htp, hi, hpid⟩ := eq
    rw [hd, hf, ht, hvault]
    intro x hx dirty
    dsimp [WireAuto.CpiBufAuto.Avoids, AgaveAuto.transferWrites,
      SplTokenSpecs.SplTransferFootprintGen, inSpan, inSpanNat, cpfl, cdex, ctoken, cvault,
      AccountView.dataPtr, ABI.accDataOffset, ABI.accLamportsOffset, Dex.vaultBalanceOff,
      Dex.totalCapitalOff, PflOff.capital, PortfolioHeader.capitalOff, ACC_MEM_LO] at hx dirty
    omega

private theorem linked {table u : SvmState}
    (frame : SymFrame (fun _ => False) sPost table)
    (step : MathSpecs.StackStep sPost table 56)
    (tailMeta : SplTransport.TailMeta sPost table)
    (cfg : CpiStaging.CfgKept sPost table) (stagedCfg : CpiStaging.CfgKept table u)
    (bytes : memReadBytes u.mem ((lay table).call.inv u).dataPtr 9 =
      [IxOp.depositCollateral] ++ u64ToLeBytes 1000)
    (spec : Wire table u)
    (priv : cpiPrivilegesValid u.mem ((lay table).call.inv u) = true) :
    ∃ I : LinkedCoreDepositInputs table u (lay table) perc vaultPfl 1000,
      I.index = 1 ∧ Nonempty (PortfolioCommitGeometry u.mem ((lay table).call.inv u) vaultPfl) ∧
      PortfolioHeaderGeometry u.mem ((lay table).call.inv u) vaultPfl (accKey table perc) := by
  have agree := wireHigh frame step spec
  have res := resolve agree _ (wireInfos frame spec) (wireMetas spec)
  have specs := wireSpecs frame step spec priv
  have wr := writeFlag agree _ (wireInfos frame spec) (wireMetas spec) priv ⟨1, by decide⟩
  have own : memEq32 u.mem (infoAt (lay table).call.infosPtr ⟨1, by decide⟩).ownerPtr
      ((lay table).call.inv u).progKeyPtr = true := by
    apply (memEq32_iff_memReadPubkey ..).mpr
    rw [wireProgramKey step spec, tableProgram frame]
    exact (highKey agree (p := vaultPfl + 40) (by decide) (by decide)).trans (ownerInitial ⟨1, by decide⟩)
  let G := geometry res specs wr own spec.infosEnd
  have windows : ∀ v ∈ (lay table).views, AccWindow v := by
    intro v hv
    change v ∈ [dex, vaultPfl, depositor, token, mint, dexVault, tokProg] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals constructor
    all_goals decide +kernel
  have idx : (expectedCpiMetasList (lay table).entries)[1]? =
      some (expectedCpiMeta vaultPfl 1 0) := by rfl
  have found := (spec.lookup_window (tableHi step) (windows vaultPfl (by simp [lay, depositLayout]))
    windows idx).symm.trans (metaLookup agree _ (wireInfos frame spec) (wireMetas spec) ⟨1, by decide⟩)
  have len : table.readU64 (vaultPfl + ABI.accDataLenOffset) = 976 := by
    exact (highWord (tableHigh frame) (by decide) (by decide)).trans (slotLenInitial ⟨1, by decide⟩)
  refine ⟨{
    handler := by
      rw [tableProgram frame]
      exact spec.handler.trans (tailMeta.1.trans handlerPost)
    program := (isProgInv_iff_readPubkey _ u _).mpr (wireProgramKey step spec)
    window := windows vaultPfl (by simp [lay, depositLayout])
    windows := windows
    index := 1
    w := 1
    sg := 0
    infoPtr := (lay table).call.infosPtr + 56
    idx := idx
    found := ?_
    wnz := by decide
    committed := mode frame step cfg stagedCfg spec
    lenMax := by rw [len]
                 decide
    fit := by rw [len]
              decide
    capitalMem := by
      unfold WireAuto.CpiBufAuto.inAccMem
      decide +kernel
    geometry := G.toCollateralCommitGeometry
    inputs := fun cs marshal => inputsFromWire frame step spec priv bytes marshal
  }, rfl, ⟨G⟩, headerGeometry frame step spec priv⟩
  have actual := congrArg (fun xs : List CpiAccountInfo => xs[1]?)
    (expectedActual (lay table).call.infosPtr)
  change some (expectedCpiInfo staged ((lay table).call.infosPtr + 56) vaultPfl) =
    some (infoAt (lay table).call.infosPtr ⟨1, by decide⟩) at actual
  have target : infoAt (lay table).call.infosPtr ⟨1, by decide⟩ =
      expectedCpiInfo table ((lay table).call.infosPtr + 56) vaultPfl :=
    (Option.some.inj actual).symm.trans
      (infoAgree (tableHigh frame) (acc := vaultPfl) (q := (lay table).call.infosPtr + 56)
        (by decide) (by decide)).symm
  exact found.trans (congrArg some target)

private theorem amountRead : s0.readU64 (pricing.ix.ptr + 1) = 1000 := by decide +kernel
private theorem rawAmountRead : s0.readU64 (17180008016 + 1) = 1000 := by
  exact amountRead

private theorem sumWord : (1000 : UInt64) + 1000 = 2000 := by decide +kernel

private theorem natWord : (1000 : UInt64).toNat = 1000 := by decide +kernel

private theorem alignedSupply : pricing.aligned.readU64 (vault.dataPtr + PvOff.totalShares) = 1000 := by
  decide +kernel
private theorem initialSupply : s0.readU64 (vault.dataPtr + PvOff.totalShares) = 1000 := by decide +kernel
private theorem initialCapital : s0.readU64 (vaultPfl.dataPtr + PflOff.capital) = 1000 := by decide +kernel

/-- Dispatch credits the open portfolio and satisfies all three no-dilution bounds. -/
theorem open_vault_deposit_dispatch_no_dilution_witness :
    ∃ s1 before after,
      PercolatorVault.dispatch ACC_MEM_LO s0 = .ok () s1 ∧
      evalFreshPvNav vault.dataPtr vaultPfl perc [mkt] 100 s0 = .ok (1000, 1000) before ∧
      evalFreshPvNav vault.dataPtr vaultPfl perc [mkt] 100 s1 = .ok (2000, 2000) after ∧
      s1.readU64 (vault.dataPtr + PvOff.totalShares) = 2000 ∧
      s1.readU64 (vaultPfl.dataPtr + PflOff.capital) = 2000 ∧
      1000 * vaultNavNat s0 vaultPfl ≤ 1000 * (s0.readU64 (vault.dataPtr + PvOff.totalShares)).toNat ∧
      (s0.readU64 (vault.dataPtr + PvOff.totalShares)).toNat * vaultNavNat s1 vaultPfl ≥
        (s1.readU64 (vault.dataPtr + PvOff.totalShares)).toNat * vaultNavNat s0 vaultPfl ∧
      1000 * vaultNavNat s1 vaultPfl ≤ 1000 * (s1.readU64 (vault.dataPtr + PvOff.totalShares)).toNat := by
  obtain ⟨s1, run⟩ := Percolator.Verify.TypedVaultDepositWitness.open_vault_deposit_dispatch_exists
  have mul : Math.mulDiv64 (s0.readU64 (pricing.ix.ptr + 1))
      (pricing.aligned.readU64 (pricing.vault.dataPtr + PvOff.totalShares)) pricing.nav pricing.aligned =
        .ok 1000 sPre := by
    change Math.mulDiv64 (s0.readU64 (pricing.ix.ptr + 1))
      (pricing.aligned.readU64 (vault.dataPtr + PvOff.totalShares)) 1000 aligned = .ok 1000 sPre
    rw [amountRead, alignedSupply]
    exact mintRun
  have applyRun : pvApplyDepositReceipt pricing.receipt.dataPtr pricing.vault.dataPtr
      (s0.readU32 (pricing.receipt.dataPtr + PvRecOff.magic) != 0) pricing.slot
      (s0.readU64 (pricing.ix.ptr + 1)) 1000
      (s0.readU64 (pricing.vault.dataPtr + PvOff.totalShares) + 1000) sPre = .ok () sPost := by
    change pvApplyDepositReceipt receipt.dataPtr vault.dataPtr true 100 1000 1000 2000 sPre = .ok () sPost
    exact receiptRun
  have callback : ∀ table u,
      SymFrame (fun _ => False) sPost table → MathSpecs.StackStep sPost table 56 →
      SplTransport.TailMeta sPost table → CpiStaging.CfgKept sPost table →
      CpiStaging.CfgKept table u →
      let L := depositLayout (table.stackSp - 1208)
        pricing.dex pricing.pfl pricing.depositor pricing.token pricing.mint pricing.dexVault pricing.tokProg
      memReadBytes u.mem (L.call.inv u).dataPtr 9 =
        [IxOp.depositCollateral] ++ u64ToLeBytes (s0.readU64 (pricing.ix.ptr + 1)) →
      CpiInvokeSpec table u L.call pricing.perc ⟨table.stackSp - 1208 + 1120, 9⟩ L.entries L.views →
      cpiPrivilegesValid u.mem (L.call.inv u) = true →
      ∃ _I : LinkedCoreDepositInputs table u L pricing.perc pricing.pfl (s0.readU64 (pricing.ix.ptr + 1)),
        Nonempty (PortfolioCommitGeometry u.mem (L.call.inv u) pricing.pfl) ∧
        PortfolioHeaderGeometry u.mem (L.call.inv u) pricing.pfl (accKey table pricing.perc) := by
    dsimp only [pricing]
    rw [rawAmountRead]
    intro table u frame step tailMeta cfg stagedCfg bytes spec priv
    obtain ⟨I, _, commit, header⟩ := linked frame step tailMeta cfg stagedCfg bytes spec priv
    exact ⟨I, commit, header⟩
  have transferred : depositTransferTail perc dex vaultPfl depositor token mint dexVault tokProg 1000
      sPost = .ok () s1 := by
    obtain ⟨_, m, total, mintState, postState, applied, transferred, kept, arithmetic⟩ :=
      dispatch_pricing_mint pricing (by decide +kernel) run readLayout (by decide) (by decide +kernel)
    obtain ⟨hmul, htotal, _, _, _⟩ := arithmetic (by
      change pricing.aligned.readU64 (vault.dataPtr + PvOff.totalShares) ≠ 0
      rw [alignedSupply]
      decide)
    cases hmul.symm.trans mul
    have totalEq : total = s0.readU64 (pricing.vault.dataPtr + PvOff.totalShares) + (1000 : UInt64) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, ← htotal, Nat.mod_eq_of_lt total.toNat_lt]
    rw [totalEq] at applied
    have postEq : postState = sPost := (SvmStep.ok.inj (applied.symm.trans applyRun)).2
    rw [postEq] at transferred
    dsimp only [pricing] at transferred
    rw [rawAmountRead] at transferred
    exact transferred
  have afterRoom : MathSpecs.StackRoom s1 216 := by
    obtain ⟨table, u, _, step, _, _, spec, _, _⟩ :=
      deposit_tail_spec supplyLayout.room supplyLayout.nonzero supplyLayout.headers transferred
    have bound : MathSpecs.StackRoom sPost (216 + 56 + 1208) := by
      unfold MathSpecs.StackRoom
      decide +kernel
    have stack := spec.frame.stack
    constructor
    · have initialNeed := bound.1
      have lower := stack.1
      have tableLower := step.1
      omega
    · exact Nat.le_trans stack.2 (Nat.le_trans step.2 bound.2)
  have result := dispatch_spot_no_dilution_final_nav pricing
    (mkts := [mkt]) (by decide +kernel) run readLayout (by decide) (by decide +kernel)
    (by
      change pricing.aligned.readU64 (vault.dataPtr + PvOff.totalShares) ≠ 0
      rw [alignedSupply]
      decide)
    mul applyRun supplyLayout callback navGeometry scanInputs
    (by
      unfold MathSpecs.StackRoom
      decide +kernel)
    afterRoom rfl (by decide +kernel) (by
      rw [amountRead]
      decide)
  obtain ⟨before, after, result⟩ := result
  refine ⟨s1, before, after, run, ?_⟩
  simpa only [pricing, rawAmountRead, initialSupply, initialCapital, sumWord, natWord] using result

end Percolator.Verify.TypedVaultDepositWitnessFinal

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultDepositWitnessFinal."
