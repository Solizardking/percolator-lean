import Percolator.Verify.AbstractVaultOpenTrailCodec
import LeanSVM.Verify.Hygiene
/-! # General Trailing-Account Data Relocation, Meta Privileges & Caller Hyps (Issues #114, #115, #171) -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractVaultOpenTrailAccess
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.DoStep
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.MathSpecs
open Percolator Percolator.TypedAccounts Percolator.Verify.AbstractCoreCpiDischarge
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultWithdrawCpi
open Percolator.Verify.AbstractVaultWithdrawFinal Percolator.Verify.AbstractVaultWithdrawFull
open Percolator.Verify.AbstractVaultOpenFresh Percolator.Verify.AbstractVaultOpenTrailBase
open Percolator.Verify.AbstractVaultOpenPay Percolator.Verify.AbstractVaultOpenTrailGeom

/-- Every marshaled data byte comes from the original caller, before CPI buffer construction. -/
theorem initial_byte_from_caller {s u raw : SvmState} {call : CpiCallArgs}
    {program : AccountView} {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (geom : TrailCpiTransport u (call.inv u) views (accKey s program))
    (marshal : marshalCpiCalleeState (accKey s program) u.mem (call.inv u) = some raw)
    (i : Nat) (ht : i < (call.inv u).infos.length) (off : Nat)
    (fit : off < ((call.inv u).infos[i]'ht).dataLen.toNat) :
    raw.mem ((calleeView u (call.inv u) i).dataPtr + UInt64.ofNat off) =
      s.mem ((views[i]'(geom.lengthEq ▸ ht)).dataPtr + UInt64.ofNat off) := by
  have hv : i < views.length := geom.lengthEq ▸ ht
  have sh := geom.shape i ht
  have dp : (views[i]'hv).dataPtr.toNat = views[i].toNat + 88 :=
    dataPtr_toNat_of_lt (by
      have := sh.accNW
      omega)
  have ptr : (views[i].dataPtr + UInt64.ofNat off).toNat = views[i].toNat + 88 + off := by
    rw [u64_add_ofNat_toNat_noWrap (by
      rw [dp]
      have := sh.accNW
      omega), dp]
  refine (initial_byte_of_serialized geom marshal i ht off fit).trans (wire.above _ ?_)
  have := sh.accLo
  omega

/-- Arbitrary bounded data slices relocate byte-for-byte, independently of the trailing count. -/
theorem initial_bytes_from_caller {s u raw : SvmState} {call : CpiCallArgs}
    {program : AccountView} {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (geom : TrailCpiTransport u (call.inv u) views (accKey s program))
    (marshal : marshalCpiCalleeState (accKey s program) u.mem (call.inv u) = some raw)
    (i : Nat) (ht : i < (call.inv u).infos.length) (off n : Nat)
    (fit : off + n ≤ ((call.inv u).infos[i]'ht).dataLen.toNat) :
    memReadBytes raw.mem ((calleeView u (call.inv u) i).dataPtr + UInt64.ofNat off) n =
      memReadBytes s.mem ((views[i]'(geom.lengthEq ▸ ht)).dataPtr + UInt64.ofNat off) n := by
  refine bytes_eq_of_offsets fun j hj => ?_
  have add (p : Ptr) : p + UInt64.ofNat off + UInt64.ofNat j = p + UInt64.ofNat (off + j) := by
    rw [UInt64.ofNat_add, UInt64.add_assoc]
  rw [add, add]
  exact initial_byte_from_caller wire hi geom marshal i ht (off + j) (by omega)

/-- The typed four-byte fields used by Core and SPL relocate from the caller. -/
theorem initial_u32_from_caller {s u raw : SvmState} {call : CpiCallArgs}
    {program : AccountView} {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (geom : TrailCpiTransport u (call.inv u) views (accKey s program))
    (marshal : marshalCpiCalleeState (accKey s program) u.mem (call.inv u) = some raw)
    (i : Nat) (ht : i < (call.inv u).infos.length) (off : UInt64)
    (fit : off.toNat + 4 ≤ ((call.inv u).infos[i]'ht).dataLen.toNat) :
    raw.readU32 ((calleeView u (call.inv u) i).dataPtr + off) =
      s.readU32 ((views[i]'(geom.lengthEq ▸ ht)).dataPtr + off) := by
  have bytes := initial_bytes_from_caller wire hi geom marshal i ht off.toNat 4 fit
  simp only [UInt64.ofNat_toNat, memReadBytes_4_eq_u32ToLeBytes] at bytes
  exact u32ToLeBytes_injective bytes

/-- Embedded data pubkeys relocate just like header keys, at every bounded data offset. -/
theorem initial_pubkey_from_caller {s u raw : SvmState} {call : CpiCallArgs}
    {program : AccountView} {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (geom : TrailCpiTransport u (call.inv u) views (accKey s program))
    (marshal : marshalCpiCalleeState (accKey s program) u.mem (call.inv u) = some raw)
    (i : Nat) (ht : i < (call.inv u).infos.length) (off : UInt64)
    (fit : off.toNat + 32 ≤ ((call.inv u).infos[i]'ht).dataLen.toNat) :
    readPubkey raw ((calleeView u (call.inv u) i).dataPtr + off) =
      readPubkey s ((views[i]'(geom.lengthEq ▸ ht)).dataPtr + off) := by
  have bytes := initial_bytes_from_caller wire hi geom marshal i ht off.toNat 32 fit
  simp only [UInt64.ofNat_toNat, memReadBytes_32_eq_pubkeyToBytes] at bytes
  exact pubkeyToBytes_injective bytes

/-- A writable positional meta and successful privilege validation grant effective write access. -/
theorem meta_write_of_resolved {u : SvmState} {inv : CpiInvocation}
    {views : List AccountView} {program : Pubkey}
    (geom : TrailCpiTransport u inv views program) (priv : cpiPrivilegesValid u.mem inv = true)
    (i : Nat) (hi : i < inv.infos.length)
    (hm : i < (decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat).length)
    (writable : ((decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat)[i]'hm).isWritable = true)
    (key : (inv.infos[i]'hi).keyPtr =
      ((decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat)[i]'hm).pubkeyPtr) :
    cpiMetaAllowsWrite u.mem inv (inv.infos[i]'hi) = true := by
  obtain ⟨_, _, _, nonzero, resolved, res, check⟩ := (cpiMetasResolveOk_eq_true_iff u.mem inv).mp priv
  have same : resolved = inv.infos := Option.some.inj (res.symm.trans geom.resolve)
  subst resolved
  have caller := (check i hm hi).1
  simp only [writable, Bool.not_true, Bool.false_or] at caller
  have ml : inv.metasLen ≠ 0 := fun zero => by
    simp only [zero] at hm
    exact Nat.not_lt_zero _ hm
  have any : (decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat).any
      (fun m => m.isWritable && memEq32 u.mem (inv.infos[i]'hi).keyPtr m.pubkeyPtr) = true :=
    List.any_eq_true.mpr
      ⟨_, List.getElem_mem hm, by simp only [writable, key, memEq32, beq_self_eq_true, Bool.true_and]⟩
  unfold cpiMetaAllowsWrite
  simp only [caller, Bool.not_true, beq_false_of_ne ml, beq_false_of_ne (nonzero ml),
    Bool.false_or, Bool.false_eq_true, ↓reduceIte, any]

theorem trail_writable_of_sel {u : SvmState} {a : Accs} {mkts : List AccountView}
    {inv : CpiInvocation} {program : Pubkey}
    (metas : decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat =
      expectedCpiMetasList (vtEntriesTrail a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts))
    (geom : TrailCpiTransport u inv (WViews a mkts) program)
    (priv : cpiPrivilegesValid u.mem inv = true) (i : Nat) (hi : i < inv.infos.length)
    (sel : i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 5) :
    cpiMetaAllowsWrite u.mem inv (inv.infos[i]'hi) = true := by
  have hm : i < (decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat).length := by
    rw [metas]
    rcases sel with rfl | rfl | rfl | rfl
    all_goals simp [vtEntriesTrail, vtEntries, expectedCpiMetasList]
  refine meta_write_of_resolved geom priv i hi hm ?_ ?_
  · simp only [metas]
    rcases sel with rfl | rfl | rfl | rfl
    all_goals rfl
  · simp only [metas, (geom.shape i hi).keyEq]
    rcases sel with rfl | rfl | rfl | rfl
    all_goals simp [WViews, vtViewsTrail, vtEntriesTrail, vtEntries, expectedCpiMetasList,
      expectedCpiMeta, AccountView.keyPtr]

theorem trail_signer_of_meta {u : SvmState} {a : Accs} {mkts : List AccountView}
    {inv : CpiInvocation} {program : Pubkey}
    (metas : decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat =
      expectedCpiMetasList (vtEntriesTrail a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts))
    (geom : TrailCpiTransport u inv (WViews a mkts) program)
    (priv : cpiPrivilegesValid u.mem inv = true) (hi : 2 < inv.infos.length) :
    cpiMetaAllowsSign u.mem inv (inv.infos[2]'hi) = true := by
  obtain ⟨_, _, _, nonzero, resolved, res, check⟩ := (cpiMetasResolveOk_eq_true_iff u.mem inv).mp priv
  have same : resolved = inv.infos := Option.some.inj (res.symm.trans geom.resolve)
  subst resolved
  have hm : 2 < (decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat).length := by
    rw [metas]
    simp [vtEntriesTrail, vtEntries, expectedCpiMetasList]
  have auth := (check 2 hm hi).2
  have atMeta : (decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat)[2]'hm =
      expectedCpiMeta a.vaultAuthPda 0 1 := by
    simp only [metas, vtEntriesTrail, vtEntries]
    rfl
  simp only [atMeta, expectedCpiMeta, show ((1 : UInt8) != 0) = true from rfl, Bool.not_true, Bool.false_or] at auth
  have ml : inv.metasLen ≠ 0 := fun eq => by
    rw [eq] at hm
    exact Nat.not_lt_zero _ hm
  have any : (decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat).any
      (fun m => m.isSigner && memEq32 u.mem (inv.infos[2]'hi).keyPtr m.pubkeyPtr) = true := by
    refine List.any_eq_true.mpr ⟨_, List.getElem_mem hm, ?_⟩
    rw [atMeta, (geom.shape 2 hi).keyEq]
    change true && memEq32 u.mem (a.vaultAuthPda + ABI.accKeyOffset) (a.vaultAuthPda + ABI.accKeyOffset) = true
    simp only [memEq32_self]
    rfl
  unfold cpiMetaAllowsSign
  simp only [beq_false_of_ne ml, beq_false_of_ne (nonzero ml), Bool.false_or, Bool.false_eq_true,
    ↓reduceIte, auth, any, Bool.and_true]

/-- The actual vault CPI grants all three payment/gate writes for any trailing-market count. -/
theorem payment_writable_of_transport {s u : SvmState} {a : Accs} {mkts : List AccountView}
    (wire : CpiInvokeSpec s u
      (VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call
      a.percProg ⟨s.stackSp - 1208 + 1120, 9⟩
      (VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).entries (WViews a mkts))
    (geom : TrailCpiTransport u
      ((VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u)
      (WViews a mkts) (accKey s a.percProg))
    (priv : cpiPrivilegesValid u.mem
      ((VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u) = true)
    (i : Nat) (hi : i <
      ((VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u).infos.length)
    (selected : i = 1 ∨ i = 3 ∨ i = 5) :
    cpiMetaAllowsWrite u.mem
      ((VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u)
      (((VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u).infos[i]'hi)
      = true :=
  trail_writable_of_sel wire.metas geom priv i hi (Or.inr selected)

theorem trail_payment_access_core {P u : SvmState} {a : Accs} {mkts : List AccountView} {ix : LeanSVM.ByteSlice}
    (wire : CpiInvokeSpec P u
      (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call
      a.percProg ix (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).entries
      (WViews a mkts))
    (geom : TrailCpiTransport u
      ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u)
      (WViews a mkts) (accKey P a.percProg))
    (priv : cpiPrivilegesValid u.mem
      ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u) = true)
    (pFit : PflOff.size.toNat ≤ (P.readU64 (a.vaultPfl + ABI.accDataLenOffset)).toNat)
    (dFit : SPL_TOKEN_AMOUNT_OFF.toNat + 8 ≤ (P.readU64 (a.destTok + ABI.accDataLenOffset)).toNat)
    (vFit : SPL_TOKEN_AMOUNT_OFF.toNat + 8 ≤ (P.readU64 (a.dexVault + ABI.accDataLenOffset)).toNat) :
    TrailPaymentAccess u
      ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u) := by
  have seven : 7 ≤ ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint
      a.dexVault a.tokProg mkts).call.inv u).infos.length := by
    rw [geom.lengthEq]
    simp only [WViews, vtViewsTrail, List.length_append, List.length_cons, List.length_nil]
    omega
  refine ⟨seven, fun i hi sel => trail_writable_of_sel wire.metas geom priv i hi (Or.inr sel), ?_, ?_, ?_⟩
  all_goals simp only [wire.infos, expectedCpiInfosList, List.getElem_cons_succ, List.getElem_cons_zero,
    expectedCpiInfo, WViews, vtViewsTrail, List.cons_append, List.nil_append]
  · exact pFit
  · exact dFit
  · exact vFit

/-- All payment-access fields follow from caller lengths and the actual writable CPI metas. -/
theorem payment_access_of_transport {s u : SvmState} {a : Accs} {mkts : List AccountView}
    (wire : CpiInvokeSpec s u
      (VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call
      a.percProg ⟨s.stackSp - 1208 + 1120, 9⟩
      (VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).entries (WViews a mkts))
    (geom : TrailCpiTransport u
      ((VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u)
      (WViews a mkts) (accKey s a.percProg))
    (priv : cpiPrivilegesValid u.mem
      ((VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u) = true)
    (geometry : VtGeomTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts) :
    TrailPaymentAccess u
      ((VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u) :=
  trail_payment_access_core wire geom priv geometry.pFit geometry.dFit geometry.vFit

/-- Caller account data for a nonempty trailing Op 7 invocation. -/
structure GeneralOp7TrailHyps (s : SvmState) (a : Accs) (mkts : List AccountView) (amount : UInt64) : Prop where
  nonempty : 1 ≤ mkts.length
  eight : mkts.length ≤ 8
  linked : ∃ fallback, s.cpiHandler =
    calleeLinkedProgramCpiHandler (accKey s a.percProg) (coreDispatchAtSlot s.slot) fallback
  room : StackRoom s 2000
  serialized : SerializedTrail s (WViews a mkts)
  program : inAccMem a.percProg 88
  headerClear : ∀ v ∈ a.percProg :: WViews a mkts, Avoids v 88 (Wall a)
  dataClear : ∀ v ∈ WViews a mkts, Avoids v.dataPtr (s.readU64 (v + ABI.accDataLenOffset)) (Wall a)
  spl : CoreSplFacts
    { s with
      cpiHandler := defaultCpiHandler
      callerProgramId := pubkeyToBytes (accKey s a.percProg)
      linkedCalleeProgs := [] } a.dex a.tokProg a.dexVault a.mint a.destTok amount
  positive : amount > 0
  dexOwner : accOwner s a.dex = accKey s a.percProg
  dexLength : s.readU64 (a.dex + ABI.accDataLenOffset) = DexOff.size
  dexMagic : s.readU32 (a.dex.dataPtr + DexOff.magic) = MAGIC_DEX
  portfolioOwner : accOwner s a.vaultPfl = accKey s a.percProg
  portfolioLength : s.readU64 (a.vaultPfl + ABI.accDataLenOffset) = PflOff.size
  portfolioMagic : s.readU32 (a.vaultPfl.dataPtr + PflOff.magic) = MAGIC_PORTFOLIO
  portfolioDex : accKey s a.dex = readPubkey s (a.vaultPfl.dataPtr + PflOff.dex)
  portfolioAuthority : accKey s a.vaultAuthPda = readPubkey s (a.vaultPfl.dataPtr + PflOff.owner)
  capital : amount.toNat ≤ (s.readU64 (a.vaultPfl.dataPtr + PflOff.capital)).toNat
  totalCapital : amount.toNat ≤ (s.readU64 (a.dex.dataPtr + DexOff.totalCapital)).toNat
  vaultBalance : amount.toNat ≤ (s.readU64 (a.dex.dataPtr + DexOff.vaultBalance)).toNat
  noOverflow : (s.readU64 (a.vaultPfl.dataPtr + PflOff.capital)).toNat - amount.toNat +
    (s.readU64 (a.vaultPfl.dataPtr + PflOff.totalLockedMm)).toNat < 2 ^ 64
  five : 5 * (s.readU64 (a.vaultPfl.dataPtr + PflOff.totalIm)).toNat ≤
    (s.readU64 (a.vaultPfl.dataPtr + PflOff.capital)).toNat - amount.toNat +
      (s.readU64 (a.vaultPfl.dataPtr + PflOff.totalLockedMm)).toNat
  marketLengths : ∀ m ∈ mkts, s.readU64 (m + ABI.accDataLenOffset) = Market.size
  fresh : OpenLegFacts a.vaultPfl.dataPtr (a.percProg + ABI.accKeyOffset) s.slot mkts s

end Percolator.Verify.AbstractVaultOpenTrailAccess
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultOpenTrailAccess."