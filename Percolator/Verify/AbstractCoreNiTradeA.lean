import Percolator.Verify.TypedCoreNoninterference
import Percolator.Verify.AbstractTradeWire1
import Percolator.Verify.AbstractTradeWire2
import Percolator.Verify.AbstractTradeWire3
import Percolator.Verify.AbstractCoreExactRules

namespace Percolator.Verify.AbstractCoreNiTrade

open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedCoreNoninterference

/-- Matching a signed portfolio owner would put the protected owner among the signers. -/
theorem signed_owner_excludes_protected
    {p d o k target authority : Pubkey} {c : AccountDb} {n : Nat}
    {signers : List Pubkey} {a : ChainAcct}
    (hFlat : FlatNonDelegatedPortfolioAt p d o c k n) (hNoSign : o ∉ signers)
    (ha : c.accts target = some a) (owner : (pflOf a).owner = authority)
    (signed : authority ∈ signers) : target ≠ k := by
  obtain ⟨old, hold, _, _, ho, _⟩ := hFlat
  intro eq
  rw [eq, hold] at ha
  cases Option.some.inj ha
  exact hNoSign ((ho.symm.trans owner) ▸ signed)

/-- An active non-flat target leg excludes the protected portfolio. -/
theorem active_leg_excludes_protected
    {p d o k target : Pubkey} {c : AccountDb} {n : Nat} {a : ChainAcct}
    (hFlat : FlatNonDelegatedPortfolioAt p d o c k n)
    (ha : c.accts target = some a) (j : Fin 8)
    (active : (legOf a j).active ≠ 0) (side : (legOf a j).side ≠ SIDE_FLAT) :
    target ≠ k := by
  obtain ⟨old, hold, _, _, _, flat, _⟩ := hFlat
  intro eq
  rw [eq, hold] at ha
  cases Option.some.inj ha
  exact (flat j).elim active side

/-- A delegated LP cannot be the protected portfolio. -/
theorem matcher_context_excludes_protected
    {p d o k target : Pubkey} {c : AccountDb} {n : Nat} {a : ChainAcct}
    (hFlat : FlatNonDelegatedPortfolioAt p d o c k n)
    (ha : c.accts target = some a) (ctx : (pflOf a).matcherCtx ≠ Pubkey.zero) :
    target ≠ k := by
  obtain ⟨old, hold, _, _, _, _, _, _, zero, _⟩ := hFlat
  intro eq
  rw [eq, hold] at ha
  cases Option.some.inj ha
  exact ctx zero

/-- The compiled matcher authorization checks exclude both trading portfolios. -/
theorem tradeWithMatcher_excludes_protected
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pflKey : Pubkey} {minCap : Nat}
    {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hFlat : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c pflKey minCap)
    (hNoSign : ownerKey ∉ signers) (hB : AgaveTxBounds c metas signers ix)
    (hRun : LiveOp.tradeWithMatcher.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    ∀ b : TxSlotBundle c metas signers ix w.progId 6,
      b.key 1 ≠ pflKey ∧ b.key 3 ≠ pflKey := by
  exact matcher_excludes_protected hFlat hNoSign hB hCpi hRun

open Core.TradeAndLiqOps Core.Kernels Core.Kernels.Specs
open AbstractTradeWire1 AbstractTradeWire3 AbstractKernelInvPfl
open LeanSVM.Verify.AgaveAuto LeanSVM.Verify.MathSpecs

/-- Owner and data transport suffices, even when lamports change. -/
theorem flat_nondelegated_of_account_data
    {p d o k : Pubkey} {c post : AccountDb} {n : Nat}
    (hFlat : FlatNonDelegatedPortfolioAt p d o c k n)
    (keep : ∀ a, c.accts k = some a →
      ∃ b, post.accts k = some b ∧ b.owner = a.owner ∧ b.data = a.data) :
    FlatNonDelegatedPortfolioAt p d o post k n := by
  obtain ⟨a, ha, fields⟩ := hFlat
  obtain ⟨b, hb, own, data⟩ := keep a ha
  exact ⟨b, hb, by simpa only [IsPflAcct, pflOf, legOf, own, data] using fields⟩

/-- Checked record sizes distinguish DEX and market slots from the protected portfolio. -/
theorem size_excludes_protected
    {p d o k target : Pubkey} {c : AccountDb} {n size : Nat} {a : ChainAcct}
    (hFlat : FlatNonDelegatedPortfolioAt p d o c k n)
    (ha : c.accts target = some a) (sz : a.data.size = size)
    (ne : size ≠ portfolioLayout.totalSize.toNat) : target ≠ k := by
  obtain ⟨old, hold, live, _⟩ := hFlat
  intro eq
  rw [eq, hold] at ha
  cases Option.some.inj ha
  exact ne (sz.symm.trans live.2.1)

/-- A frame on keys other than the protected portfolio transports its local predicate. -/
theorem flat_nondelegated_of_frame
    {p d o k : Pubkey} {c post : AccountDb} {n : Nat} {dirty : Pubkey → Prop}
    (hFlat : FlatNonDelegatedPortfolioAt p d o c k n)
    (frame : AccountFrame c post dirty) (clean : ¬ dirty k) :
    FlatNonDelegatedPortfolioAt p d o post k n := by
  exact flat_nondelegated_of_account_data hFlat fun a ha =>
    let ⟨b, hb, own, data, _⟩ := frame.present k a clean ha
    ⟨b, hb, own, data⟩

/-- The serialized owner check and signer flag exclude a checked portfolio slot. -/
theorem signed_slot_excludes_protected
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pflKey : Pubkey} {minCap n : Nat}
    (hFlat : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c pflKey minCap)
    (hNoSign : ownerKey ∉ signers) (b : TxSlotBundle c metas signers ix w.progId n)
    {i authority : Fin n} (portfolio : Owned b i PflOff.size MAGIC_PORTFOLIO)
    (nd : b.nonDup authority = true)
    (owner : (PortfolioHeader.read b.sPre (b.dataPtr i.val)).owner =
      readPubkey b.sPre (AccountView.keyPtr (b.slotPtr authority.val)))
    (signed : b.sPre.readU8 (b.slotPtr authority.val + ABI.accIsSignerOffset) ≠ 0) :
    b.key i ≠ pflKey := by
  have hdr := PortfolioHeader.readBytes_eq_read_pre b portfolio.nd
    (Nat.le_trans (by decide : PortfolioHeader.size.toNat ≤ PflOff.size.toNat) portfolio.fits)
  exact signed_owner_excludes_protected hFlat hNoSign portfolio.old
    ((congrArg PortfolioHeader.owner hdr).trans (owner.trans (b.lift_read_keyPtr nd)))
    ((b.slot_info nd).2.2.2.2.2.2.2.1.mp signed)

theorem trade_excludes_protected
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pflKey : Pubkey} {minCap : Nat}
    {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hFlat : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c pflKey minCap)
    (hNoSign : ownerKey ∉ signers) (hB : AgaveTxBounds c metas signers ix)
    (hRun : LiveOp.trade.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    ∃ len : 6 ≤ metas.length,
      (fullBundle hB w.progId).key ⟨2, by omega⟩ ≠ pflKey ∧
      (fullBundle hB w.progId).key ⟨4, by omega⟩ ≠ pflKey := by
  obtain ⟨_, _, _, _, left, right, _⟩ := handleTrade_core_spec w hB hRun
  let b := fullBundle hB w.progId
  change handleTrade ACC_MEM_LO (b.sPreCpi hCpi) = .ok () sPost at hRun
  unfold handleTrade at hRun
  obtain ⟨accs, _, unpack, hRun⟩ := (bind_ok_iff ..).mp hRun
  unfold TradePrefixAccs.unpack at unpack
  obtain ⟨⟨_, _, _, _, _, _, _, _⟩, _, parse, unpack⟩ := (bind_ok_iff ..).mp unpack
  obtain ⟨rfl, len, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := (b.validInputWithCpi hCpi).parse6_ok parse
  rw [show b.specs.length = metas.length from txAccSpecs_length c metas signers] at len
  svm_symexec unpack 15 using [@AccountView.requireNonDup, @LeanSVM.requireNonDup]
  obtain ⟨_, _, dup, unpack⟩ := (bind_ok_iff ..).mp unpack
  obtain ⟨rfl, idx, hidx, _, rfl, ndx, _⟩ :=
    resolveDup_txAccSpecs_ok (s := b.sPreCpi hCpi) (progId := w.progId)
      (k := 5) (prev := 3) hB rfl (by omega) (by omega) dup
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp unpack
  svm_symexec hRun 12
  svm_peel_body hRun with guards
  have canonical (i : Fin metas.length) := nonDup_of_marker_above hB w.progId i.isLt (s := b.sPreCpi hCpi)
    fun x _ => congrFun (b.sPreCpi_mem hCpi) x
  have nd3 := canonical ⟨3, by omega⟩ hreq_3
  have ndIdx : b.nonDup ⟨idx, hidx⟩ = true := by
    change !((txAccSpecs c metas signers)[idx]'_).isDup = true
    rw [ndx]
    rfl
  rw [dmp_hdr_mem (b.sPreCpi_mem hCpi), dmp_rp_mem (b.sPreCpi_mem hCpi)] at hkey_3 hkey_4
  rw [b.sPreCpi_readU8] at hrequireSigner hrequireSigner_1
  exact ⟨len, signed_slot_excludes_protected hFlat hNoSign b left nd3 hkey_3 hrequireSigner,
    signed_slot_excludes_protected hFlat hNoSign b right ndIdx hkey_4 hrequireSigner_1⟩

theorem trade_preserves_flat_nondelegated
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pflKey : Pubkey} {minCap : Nat}
    {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hFlat : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c pflKey minCap)
    (hNoSign : ownerKey ∉ signers) (hB : AgaveTxBounds c metas signers ix)
    (hRun : LiveOp.trade.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey
      (commitTx c metas signers sPost) pflKey minCap := by
  obtain ⟨len, _, dex, market, left, right, body⟩ := handleTrade_core_spec w hB hRun
  let b := fullBundle hB w.progId
  obtain ⟨_, nl, nr⟩ := trade_excludes_protected hFlat hNoSign hB hRun
  have mem := (body.frame.to_memStackOr (Nat.le_refl _)).weaken fun x hx =>
    dataSlots_wall dex market left right x hx
  refine flat_nondelegated_of_frame (dirty := (· ≠ pflKey)) hFlat (accountFrame_of_avoid hB rfl mem
    (SlotsAvoid.of_dirtyDataSlots (b := b) (slots := [0, 1, 2, 4]) fun ⟨i, _⟩ hi => ?_)) (fun h => h rfl)
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 4 := by simpa using hi
  · exact size_excludes_protected hFlat dex.old dex.is.2.1 (by decide)
  · exact size_excludes_protected hFlat market.old market.is.2.1 (by decide)
  · exact nl
  · exact nr

theorem clearDeadLeg_preserves_flat_nondelegated
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pflKey : Pubkey} {minCap : Nat}
    {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hFlat : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c pflKey minCap)
    (hB : AgaveTxBounds c metas signers ix)
    (hRun : LiveOp.clearDeadLeg.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey
      (commitTx c metas signers sPost) pflKey minCap := by
  obtain ⟨u, idx, hi, active, side, cert⟩ := handleClearDeadLeg_core_spec w hB hRun
  have read := chain_leg_eq_read u.pf.vp u.agP hi
  rw [UInt64.ofNat_toNat] at read
  have np := active_leg_excludes_protected hFlat u.hP ⟨idx.toNat, hi⟩
    (by rwa [read]) (by rwa [read])
  have mem := cert.1.weaken fun _ => dmp_foot_dirty u
  refine flat_nondelegated_of_frame (dirty := (· ≠ pflKey)) hFlat (accountFrame_of_avoid hB rfl mem
    (SlotsAvoid.of_dirtyDataSlots (b := u.b) (slots := [0, 1, 2]) fun ⟨i, _⟩ hi => ?_)) (fun h => h rfl)
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by simpa using hi
  · exact size_excludes_protected hFlat u.hD u.szD (by decide)
  · exact size_excludes_protected hFlat u.hM u.szM (by decide)
  · exact np

end Percolator.Verify.AbstractCoreNiTrade

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreNiTrade."
