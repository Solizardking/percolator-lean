import Percolator.Verify.AbstractOpenStepMatcherLoop
import Percolator.Verify.AbstractOpenOwnerMatcherPrefix

namespace Percolator.Verify.AbstractOpenStepReadback
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractKernelInvPfl
open Percolator.Verify.AbstractTradeWire3 Percolator.Verify.AbstractOpenOwnerBase
open Percolator.Verify.AbstractOpenOwnerMatcherPrefix
open Percolator.Verify.TypedOpenEquityKernels Percolator.Verify.AbstractOpenStepDefs
open Percolator.Verify.AbstractOpenStepFrames Percolator.Verify.AbstractOpenStepMatcherLoop

private theorem read_facts {a : ChainAcct} {s : SvmState} {p : Ptr}
    (hHdr : pflOf a = PortfolioHeader.read s p)
    (hLegs : ∀ j : Nat, j < 8 → legOf a j = Leg.read s (legPtrAt p (UInt64.ofNat j))) :
    portfolioEquity a = portfolioEquityState s p ∧
    (∀ j : Nat, j < 8 → legEquity a j = legEquityState s p (UInt64.ofNat j)) ∧
    (PortfolioInactiveZeroPnl a ↔ InactiveLegsZeroPnl s p) := by
  refine ⟨portfolioEquity_of_read hHdr hLegs, fun j hj => ?_,
    PortfolioInactiveZeroPnl.iff_state fun j => hLegs j.val j.isLt⟩
  unfold legEquity legEquityState
  rw [hHdr, hLegs j hj]

theorem pre_portfolio_read {c metas signers ix pid n}
    (b : TxSlotBundle c metas signers ix pid n) {i : Fin n}
    (nd : b.nonDup i = true) (hFit : PflOff.size.toNat ≤ (b.acct i).data.size) :
    pflOf (b.acct i) = PortfolioHeader.read b.sPre (b.dataPtr i.val) ∧
    (∀ j : Nat, j < 8 → legOf (b.acct i) j = Leg.read b.sPre (legPtrAt (b.dataPtr i.val) (UInt64.ofNat j))) ∧
    portfolioEquity (b.acct i) = portfolioEquityState b.sPre (b.dataPtr i.val) ∧
    (∀ j : Nat, j < 8 → legEquity (b.acct i) j = legEquityState b.sPre (b.dataPtr i.val) (UInt64.ofNat j)) ∧
    (PortfolioInactiveZeroPnl (b.acct i) ↔ InactiveLegsZeroPnl b.sPre (b.dataPtr i.val)) := by
  obtain ⟨hHdr, hLegs, -⟩ := portfolioLayout.readBytes_pre b nd (portfolioLayout_totalSize ▸ hFit)
  exact ⟨hHdr, hLegs, read_facts hHdr hLegs⟩

theorem commit_portfolio_read {c metas signers ix pid n}
    (b : TxSlotBundle c metas signers ix pid n) {i : Fin n} {sPost : SvmState}
    (nd : b.nonDup i = true) (wr : metaIsWritable metas (b.key i) = true)
    (hFit : PflOff.size.toNat ≤ (b.acct i).data.size)
    (hHdr : AccMemUnchanged b.sPre sPost (b.slotPtr i.val) 88) :
    ∃ a : ChainAcct,
      (commitTx c metas signers sPost).accts (b.key i) = some a ∧
      a.owner = (b.acct i).owner ∧ a.data.size = (b.acct i).data.size ∧
      pflOf a = PortfolioHeader.read sPost (b.dataPtr i.val) ∧
      (∀ j : Nat, j < 8 → legOf a j = Leg.read sPost (legPtrAt (b.dataPtr i.val) (UInt64.ofNat j))) ∧
      portfolioEquity a = portfolioEquityState sPost (b.dataPtr i.val) ∧
      (∀ j : Nat, j < 8 → legEquity a j = legEquityState sPost (b.dataPtr i.val) (UInt64.ofNat j)) ∧
      (PortfolioInactiveZeroPnl a ↔ InactiveLegsZeroPnl sPost (b.dataPtr i.val)) := by
  have hr := (TxCommitFrame.readback_of_header ⟨nd, wr⟩ hHdr).1
  obtain ⟨hPost, hLegs⟩ := hr.readArray portfolioLayout (portfolioLayout_totalSize ▸ hFit)
  exact ⟨_, hr.lookup, hr.owner_eq, hr.data_size_eq, hPost, hLegs, read_facts hPost hLegs⟩

theorem pre_portfolio_snap {c metas signers ix pid n}
    (b : TxSlotBundle c metas signers ix pid n) {i : Fin n}
    (nd : b.nonDup i = true) (hFit : PflOff.size.toNat ≤ (b.acct i).data.size) :
    PortfolioSnap.ofAcct (b.acct i) = PortfolioSnap.ofState b.sPre (b.dataPtr i.val) := by
  obtain ⟨hHdr, hLegs, -⟩ := pre_portfolio_read b nd hFit
  unfold PortfolioSnap.ofAcct PortfolioSnap.ofState
  rw [hHdr, funext fun j : Fin 8 => hLegs j.val j.isLt]

theorem commit_portfolio_snap {c metas signers ix pid n}
    (b : TxSlotBundle c metas signers ix pid n) {i : Fin n} {sPost : SvmState}
    (nd : b.nonDup i = true) (wr : metaIsWritable metas (b.key i) = true)
    (hFit : PflOff.size.toNat ≤ (b.acct i).data.size)
    (hHdr : AccMemUnchanged b.sPre sPost (b.slotPtr i.val) 88) :
    ∃ a : ChainAcct,
      (commitTx c metas signers sPost).accts (b.key i) = some a ∧
      PortfolioSnap.ofAcct a = PortfolioSnap.ofState sPost (b.dataPtr i.val) ∧
      (PortfolioInactiveZeroPnl a ↔ InactiveLegsZeroPnl sPost (b.dataPtr i.val)) := by
  obtain ⟨a, hLook, -, -, hPost, hLegs, -, -, hIff⟩ := commit_portfolio_read b nd wr hFit hHdr
  refine ⟨a, hLook, ?_, hIff⟩
  unfold PortfolioSnap.ofAcct PortfolioSnap.ofState
  rw [hPost, funext fun j : Fin 8 => hLegs j.val j.isLt]

theorem pre_market_read {c metas signers ix pid n}
    (b : TxSlotBundle c metas signers ix pid n) {i : Fin n}
    (nd : b.nonDup i = true) (hFit : Market.size.toNat ≤ (b.acct i).data.size) :
    mktOf (b.acct i) = Market.read b.sPre (b.dataPtr i.val) :=
  Market.readBytes_eq_read_pre b nd hFit

theorem signed_slot_ne_open
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pKey : Pubkey} {n : Nat}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (hNoSign : ownerKey ∉ signers) (b : TxSlotBundle c metas signers ix w.progId n)
    {i authority : Fin n} (portfolio : Owned b i PflOff.size MAGIC_PORTFOLIO)
    (nd : b.nonDup authority = true)
    (owner : (PortfolioHeader.read b.sPre (b.dataPtr i.val)).owner =
      readPubkey b.sPre (AccountView.keyPtr (b.slotPtr authority.val)))
    (signed : b.sPre.readU8 (b.slotPtr authority.val + ABI.accIsSignerOffset) ≠ 0) :
    b.key i ≠ pKey := by
  obtain ⟨a, lookup, _, _, own⟩ := hOpen
  have hdr := PortfolioHeader.readBytes_eq_read_pre b portfolio.nd
    (Nat.le_trans (by decide : PortfolioHeader.size.toNat ≤ PflOff.size.toNat) portfolio.fits)
  intro eq
  have same := Option.some.inj (portfolio.old.symm.trans (eq ▸ lookup))
  have authorityEq : (pflOf (b.acct i)).owner = b.key authority :=
    (congrArg PortfolioHeader.owner hdr).trans (owner.trans (b.lift_read_keyPtr nd))
  rw [same, own] at authorityEq
  exact hNoSign (authorityEq.symm ▸ (b.slot_info nd).2.2.2.2.2.2.2.1.mp signed)

theorem sized_slot_ne_open {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid dexKey ownerKey pKey : Pubkey} {n : Nat} {pre : ChainAcct}
    (hOpen : OpenPortfolioAt pid dexKey ownerKey c pKey) (lookup : c.accts pKey = some pre)
    (b : TxSlotBundle c metas signers ix pid n) {i : Fin n} {size : UInt64} {magic : UInt32}
    (slot : Owned b i size magic) (ne : size.toNat ≠ portfolioLayout.totalSize.toNat) :
    b.key i ≠ pKey := by
  obtain ⟨old, oldLookup, live, _⟩ := hOpen
  cases Option.some.inj (oldLookup.symm.trans lookup)
  intro eq
  have same := Option.some.inj (slot.old.symm.trans (eq ▸ lookup))
  exact ne (slot.is.2.1.symm.trans (same ▸ live.2.1))

theorem handleTrade_unsigned_stutter
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pKey : Pubkey} {pre : ChainAcct} {sPost : SvmState}
    {hCpi : VerifyCpiHandler}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre) (hNoSign : ownerKey ∉ signers)
    (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleTrade ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    (commitTx c metas signers sPost).accts pKey = some pre := by
  obtain ⟨len, _, dex, market, left, right, body⟩ := handleTrade_core_spec w hB hRun
  let b := fullBundle hB w.progId
  have hUnp : handleTrade ACC_MEM_LO (b.sPreCpi hCpi) = .ok () sPost := hRun
  unfold handleTrade at hUnp
  obtain ⟨accs, _, unpack, hUnp⟩ := (bind_ok_iff ..).mp hUnp
  unfold TradePrefixAccs.unpack at unpack
  obtain ⟨⟨_, _, _, _, _, _, _, _⟩, _, parse, unpack⟩ := (bind_ok_iff ..).mp unpack
  obtain ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := (b.validInputWithCpi hCpi).parse6_ok parse
  svm_symexec unpack 15 using [@AccountView.requireNonDup, @LeanSVM.requireNonDup]
  obtain ⟨_, _, dup, unpack⟩ := (bind_ok_iff ..).mp unpack
  obtain ⟨rfl, idx, hidx, _, rfl, ndx, _⟩ :=
    resolveDup_txAccSpecs_ok (s := b.sPreCpi hCpi) (progId := w.progId)
      (k := 5) (prev := 3) hB rfl (by omega) (by omega) dup
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp unpack
  svm_symexec hUnp 12
  svm_peel_body hUnp with guards
  have canonical (i : Fin metas.length) := nonDup_of_marker_above hB w.progId i.isLt (s := b.sPreCpi hCpi)
    fun x _ => congrFun (b.sPreCpi_mem hCpi) x
  have nd3 := canonical ⟨3, by omega⟩ hreq_3
  have ndIdx : b.nonDup ⟨idx, hidx⟩ = true := by
    change !((txAccSpecs c metas signers)[idx]'_).isDup = true
    rw [ndx]
    rfl
  rw [AbstractTradeWire1.dmp_hdr_mem (b.sPreCpi_mem hCpi), AbstractTradeWire1.dmp_rp_mem (b.sPreCpi_mem hCpi)]
    at hkey_3 hkey_4
  rw [b.sPreCpi_readU8] at hrequireSigner hrequireSigner_1
  have nl := signed_slot_ne_open hOpen hNoSign b left nd3 hkey_3 hrequireSigner
  have nr := signed_slot_ne_open hOpen hNoSign b right ndIdx hkey_4 hrequireSigner_1
  have frame := (body.frame.to_memStackOr (Nat.le_refl _)).weaken (dataSlots_wall dex market left right)
  refine (b.commitTx_untouched_of_memStackOr rfl
    (frame.weaken (fun _ => b.inDirtyDataSlots_sub_inDirtySlots))
    (fun i _ same mem => by
      obtain c0 | c1 | c2 | c4 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 4 := by
        simpa only [List.mem_cons, List.not_mem_nil, or_false] using mem
      · exact sized_slot_ne_open hOpen lookup b dex (by decide) ((Fin.ext c0 : i = ⟨0, by omega⟩) ▸ same)
      · exact sized_slot_ne_open hOpen lookup b market (by decide) ((Fin.ext c1 : i = ⟨1, by omega⟩) ▸ same)
      · exact nl ((Fin.ext c2 : i = ⟨2, by omega⟩) ▸ same)
      · exact nr ((Fin.ext c4 : i = ⟨4, by omega⟩) ▸ same))
    (fun missing => by simp [lookup] at missing)).trans lookup

end Percolator.Verify.AbstractOpenStepReadback

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOpenStepReadback."
