import LeanSVM.Verify.TxForward
import LeanSVM.Verify.TxBuilderAuto
import LeanSVM.Verify.StructFrameAuto
import LeanSVM.Verify.ChainLiveness
import LeanSVM.Verify.ConstructiveChainAuto
import Percolator.Verify.AbstractSimpleSpecs
import Percolator.Verify.AbstractTradeAndLiqSpecs
import Percolator.Verify.AbstractKernelSpecs
import Percolator.Verify.TypedChainComposition
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractWindDownAndLiveness
open LeanSVM LeanSVM.Verify HandlerAuto ExecAuto SymExec TxBuilderAuto WireAuto WireAuto.CpiBufAuto TxCommitFrame
open TxForward FrameAuto ConstructiveChainAuto Percolator.TypedAccounts
open LeanSVM.Verify.ChainLiveness (serializeTx_slot_accIsWritable)
/-- Serialization resets the stack pointer independently of the persistent chain. -/
theorem serializeTx_stack_aligned (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (pid : Pubkey) : (serializeTx c metas signers ix pid).stackSp = 0x300000000 ∧
      (serializeTx c metas signers ix pid).stackSp.toNat % 8 = 0 :=
  ⟨rfl, show (0x300000000 : UInt64).toNat % 8 = 0 by decide⟩
theorem bind_step {α β : Type} {f : SolanaM α} {k : α → SolanaM β} {s t u : SvmState} {a : α} {b : β}
    (first : f s = .ok a t) (next : k a t = .ok b u) : (f >>= k) s = .ok b u := (bind_ok_iff ..).mpr ⟨a, t, first, next⟩
theorem guard {p : Bool} {err : UInt64} {s : SvmState} (h : p = true) : SolanaM.require p err s = .ok () s :=
  (require_ok_iff ..).mpr ⟨h, rfl⟩
/-- A typed getter returns the field of the record known to sit at its pointer. -/
theorem fieldRun {α β : Type} {before record : α} {s : SvmState} {action : SolanaM β}
    (field : α → β) (h : before = record) (run : action s = .ok (field before) s := by rfl) :
    action s = .ok (field record) s := h ▸ run
theorem slot_acct {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) {i : Fin n} {a : ChainAcct}
    (h : c.accts (b.key i) = some a) : b.acct i = a := by simp [TxSlotBundle.acct, Chain.acctOrEmpty, h]
private theorem read_pre {c metas sg ix pid n} {α : Type} (codec : TypedStructCodec α)
    (b : TxSlotBundle c metas sg ix pid n) {i : Fin n} (nd : b.nonDup i = true) {a : ChainAcct}
    (ha : c.accts (b.key i) = some a) (le : codec.size.toNat ≤ (b.acct i).data.size) :
    codec.readBytes a.data = codec.read b.sPre (b.dataPtr i.val) := by
  simpa only [slot_acct b ha, TxSlotBundle.dataPtr] using ((slotFacts b i.isLt nd).readStruct codec le).symm
theorem writable {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) {i : Fin n} (nd : b.nonDup i = true)
    (hw : metaIsWritable metas (b.key i) = true) :
    AccountView.requireWritable (b.slotPtr i.val) Err.invalidAccountData b.sPre = .ok () b.sPre :=
  (fwd_checkWritable _ _ _ ((serializeTx_slot_accIsWritable c metas sg ix pid b.hB
    (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i nd)).mpr hw)).run
theorem owned_magic {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) {i : Fin n} (nd : b.nonDup i = true)
    {a : ChainAcct} {size : UInt64} {magic : UInt32} (ha : c.accts (b.key i) = some a) (ho : a.owner = pid)
    (hs : a.data.size = size.toNat) (fit : 4 ≤ size.toNat) (hm : byteArrayReadU32 a.data 0 = magic) {err : UInt64} :
    checkOwnedMagic (b.slotPtr i.val) b.progIdPtr size magic err b.sPre = .ok () b.sPre := by
  obtain ⟨sf, ae⟩ : _ ∧ _ := ⟨slotFacts b i.isLt nd, slot_acct b ha⟩
  have mag := sf.readU32 0 (ae ▸ hs ▸ fit)
  rw [UInt64.toNat_zero, ae, hm] at mag
  exact bind_step (fwd_checkOwned _ _ _ _ (sf.owner.trans (ae ▸ ho) |>.trans b.lift_progId.symm)
    (sf.dataLen.trans (by rw [ae, hs, UInt64.ofNat_toNat]))).run
    (fwd_checkMagic _ _ _ _ (by simpa only [u64_add_0, TxSlotBundle.dataPtr] using mag)).run
theorem clock_sample {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) :
    ∃ t, Core.Kernels.getClockSlot b.sPre = .ok c.slot t ∧
      MemStackOr b.sPre t (fun _ => False) ∧ t.stackSp = STACK_MEM_HI - 40 := by
  obtain ⟨sr, sa⟩ : MathSpecs.StackRoom b.sPre 41 ∧ b.sPre.stackSp.toNat % 8 = 0 :=
    ⟨⟨show 41 ≤ STACK_MEM_HI.toNat by decide, show STACK_MEM_HI.toNat ≤ _ by decide⟩,
      show STACK_MEM_HI.toNat % 8 = 0 by decide⟩
  obtain ⟨_, t, exec, hrl, sp⟩ := fwd_getClockSlot b.sPre sr sa
  obtain ⟨_, _, a, rest⟩ := (bind_ok_iff ..).mp exec.run
  obtain ⟨_, _, r, rest⟩ := (bind_ok_iff ..).mp rest
  obtain ⟨chk, next⟩ := SvmPeel.bind_require_ok rest
  exact ⟨t, bind_step a (bind_step r (bind_step (guard chk)
    (by simpa only [LeanSVM.loadU64, u64_add_0, show b.sPre.slot = c.slot from rfl, hrl] using next))), exec.mem, sp⟩
theorem route_serialized {c metas sg ix pid} (bounds : AgaveTxBounds c metas sg ix) (hlen : 0 < ix.size) :
    Core.dispatch ACC_MEM_LO (serializeTx c metas sg ix pid) =
      TypedChainComposition.route (byteArrayRead ix 0) ACC_MEM_LO (serializeTx c metas sg ix pid) := by
  have hB := bounds.2.2
  have len : 1 ≤ (UInt64.ofNat ix.size).toNat := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact hlen
  have byte := ChainLiveness.serializeTx_ix_readU8 c metas sg ix pid bounds 0 hlen
  rw [show (UInt64.ofNat 0) = 0 from rfl, u64_add_0] at byte
  rw [TypedChainComposition.dispatch_eq_route
    (serializeTx_valid_input_of_bounds c metas sg ix pid bounds).parseIxOnly_valid len, byte]
theorem leg_in_pfl {p : Ptr} (fspan : SpanValid p portfolioLayout.totalSize) {idx : UInt64}
    (hi : idx.toNat < 8) {x : Ptr} (hx : inSpan (Core.Kernels.legPtrAt p idx) Leg.size x) :
    inSpan p portfolioLayout.totalSize x := by
  have hf := portfolioLayout.frame_of_spanValid fspan
  have hNW := hf.noWrap
  have hBH : (portfolioLayout.arrBase p).toNat = p.toNat + portfolioLayout.hdr.size.toNat :=
    u64_add_toNat_noWrap (by omega)
  have hxA := (portfolioLayout.tailFrame hf).inSpan_slotAddr_sub hi (by
    change inSpan (portfolioLayout.slotPtr p idx) portfolioLayout.stride x at hx
    rwa [portfolioLayout.slotPtr_eq_slotAddr] at hx)
  unfold inSpan at hxA ⊢
  rw [hBH, (portfolioLayout.tailFrame hf).totalBytes_toNat, portfolioLayout.totalSize_toNat] at *
  exact ⟨by omega, by omega⟩
private theorem slot_prep {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) (i : Fin n)
    {a : ChainAcct} {sz : UInt64} {magic : UInt32} (nd : b.nonDup i = true) (ha : c.accts (b.key i) = some a)
    (ho : a.owner = pid) (hs : a.data.size = sz.toNat) (fit : 4 ≤ sz.toNat) (hm : byteArrayReadU32 a.data 0 = magic) :
    checkOwnedMagic (b.slotPtr i.val) b.progIdPtr sz magic PErr.invalidMagic b.sPre = .ok () b.sPre ∧
      SpanValid (b.dataPtr i.val) sz ∧ sz.toNat ≤ (b.acct i).data.size := by
  have om := owned_magic b nd ha ho hs fit hm (err := PErr.invalidMagic)
  obtain ⟨-, -, -, -, -, -, sp⟩ := b.lift_checkOwnedMagic nd fit om
  exact ⟨om, sp, slot_acct b ha ▸ Nat.le_of_eq hs.symm⟩
private theorem struct_frame {p : Ptr} {sa sb : SvmState} {W : Ptr → Prop} {sz off wd : UInt64}
    (sp : SpanValid p sz) (fit : off.toNat + wd.toNat ≤ sz.toNat) (hw : StructMemWrites p [⟨off, wd⟩] sa sb)
    (sub : ∀ x, inSpan p sz x → W x) : MemStackOr sa sb W :=
  MemStackOr.weaken (fun _ ⟨_, hg, hx⟩ => by
    cases List.mem_singleton.mp hg
    exact sub _ (sp.inSpan_sub fit hx)) hw
def windDownMetas (mktKey : Pubkey) : List TxAccMeta := [⟨mktKey, true⟩]
def windDownIx : ByteArray := ⟨#[IxOp.startWindDown]⟩
/-- A permissionless Op 14 commits the complete market record with only its
status changed, and preserves the rest of the account database. -/
theorem op14_startWindDown_constructive (c : Chain) (pid mktKey : Pubkey) (a : ChainAcct) (ha : c.accts mktKey = some a)
    (ho : a.owner = pid) (hs : a.data.size = Market.size.toNat) (hm : (Market.readBytes a.data).magic = MAGIC_MARKET)
    (active : (Market.readBytes a.data).status = STATUS_ACTIVE)
    (stale : (Market.readBytes a.data).lastOracleSlot.toNat +
      (Market.readBytes a.data).maxStaleness.toNat < c.slot.toNat)
    (bounds : AgaveTxBounds c (windDownMetas mktKey) [] windDownIx) :
    ∃ t, Core.dispatch ACC_MEM_LO (serializeTx c (windDownMetas mktKey) [] windDownIx pid) = .ok () t ∧
      let post := commitTx c (windDownMetas mktKey) [] t
      (∃ a', post.accts mktKey = some a' ∧ a'.owner = pid ∧ a'.data.size = Market.size.toNat ∧
        Market.readBytes a'.data = { Market.readBytes a.data with status := STATUS_WINDDOWN }) ∧
      ∀ key, key ≠ mktKey → post.accts key = c.accts key := by
  let b : TxSlotBundle c (windDownMetas mktKey) [] windDownIx pid 1 :=
    AgaveConstructiveStep.ofBounds bounds (by simp [windDownMetas])
  have wr := ChainLiveness.metaIsWritable_of_getElem (windDownMetas mktKey) (by decide : 0 < 1) rfl
  obtain ⟨ownM, span, ms⟩ := slot_prep b 0 rfl ha ho hs (by decide) hm
  have pre := read_pre (svm_codec Market) b (i := 0) rfl ha ms
  obtain ⟨clk, hclk, hframe, _⟩ := clock_sample b
  have clkRead := (Market.read_eq_of_memStackOr span hframe (by simp)).trans pre.symm
  have le : (Market.readBytes a.data).lastOracleSlot ≤ c.slot := UInt64.le_iff_toNat_le.mpr (by omega)
  have age : (Market.readBytes a.data).maxStaleness < c.slot - (Market.readBytes a.data).lastOracleSlot :=
    UInt64.lt_iff_toNat_lt.mpr (UInt64.toNat_sub_of_le _ _ le ▸ by omega)
  have hRun : Core.SimpleOps.handleStartWindDown ACC_MEM_LO b.sPre =
      .ok () (clk.writeU8 (b.dataPtr 0 + Market.statusOff) STATUS_WINDDOWN) := by
    refine bind_step (bind_step (fwd_unpack1 b _ (by decide) (fun _ _ => rfl)).run
      (bind_step (writable b (i := 0) rfl wr) (bind_step ownM rfl))) <|
      bind_step ((Market.get_status_ok_iff ..).mpr ⟨rfl, rfl⟩) <|
      bind_step (guard (beq_iff_eq.mpr ((congrArg Market.status pre).symm.trans active))) <| bind_step hclk <|
      bind_step (fieldRun Market.lastOracleSlot clkRead) <| bind_step (fieldRun Market.maxStaleness clkRead)
      (bind_step (guard (decide_eq_true (ite_eq_left le ▸ age))) rfl)
  obtain ⟨rdPost, wPost⟩ := Market.read_after_set_status _ STATUS_WINDDOWN clk _ span rfl
  have wrU8 := struct_frame span (by decide) wPost fun _ =>
    in_dirtyData_base (dirty := [0]) (i := (0 : Fin 1)) (by decide) rfl (Nat.le_trans ms (Nat.le_add_right ..))
  obtain ⟨a', found, newOwner, newSize, _, read⟩ := Market.readBytes_commitTx b rfl
    ((hframe.weaken (fun _ h => h.elim)).trans_same wrU8) (rfl : b.nonDup 0 = true) ha (Nat.le_of_eq hs.symm) wr
  exact ⟨_, (route_serialized bounds (by decide)).trans hRun, ⟨a', found, newOwner.trans ho, newSize.trans hs,
    read.trans (rdPost.trans (congrArg (fun M => { M with status := STATUS_WINDDOWN }) clkRead))⟩,
    fun key hne => commitTx_not_writable_eq _ _ _ _ (by simp [windDownMetas, metaIsWritable, hne.symm])⟩
def resolveMetas (dexKey mktKey : Pubkey) : List TxAccMeta := [⟨dexKey, true⟩, ⟨mktKey, true⟩]
def resolveIx : ByteArray := ⟨#[IxOp.resolveMarket]⟩
/-- An empty wind-down market with outstanding positive PnL can resolve in one
transaction. Positive PnL leaves the dust sweep inactive during resolution. -/
theorem op16_resolveMarket_constructive (c : Chain) (pid dexKey mktKey : Pubkey) (d m : ChainAcct)
    (distinct : dexKey ≠ mktKey) (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (do' : d.owner = pid)
    (mo : m.owner = pid) (ds : d.data.size = Dex.size.toNat) (ms : m.data.size = Market.size.toNat)
    (dm : (Dex.readBytes d.data).magic = MAGIC_DEX) (mm : (Market.readBytes m.data).magic = MAGIC_MARKET)
    (linked : (Market.readBytes m.data).dex = dexKey) (wind : (Market.readBytes m.data).status = STATUS_WINDDOWN)
    (ol : (Market.readBytes m.data).oiLong = 0) (os : (Market.readBytes m.data).oiShort = 0)
    (rl : (Market.readBytes m.data).rawBasisLong = 0) (rs : (Market.readBytes m.data).rawBasisShort = 0)
    (flat : (Market.readBytes m.data).activeLegs = 0) (pnl : (Market.readBytes m.data).totalPosPnl ≠ 0)
    (bounds : AgaveTxBounds c (resolveMetas dexKey mktKey) [] resolveIx) :
    ∃ t, Core.dispatch ACC_MEM_LO (serializeTx c (resolveMetas dexKey mktKey) [] resolveIx pid) = .ok () t ∧
      let post := commitTx c (resolveMetas dexKey mktKey) [] t
      ∃ d' m', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧ d'.owner = pid ∧ m'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ Dex.readBytes d'.data = Dex.readBytes d.data ∧
        Market.readBytes m'.data = { Market.readBytes m.data with
          status := STATUS_RESOLVED
          resolvedNum := min (Market.readBytes m.data).realizedPool (Market.readBytes m.data).totalPosPnl
          resolvedDen := (Market.readBytes m.data).totalPosPnl, insFronted := 0 } := by
  let b : TxSlotBundle c (resolveMetas dexKey mktKey) [] resolveIx pid 2 :=
    AgaveConstructiveStep.ofBounds bounds (by simp [resolveMetas, distinct])
  have wk (i : Fin 2) : metaIsWritable (resolveMetas dexKey mktKey) (b.key i) = true :=
    ChainLiveness.metaIsWritable_of_getElem (resolveMetas dexKey mktKey) i.isLt (match i with | ⟨0, _⟩ | ⟨1, _⟩ => rfl)
  obtain ⟨ownD, dspan, dsLe⟩ := slot_prep b 0 rfl hd do' ds (by decide) dm
  obtain ⟨ownM, mspan, msLe⟩ := slot_prep b 1 rfl hm mo ms (by decide) mm
  have preD : Dex.readBytes d.data = Dex.read b.sPre (b.dataPtr 0) := read_pre (svm_codec Dex) b (i := 0) rfl hd dsLe
  have preM : Market.readBytes m.data = Market.read b.sPre (b.dataPtr 1) :=
    read_pre (svm_codec Market) b (i := 1) rfl hm msLe
  let M := Market.readBytes m.data
  let num := if M.realizedPool < M.totalPosPnl then M.realizedPool else M.totalPosPnl
  let s1 := b.sPre.writeU64 (b.dataPtr 1 + Market.resolvedNumOff) num
  let s2 := s1.writeU64 (b.dataPtr 1 + Market.resolvedDenOff) M.totalPosPnl
  let s3 := s2.writeU8 (b.dataPtr 1 + Market.statusOff) STATUS_RESOLVED
  let s4 := s3.writeU64 (b.dataPtr 1 + Market.insFrontedOff) 0
  obtain ⟨rd1, w1⟩ := Market.read_after_set_resolvedNum (b.dataPtr 1) num b.sPre s1 mspan rfl
  obtain ⟨rd2, w2⟩ := Market.read_after_set_resolvedDen (b.dataPtr 1) M.totalPosPnl s1 s2 mspan rfl
  obtain ⟨rd3, w3⟩ := Market.read_after_set_status (b.dataPtr 1) STATUS_RESOLVED s2 s3 mspan rfl
  obtain ⟨rd4, w4⟩ := Market.read_after_set_insFronted (b.dataPtr 1) 0 s3 s4 mspan rfl
  have rM4 : Market.read s4 (b.dataPtr 1) =
      { M with status := STATUS_RESOLVED, resolvedNum := num, resolvedDen := M.totalPosPnl, insFronted := 0 } := by
    rw [rd4, rd3, rd2, rd1, ← preM]
  have pnl4 : s4.readU64 (b.dataPtr 1 + Market.totalPosPnlOff) ≠ 0 :=
    fun h => pnl ((congrArg Market.totalPosPnl rM4).symm.trans h)
  have sub (x : Ptr) : inSpan (b.dataPtr 1) Market.size x → dirtyData b [(1 : Fin 2)] x :=
    in_dirtyData_base (i := (1 : Fin 2)) (by simp) rfl (Nat.le_trans msLe (Nat.le_add_right ..))
  have dirtyF := ((struct_frame mspan (by decide) w1 sub).trans_same (struct_frame mspan (by decide) w2 sub)).trans_same
    ((struct_frame mspan (by decide) w3 sub).trans_same (struct_frame mspan (by decide) w4 sub))
  have hRun : Core.SimpleOps.handleResolveMarket ACC_MEM_LO b.sPre = .ok () s4 := by
    refine bind_step (bind_step (fwd_unpack2 b _ (by decide) (fun _ _ => rfl)).run <|
      bind_step (writable b (i := 0) rfl (wk 0)) (bind_step (writable b (i := 1) rfl (wk 1)) rfl)) <|
      bind_step ownD <| bind_step ownM <| bind_step ((Market.require_dex_ok_iff ..).mpr
        ⟨(congrArg Market.dex preM).symm.trans (linked.trans (b.lift_read_keyPtr (i := 0) rfl).symm), rfl⟩) <|
      bind_step (fieldRun Market.status preM.symm) <| bind_step (guard (beq_iff_eq.mpr wind)) <|
      bind_step (fieldRun Market.oiLong preM.symm) <| bind_step (fieldRun Market.oiShort preM.symm) <|
      bind_step (fieldRun Market.rawBasisLong preM.symm) <| bind_step (fieldRun Market.rawBasisShort preM.symm) <|
      bind_step (fieldRun Market.activeLegs preM.symm) <| bind_step (guard (by simp [ol, os, rl, rs, flat])) <|
      bind_step (fieldRun Market.realizedPool preM.symm) <| bind_step (fieldRun Market.totalPosPnl preM.symm) <|
      bind_step rfl <| bind_step rfl <| bind_step rfl <| bind_step rfl <|
      bind_step ((Market.get_totalPosPnl_ok_iff ..).mpr ⟨rfl, rfl⟩)
        (ite_eq_right (fun h => pnl4 (beq_iff_eq.mp h)) ▸ rfl)
  obtain ⟨d', hd', dOwn, dSz, _, dRead⟩ :=
    Dex.readBytes_commitTx b rfl dirtyF (rfl : b.nonDup 0 = true) hd (Nat.le_of_eq ds.symm) (wk 0)
  obtain ⟨m', hm', mOwn, mSz, _, mRead⟩ :=
    Market.readBytes_commitTx b rfl dirtyF (rfl : b.nonDup 1 = true) hm (Nat.le_of_eq ms.symm) (wk 1)
  have dUnch := Dex.read_eq_of_memStackOr dspan dirtyF (Avoids.clean_slot
    (slot_data_span (i := (0 : Fin 2)) rfl (Nat.le_trans dsLe (Nat.le_add_right ..))) rfl (by decide))
  have numMin : num = min M.realizedPool M.totalPosPnl := by grind [UInt64.min_def]
  exact ⟨s4, (route_serialized bounds (by decide)).trans hRun, d', m', hd', hm', dOwn.trans do', mOwn.trans mo,
    slot_acct b (i := 0) hd ▸ dSz, slot_acct b (i := 1) hm ▸ mSz,
    dRead.trans (dUnch.trans preD.symm), mRead.trans (rM4 ▸ numMin ▸ rfl)⟩
theorem ceil_sat_run {a b d : UInt64} {s : SvmState} (den : d ≠ 0) (room : MathSpecs.StackRoom s 8) :
    ∃ q t, Core.Kernels.mulDiv64CeilSat a b d s = .ok q t ∧
      q.toNat = min (2 ^ 64 - 1) ((a.toNat * b.toNat + d.toNat - 1) / d.toNat) ∧ MemStackOr s t (fun _ => False) := by
  have execution : ∃ q t, Core.Kernels.mulDiv64CeilSat a b d s = .ok q t := by
    unfold Core.Kernels.mulDiv64CeilSat
    by_cases h : d ≤ Core.Kernels.mulHi64 a b
    · exact ⟨0xFFFFFFFFFFFFFFFF, s, ite_eq_left h ▸ rfl⟩
    · rw [ite_eq_right h]
      obtain ⟨q, t, run, _⟩ := MathSpecs.mulDiv64_succeeds_full a b d s den (Core.Kernels.Specs.mulHi_lt
        (UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_not_ge fun le => h (UInt64.le_iff_toNat_le.mpr le)))) room
      have tail : ∃ out, (if (q == 0xFFFFFFFFFFFFFFFF) = true then pure (0xFFFFFFFFFFFFFFFF : UInt64)
          else if (a ||| b) ≤ 0xFFFFFFFF then if ((a * b) % d == 0) = true then pure q else pure (q + 1)
          else if (q * d == a * b) = true then pure q else pure (q + 1) : SolanaM UInt64) t = .ok out t := by
        repeat (first | exact ⟨_, rfl⟩ | split)
      exact tail.imp fun out hOut => ⟨t, bind_step run hOut⟩
  obtain ⟨q, t, run⟩ := execution
  obtain ⟨v, st⟩ := Core.Kernels.Specs.mulDiv64CeilSat_spec
    (Nat.pos_of_ne_zero fun h => den (UInt64.toNat_inj.mp h)) room run
  exact ⟨q, t, run, v, st.2.1⟩
theorem find_leg {s : SvmState} {base mid target start : UInt64} (targetLt : target.toNat < 8)
    (startLe : start.toNat ≤ target.toNat) (matchTarget : Core.Kernels.Specs.LegMatch s base mid target)
    (skip : ∀ j : UInt64, start.toNat ≤ j.toNat → j.toNat < target.toNat →
      ¬ Core.Kernels.Specs.LegMatch s base mid j) : Core.Kernels.findLegLoop base mid start s = .ok target s := by
  induction start using Core.Kernels.findLegLoop.induct base with
  | case1 x h => exact absurd (show (8 : Nat) ≤ x.toNat from UInt64.le_iff_toNat_le.mp h) (by omega)
  | case2 x h ih =>
    rw [Core.Kernels.findLegLoop, dite_eq_right h]
    refine bind_step ((Leg.get_active_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
    by_cases hx : x = target
    · subst hx
      rw [ite_eq_left (bne_iff_ne.mpr matchTarget.1)]
      exact bind_step ((Leg.get_marketId_ok_iff ..).mpr ⟨rfl, rfl⟩) (ite_eq_left (beq_iff_eq.mpr matchTarget.2) ▸ rfl)
    have lt : x.toNat < target.toNat := Nat.lt_of_le_of_ne startLe fun e => hx (UInt64.toNat_inj.mp e)
    have add : (x + 1).toNat = x.toNat + 1 := u64_add_toNat_noWrap (show x.toNat + 1 < 2 ^ 64 by omega)
    have next := ih (by omega) fun j lo hi => skip j (by omega) hi
    split
    · refine bind_step ((Leg.get_marketId_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
      rw [ite_eq_right fun e => skip x (Nat.le_refl _) lt ⟨bne_iff_ne.mp ‹_›, beq_iff_eq.mp e⟩]
      exact next
    · exact next
theorem find_leg_from_slots {s : SvmState} {p mid idx : UInt64} {data : ByteArray} (idxLt : idx.toNat < 8)
    (read : ∀ j : UInt64, j.toNat < 8 → portfolioLayout.readSlot s p j = portfolioLayout.readSlotBytes data j.toNat)
    (first : ∀ j < idx.toNat, let l := portfolioLayout.readSlotBytes data j
      l.active = 0 ∨ l.marketId ≠ mid)
    (target : let l := portfolioLayout.readSlotBytes data idx.toNat
      l.active ≠ 0 ∧ l.marketId = mid) : Core.Kernels.findLegLoop p mid 0 s = .ok idx s :=
  find_leg idxLt (Nat.zero_le _)
    (by change (portfolioLayout.readSlot s p idx).active ≠ 0 ∧ (portfolioLayout.readSlot s p idx).marketId = mid
        rwa [read idx idxLt])
    fun j _ hj hit => (first j.toNat hj).elim (fun e => hit.1 ((congrArg Leg.active (read j (by omega))).trans e))
      fun o => o ((congrArg Leg.marketId (read j (by omega))).symm.trans hit.2)
theorem leg_read_of_frame {s t : SvmState} {f idx : Ptr} (span : SpanValid f portfolioLayout.totalSize)
    (hi : idx.toNat < 8) (frame : MemStackOr s t (fun _ => False)) :
    portfolioLayout.readSlot t f idx = portfolioLayout.readSlot s f idx :=
  Leg.read_eq_of_memStackOr (portfolioLayout.slot_spanValid (portfolioLayout.frame_of_spanValid span) hi)
    frame (by simp)
def probeMetas (dexKey mktKey pflKey : Pubkey) : List TxAccMeta := [⟨dexKey, true⟩, ⟨mktKey, true⟩, ⟨pflKey, true⟩]
def probeIx : ByteArray := ⟨#[IxOp.refreshLeg, 2]⟩
theorem dexMarketPortfolio_unpack {c : Chain} {metas : List TxAccMeta} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c metas [] ix pid 3) (ndD : b.nonDup 0 = true) (ndM : b.nonDup 1 = true)
    (ndF : b.nonDup 2 = true) : Core.TradeAndLiqOps.DexMarketPortfolioAccs.unpack ACC_MEM_LO b.sPre =
      .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2,
        (⟨afterAccsPtr ACC_MEM_LO b.specs + 8, UInt64.ofNat ix.size⟩ : LeanSVM.ByteSlice), b.progIdPtr) b.sPre :=
  bind_step (fwd_unpack3 b _ (by decide) fun j _ => match j with
    | ⟨0, _⟩ => ndD | ⟨1, _⟩ => ndM | ⟨2, _⟩ => ndF | ⟨k + 3, hj⟩ => absurd hj (by omega)).run rfl
end Percolator.Verify.AbstractWindDownAndLiveness
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWindDownAndLiveness."
