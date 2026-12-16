import Percolator.Verify.AbstractVaultOpenFresh
import LeanSVM.Verify.Hygiene
import Percolator.Verify.AbstractCoreCpiCollateral
/-! # Open-Portfolio Core Op 7 Execution & Positional Trail Resolution (Issues #114, #115, #171) -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractVaultOpenCore
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe
  getClockSlot
open LeanSVM.Verify TxBuilderAuto TxForward WireAuto TxCommitFrame FrameAuto ConstructiveChainAuto
open LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator.Verify.AbstractWindDownAndLiveness Percolator.Verify.AbstractWindDownTrace
open Percolator.Verify.TypedOutageExit Percolator.TypedAccounts Percolator.Core.Kernels.Specs
open LeanSVM.Verify.DispatchFrameTactic Percolator.Verify.AbstractWithdrawOpenMultiLeg
open Percolator.Verify.AbstractCoreCpiDischarge Percolator.Verify.AbstractVaultWithdrawFull Percolator
open LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiCommitted LeanSVM.Verify.SplTransport
open Percolator.Verify.AbstractVaultOpenMargin Percolator.Verify.AbstractVaultOpenFresh

/-- Compiled Op 7 with open legs and real SPL payment, deriving the freshness loop from account data. -/
theorem core_withdraw_open_exists {s : SvmState} {input : Ptr}
    {dex pfl owner destTok mint vaultPda tokProg : AccountView}
    {start count : UInt64} {ix : LeanSVM.ByteSlice} {progId : Ptr} {amount : UInt64}
    (h : CoreCollateralHyps s input dex pfl owner destTok mint vaultPda tokProg start count ix progId amount)
    (mkts : List AccountView)
    (fresh : OpenPortfolioFresh pfl.dataPtr progId start count s.slot mkts s)
    (room : StackRoom s 1024) :
    ∃ t, Core.VaultOps.handleWithdrawCollateral input s = .ok () t ∧
      t.readU64 (pfl.dataPtr + PflOff.capital) = s.readU64 (pfl.dataPtr + PflOff.capital) - amount ∧
      t.readU64 (dex.dataPtr + DexOff.totalCapital) = s.readU64 (dex.dataPtr + DexOff.totalCapital) - amount ∧
      t.readU64 (dex.dataPtr + DexOff.vaultBalance) = s.readU64 (dex.dataPtr + DexOff.vaultBalance) - amount ∧
      splBalance t vaultPda = splBalance s vaultPda - amount ∧
      splBalance t destTok = splBalance s destTok + amount ∧
      MemStackOr s t (fun x => inSpan (pfl.dataPtr + PflOff.capital) 8 x ∨
        inSpan (dex.dataPtr + DexOff.totalCapital) 8 x ∨
        inSpan (dex.dataPtr + DexOff.vaultBalance) 8 x ∨ transferBalanceWrites vaultPda destTok x) ∧
      (s.cpiBaselineMem.isSome = true → t.cpiBaselineMem = some t.mem) := by
  apply core_handleWithdrawCollateral_exists h
  intro t frame slot stackEq c0 _ c16 c24 c32
  have roomT : StackRoom t 832 := by
    have h1 := room.1
    have h2 := room.2
    change 1024 ≤ s.stackSp.toNat at h1
    have sub : (s.stackSp - 80).toNat = s.stackSp.toNat - 80 := u64_sub_toNat_noWrap (by
      change 80 ≤ s.stackSp.toNat
      omega)
    exact ⟨by
      change 832 ≤ t.stackSp.toNat
      rw [stackEq, sub]
      omega, by
      rw [stackEq, sub]
      omega⟩
  have ctxNe : t.stackSp ≠ 0 := fun eq => by
    have := roomT.1
    rw [eq] at this
    contradiction
  have ctxHi : t.stackSp.toNat + 40 < 2 ^ 64 := by
    have := roomT.2
    have : STACK_MEM_HI.toNat + 40 < 2 ^ 64 := by decide
    omega
  have c24' : t.readU64 (t.stackSp + 24) = start := by simpa only [fresh.nonempty, ↓reduceIte] using c24
  obtain ⟨u, run, step, cfg⟩ := freshLoop_multi fresh.nonempty c0 c16 c24' c32 ctxNe rfl ctxHi roomT
    fresh.legs (fun v high => by
      have ft := frame.trans_same (fun x hx => high x (by
        unfold stackOrRegion at hx
        omega))
      have f := fresh.frame ft
      exact liveTrailFacts_of_openLegFacts f.cursors f.countEq f.nondup f.keys f.fresh)
  simp only [CpiEnv, Prod.mk.injEq] at cfg
  rcases cfg with ⟨eqH, eqP, eqT, eqS, eqB, eqL, eqBS⟩
  exact ⟨u, run, step.to_memStackOr roomT.2, eqH, eqT, eqP, eqS, eqB, eqBS, eqL,
    step.stack.room_after (roomT.mono (by omega))⟩

/-- Core's writes preserve the IM and locked-MM words, so a precomputed 5×IM reserve
    becomes the vault exit gate after the exact collateral debit. -/
theorem fiveImGateWords_of_core_op7_frame {s t : SvmState} {input : Ptr}
    {dex pfl owner destTok mint vaultPda tokProg : AccountView}
    {start count : UInt64} {ix : LeanSVM.ByteSlice} {progId : Ptr} {amount : UInt64}
    (h : CoreCollateralHyps s input dex pfl owner destTok mint vaultPda tokProg start count ix progId amount)
    (cap : t.readU64 (pfl.dataPtr + PflOff.capital) = s.readU64 (pfl.dataPtr + PflOff.capital) - amount)
    (frame : MemStackOr s t (fun x => inSpan (pfl.dataPtr + PflOff.capital) 8 x ∨
      inSpan (dex.dataPtr + DexOff.totalCapital) 8 x ∨
      inSpan (dex.dataPtr + DexOff.vaultBalance) 8 x ∨ transferBalanceWrites vaultPda destTok x))
    (five : 5 * (s.readU64 (pfl.dataPtr + PflOff.totalIm)).toNat ≤
      (s.readU64 (pfl.dataPtr + PflOff.capital)).toNat - amount.toNat +
        (s.readU64 (pfl.dataPtr + PflOff.totalLockedMm)).toNat) :
    FiveImGateWords t.readU64 pfl.dataPtr := by
  have ps := h.pflSpan
  have ds := h.spl.dexSpan
  have vs := h.spl.vaultSpan
  have ts := h.spl.destSpan
  change inAccMem pfl 1064 at ps
  have dPtr (v : AccountView) {k : Nat} (hv : inAccMem v k) (hk : 88 ≤ k := by decide) :
      v.dataPtr.toNat = v.toNat + 88 :=
    dataPtr_toNat_of_lt (by
      have := hv.2
      omega)
  have pDat := dPtr pfl ps
  have dDat := dPtr dex ds
  have vDat := dPtr vaultPda vs
  have tDat := dPtr destTok ts
  have dp : spansDisjoint dex 224 pfl 1064 := h.disjDP
  have pv : spansDisjoint pfl 1064 vaultPda 253 := h.disjPV
  have pd : spansDisjoint pfl 1064 destTok 253 := h.disjPD
  have kept (off : UInt64) (ho : off = PflOff.totalIm ∨ off = PflOff.totalLockedMm) :
      t.readU64 (pfl.dataPtr + off) = s.readU64 (pfl.dataPtr + off) := by
    have offSpan : off.toNat + 8 ≤ 976 ∧ (off.toNat + 8 ≤ 88 ∨ 96 ≤ off.toNat) := by
      rcases ho with rfl | rfl
      · decide
      · decide
    have hOff : (pfl.dataPtr + off).toNat = pfl.toNat + 88 + off.toNat := by
      have := ps.2
      have : PflOff.size.toNat = 976 := rfl
      rw [u64_add_toNat_noWrap (by omega), pDat]
    have : PflOff.size.toNat = 976 := rfl
    apply memEqOutside_readU64 frame (by
      have := ps.2
      omega)
    intro x hx hor
    rcases hor with hlt | hw
    · have := ps.1
      unfold inSpan at hx
      omega
    · unfold inAccMem at ps ds vs ts
      simp only [inSpan, transferBalanceWrites, PflOff.capital, DexOff.totalCapital, DexOff.vaultBalance,
        PortfolioHeader.capitalOff, Dex.totalCapitalOff, Dex.vaultBalanceOff] at hx hw
      simp only [UInt64.toNat_add, UInt64.reduceToNat, pDat, dDat, vDat, tDat, hOff] at hx hw dp pv pd
      svm_disjoint_ptrs
  unfold FiveImGateWords
  rw [kept _ (Or.inl rfl), kept _ (Or.inr rfl), cap,
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h.capGe)]
  exact ⟨five, h.noOvTot⟩

/-- Open Core withdrawal with exact SPL debit/credit and the explicit vault 5×IM exit gate. -/
theorem core_withdraw_open5x_exists {s : SvmState} {input : Ptr}
    {dex pfl owner destTok mint vaultPda tokProg : AccountView}
    {start count : UInt64} {ix : LeanSVM.ByteSlice} {progId : Ptr} {amount : UInt64}
    (h : CoreCollateralHyps s input dex pfl owner destTok mint vaultPda tokProg start count ix progId amount)
    (mkts : List AccountView)
    (fresh : OpenPortfolioFresh pfl.dataPtr progId start count s.slot mkts s)
    (room : StackRoom s 1024)
    (five : 5 * (s.readU64 (pfl.dataPtr + PflOff.totalIm)).toNat ≤
      (s.readU64 (pfl.dataPtr + PflOff.capital)).toNat - amount.toNat +
        (s.readU64 (pfl.dataPtr + PflOff.totalLockedMm)).toNat) :
    ∃ t, Core.VaultOps.handleWithdrawCollateral input s = .ok () t ∧
      splBalance t vaultPda = splBalance s vaultPda - amount ∧
      splBalance t destTok = splBalance s destTok + amount ∧
      FiveImGateWords t.readU64 pfl.dataPtr ∧
      (s.cpiBaselineMem.isSome = true → t.cpiBaselineMem = some t.mem) := by
  obtain ⟨t, run, cap, _, _, debit, credit, frame, base⟩ := core_withdraw_open_exists h mkts fresh room
  exact ⟨t, run, debit, credit, fiveImGateWords_of_core_op7_frame h cap frame five, base⟩

/-- Lift `Core.VaultOps.handleWithdrawCollateral` to `Core.dispatch` for opcode 7. -/
theorem core_dispatch_op7 {s t : SvmState} {input : Ptr} {n : UInt64} {acc0 : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, acc0, ix, progId) s)
    (len : 1 ≤ ix.len.toNat) (op : s.readU8 ix.ptr = IxOp.withdrawCollateral)
    (run : Core.VaultOps.handleWithdrawCollateral input s = .ok () t) :
    Core.dispatch input s = .ok () t := by
  have route : TypedChainComposition.route IxOp.withdrawCollateral input =
      Core.VaultOps.handleWithdrawCollateral input := by
    unfold TypedChainComposition.route
    repeat (rw [ite_eq_right (by decide)])
    simp only [beq_self_eq_true, ↓reduceIte]
  rw [TypedChainComposition.dispatch_eq_route parsed len, op, route]
  exact run

/-- Dispatch opcode 7 runs the same open-portfolio withdrawal and preserves the 5×IM gate. -/
theorem core_dispatch_withdraw_open5x_exists {s : SvmState} {input : Ptr}
    {n : UInt64} {acc0 dex pfl owner destTok mint vaultPda tokProg : AccountView}
    {start count : UInt64} {ix : LeanSVM.ByteSlice} {progId : Ptr} {amount : UInt64}
    (parsed : Input.parseIxOnly input s = .ok (n, acc0, ix, progId) s)
    (op : s.readU8 ix.ptr = IxOp.withdrawCollateral)
    (h : CoreCollateralHyps s input dex pfl owner destTok mint vaultPda tokProg start count ix progId amount)
    (mkts : List AccountView)
    (fresh : OpenPortfolioFresh pfl.dataPtr progId start count s.slot mkts s)
    (room : StackRoom s 1024)
    (five : 5 * (s.readU64 (pfl.dataPtr + PflOff.totalIm)).toNat ≤
      (s.readU64 (pfl.dataPtr + PflOff.capital)).toNat - amount.toNat +
        (s.readU64 (pfl.dataPtr + PflOff.totalLockedMm)).toNat) :
    ∃ t, Core.dispatch input s = .ok () t ∧
      splBalance t vaultPda = splBalance s vaultPda - amount ∧
      splBalance t destTok = splBalance s destTok + amount ∧
      FiveImGateWords t.readU64 pfl.dataPtr ∧
      (s.cpiBaselineMem.isSome = true → t.cpiBaselineMem = some t.mem) := by
  have len : 1 ≤ ix.len.toNat := by
    have := UInt64.le_iff_toNat_le.mp h.ixLen
    have : (9 : UInt64).toNat = 9 := rfl
    omega
  obtain ⟨t, run, rest⟩ := core_withdraw_open5x_exists h mkts fresh room five
  exact ⟨t, core_dispatch_op7 parsed len op run, rest⟩

private theorem trail_key_above {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) {a : AccountView} (wa : AccWindow a) :
    memReadPubkey u.mem (AccountView.keyPtr a) = accKey s a := by
  have : ABI.accKeyOffset.toNat = 8 := rfl
  have hw := wa.1
  have hnw := wa.2
  have hk : (a + ABI.accKeyOffset).toNat = a.toNat + 8 := u64_add_toNat_noWrap (by omega)
  unfold AccountView.keyPtr
  rw [memReadPubkey_eq_readPubkey u]
  exact readPubkey_eq_of_memEqRange (by omega) fun x hx => wire.above x (by
    unfold inSpan at hx
    omega)

/-- Positional CPI resolution for arbitrary account lists whose metas and infos have the same order. -/
theorem trail_resolve_positional {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (wins : ∀ a ∈ views, AccWindow a)
    (order : entries.map (·.1) = views) (unique : (views.map (accKey s)).Nodup) :
    let inv := call.inv u
    resolveCpiInfos u.mem inv = some inv.infos ∧
    cpiCalleeAccSpecs u.mem inv = inv.infos.map (cpiCalleeAccSpec u.mem inv) ∧
    (inv.infos.map (cpiInfoKey u.mem)).Nodup ∧ inv.infos.length = views.length := by
  intro inv
  have infoKeys : ∀ (vs : List AccountView) (p : Ptr), (∀ a ∈ vs, AccWindow a) →
      (expectedCpiInfosList s p vs).map (cpiInfoKey u.mem) = vs.map (accKey s) := by
    intro vs
    induction vs with
    | nil => exact fun _ _ => rfl
    | cons a rest ih =>
      intro p windows
      simp only [expectedCpiInfosList, List.map_cons]
      rw [show cpiInfoKey u.mem (expectedCpiInfo s p a) = accKey s a from trail_key_above wire hi (windows a (by simp)),
        ih (p + 56) (fun a ha => windows a (List.mem_cons_of_mem _ ha))]
  have metaKeys : ∀ es : List MetaEntry, (∀ e ∈ es, AccWindow e.1) →
      (expectedCpiMetasList es).map (cpiMetaKey u.mem) = (es.map (·.1)).map (accKey s) := by
    intro es
    induction es with
    | nil => exact fun _ => rfl
    | cons e rest ih =>
      intro windows
      rcases e with ⟨a, w, sg⟩
      simp only [expectedCpiMetasList, List.map_cons]
      rw [show cpiMetaKey u.mem (expectedCpiMeta a w sg) = accKey s a from
          trail_key_above wire hi (windows (a, w, sg) (by simp)),
        ih (fun e he => windows e (List.mem_cons_of_mem _ he))]
  have mapI : inv.infos.map (cpiInfoKey u.mem) = views.map (accKey s) := wire.infos ▸ infoKeys views call.infosPtr wins
  have nd : (inv.infos.map (cpiInfoKey u.mem)).Nodup := mapI ▸ unique
  have mapM : (decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat).map (cpiMetaKey u.mem) =
      inv.infos.map (cpiInfoKey u.mem) := by
    rw [wire.metas, mapI, metaKeys entries (fun e he => wins e.1 (order ▸ List.mem_map_of_mem he)), order]
  have resolve : resolveCpiInfos u.mem inv = some inv.infos := by
    unfold resolveCpiInfos
    rw [mapM]
    exact cpi_resolveKeys_positional_of_nodup (cpiInfoKey u.mem) inv.infos nd
  have specs : cpiCalleeAccSpecs u.mem inv = inv.infos.map (cpiCalleeAccSpec u.mem inv) := by
    unfold cpiCalleeAccSpecs
    rw [resolve]
    exact cpiCalleeAccSpecsOf_eq_map_of_nodup u.mem inv inv.infos nd
  exact ⟨resolve, specs, nd, by simpa only [List.length_map] using congrArg List.length mapI⟩

end Percolator.Verify.AbstractVaultOpenCore

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultOpenCore."
