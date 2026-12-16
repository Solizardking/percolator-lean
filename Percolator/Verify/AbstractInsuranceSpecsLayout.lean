import Percolator.Verify.AbstractInsuranceSpecsModel
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs LeanSVM.Input
open Percolator Percolator.InsuranceModule
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem_sub)
set_option autoImplicit false
namespace Percolator.Verify.AbstractInsuranceSpecs
open Kit
structure InsDepositLayoutOk (s : SvmState) (pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg :
    AccountView) : Prop extends LiquidityLayout s pool receipt dex mkt percProg [dex, mkt, owner, srcTok, mint,
    vaultPda, tokProg] [dex, mkt, owner, srcTok, mint, vaultPda, tokProg] where
  /-- A deposit always runs the Core CPI, which passes the market as writable, and Agave rejects a CPI that
      escalates it. On a serialized transaction this is `metaIsWritable` of the market's meta. -/
  mktCallerWritable : SplTokenSpecs.accCallerWritable s mkt = true
structure InsWithdrawLayoutOk (s : SvmState) (pool receipt owner dex mkt destTok mint vaultPda tokProg percProg :
    AccountView) : Prop extends LiquidityLayout s pool receipt dex mkt percProg [dex, mkt, destTok, mint, vaultPda,
    tokProg] [dex, mkt, pool, destTok, mint, vaultPda, tokProg] where
  poolNotCoreOwned : accOwner s pool ≠ accKey s percProg
end Percolator.Verify.AbstractInsuranceSpecs
namespace Percolator.Verify.TypedModuleMathAndIns
open AbstractInsuranceSpecs
structure InsLiquidityAccounts where
  (count : UInt64) (pool receipt owner dex market token mint vault tokenProgram core : AccountView)
  (ix : LeanSVM.ByteSlice) (program : Ptr)
def InsLiquidityAccounts.Parsed (a : InsLiquidityAccounts) (input : Ptr) (s : SvmState) : Prop :=
  parseIxOnly input s = .ok (a.count, a.pool, a.ix, a.program) s ∧ 10 ≤ a.count.toNat ∧ 9 ≤ a.ix.len.toNat ∧
  AccountView.nextCursor a.pool s = .ok a.receipt s ∧ AccountView.nextCursor a.receipt s = .ok a.owner s ∧
  AccountView.nextCursor a.owner s = .ok a.dex s ∧ AccountView.nextCursor a.dex s = .ok a.market s ∧
  AccountView.nextCursor a.market s = .ok a.token s ∧ AccountView.nextCursor a.token s = .ok a.mint s ∧
  AccountView.nextCursor a.mint s = .ok a.vault s ∧ AccountView.nextCursor a.vault s = .ok a.tokenProgram s ∧
  AccountView.nextCursor a.tokenProgram s = .ok a.core s
theorem InsLiquidityAccounts.Parsed.unique {a b : InsLiquidityAccounts} {input : Ptr} {s : SvmState}
    (ha : a.Parsed input s) (hb : b.Parsed input s) : a = b := by
  cases a
  cases b
  obtain ⟨hp, -, -, c⟩ := ha
  obtain ⟨hp', -, -, c'⟩ := hb
  grind only [SvmStep.ok.injEq]

def InsLiquidityAccounts.DepositPost (a : InsLiquidityAccounts) (s s' : SvmState) : Prop :=
  let p := a.pool.dataPtr
  let r := a.receipt.dataPtr
  let m := a.market.dataPtr
  let amount := (s.readU64 (a.ix.ptr + 1)).toNat
  let cash := (s.readU64 (m + MktOff.insurance)).toNat
  let fronted := (s.readU64 (m + MktOff.insFronted)).toNat
  let total := (s.readU64 (p + InsPoolOff.totalShares)).toNat
  let prior := if s.readU32 (r + InsRecOff.magic) = 0 then 0 else (s.readU64 (r + InsRecOff.shares)).toNat
  let minted := insDepositMintNat total (cash + fronted) amount
  0 < minted ∧ (s'.readU64 (r + InsRecOff.shares)).toNat = prior + minted ∧
  (s'.readU64 (p + InsPoolOff.totalShares)).toNat = (if total = 0 then cash + fronted + amount else total + minted) ∧
  (s'.readU64 (m + MktOff.insurance)).toNat = cash + amount ∧ (s'.readU64 (m + MktOff.insFronted)).toNat = fronted
def InsDepositSpec (input : Ptr) (s s' : SvmState) : Prop :=
  ∃ a : InsLiquidityAccounts, a.Parsed input s ∧
    (InsDepositLayoutOk s a.pool a.receipt a.owner a.dex a.market a.token a.mint a.vault a.tokenProgram a.core →
      s.linkedCalleeProgs = [] →
      CoreInsDepositCpiContract (accKey s a.core) s.cpiHandler → a.DepositPost s s')
end Percolator.Verify.TypedModuleMathAndIns
namespace Percolator.Verify.AbstractInsuranceSpecs
open Kit
set_option hygiene false in
scoped macro "insAccounts% " tok:ident ", " body:term : term =>
  `(∃ (n : UInt64) (pool receipt owner dex mkt $tok:ident mint vaultPda tokProg percProg : AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr), $body)
set_option hygiene false in
scoped macro "cursorChain% " tok:ident ", " rest:term : term =>
  `(AccountView.nextCursor pool s = .ok receipt s ∧ AccountView.nextCursor receipt s = .ok owner s ∧
    AccountView.nextCursor owner s = .ok dex s ∧ AccountView.nextCursor dex s = .ok mkt s ∧
    AccountView.nextCursor mkt s = .ok $tok s ∧ AccountView.nextCursor $tok s = .ok mint s ∧
    AccountView.nextCursor mint s = .ok vaultPda s ∧ AccountView.nextCursor vaultPda s = .ok tokProg s ∧
    AccountView.nextCursor tokProg s = .ok percProg s ∧ $rest)
set_option hygiene false in
scoped macro "poolChecks% " rest:term : term =>
  `(s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧ accOwner s pool = readPubkey s progId ∧
    s.readU32 (AccountView.dataPtr pool + InsPoolOff.magic) = MAGIC_INS_POOL ∧
    accKey s percProg = readPubkey s (AccountView.dataPtr pool + InsPoolOff.percolatorProg) ∧
    accKey s mkt = readPubkey s (AccountView.dataPtr pool + InsPoolOff.market) ∧ $rest)
theorem LiquidityLayout.spans {s pool rec dex mkt perc ps rs}
    (hL : LiquidityLayout s pool rec dex mkt perc ps rs) :
    SpanValid (AccountView.dataPtr pool) InsPoolOff.size ∧ SpanValid (AccountView.dataPtr rec) InsRecOff.size ∧
      SpanValid (AccountView.dataPtr mkt) MktOff.size :=
  ⟨inAccMem_sub hL.poolMem (by decide), inAccMem_sub hL.recMem (by decide), inAccMem_sub hL.mktMem (by decide)⟩
def Kit.CoreAccountTable (s : SvmState) (p : Ptr) (dex mkt auth token mint vault program : AccountView) :=
  s.readU64 (p + 0) = dex ∧ s.readU64 (p + 8) = mkt ∧ s.readU64 (p + 16) = auth ∧ s.readU64 (p + 24) = token ∧
  s.readU64 (p + 32) = mint ∧ s.readU64 (p + 40) = vault ∧ s.readU64 (p + 48) = program
theorem peel_accs7_alloc {β : Type} {a0 a1 a2 a3 a4 a5 a6 : AccountView} {f : Ptr → SolanaM β}
    {r : β} {s s' : SvmState} (hSpLo : 56 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (stackAlloc 56 >>= fun accs7 => storeU64 accs7 0 a0 >>= fun _ => storeU64 accs7 8 a1 >>= fun _ =>
      storeU64 accs7 16 a2 >>= fun _ => storeU64 accs7 24 a3 >>= fun _ => storeU64 accs7 32 a4 >>= fun _ =>
      storeU64 accs7 40 a5 >>= fun _ => storeU64 accs7 48 a6 >>= fun _ => f accs7) s = .ok r s') :
    ∃ (accs7 : Ptr) (s1 : SvmState), s1.stackSp.toNat = s.stackSp.toNat - 56 ∧ CfgEq s s1 ∧
      memEqOutside s1.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) ∧
      CoreAccountTable s1 accs7 a0 a1 a2 a3 a4 a5 a6 ∧ f accs7 s1 = .ok r s' := by
  svm_symexec h 8
  have regs : s₈.stackSp = accs7 ∧ CfgEq s s₈ := by
    subst hs₈ hs₇ hs₆ hs₅ hs₄ hs₃ hs₂ hs₁
    exact ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨accs7, s₈, regs.1 ▸ (by omega), regs.2, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, h⟩
  all_goals svm_frame_close
theorem Kit.disjointSlotHeader {s : SvmState} {a q w : UInt64} (h : accSlotDisjointFrom s a q w.toNat) :
    SpanValid a 88 ∧ spansDisjoint a 88 q w := by
  obtain ⟨h1, -, h3, h4⟩ := h
  simp only [SpanValid, spansDisjoint, UInt64.reduceToNat] at *
  exact ⟨⟨h1, by omega⟩, by omega⟩
private theorem accSlotDisjointFrom.subrange {s : SvmState} {a p q : Ptr} {w n : Nat}
    (h : accSlotDisjointFrom s a p w) (lo : p.toNat ≤ q.toNat) (hi : q.toNat + n ≤ p.toNat + w) :
    accSlotDisjointFrom s a q n :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.imp (fun l => Nat.le_trans l lo) (fun r => Nat.le_trans hi r)⟩
private theorem accSlotDisjointFrom.field {s : SvmState} {a p off : Ptr} {w : Nat}
    (h : accSlotDisjointFrom s a p w) (valid : inAccMem p w) (fit : off.toNat + 8 ≤ w) :
    accSlotDisjointFrom s a (p + off) 8 :=
  have := valid.2
  have := u64_add_toNat_noWrap (a := p) (b := off) (by omega)
  h.subrange (by omega) (by omega)
def Kit.coreMetas (dex mkt auth token mint vault program : AccountView) : List CpiInvokeAuto.MetaEntry :=
  [(dex, 1, 0), (mkt, 1, 0), (auth, 0, 1), (token, 1, 0), (mint, 0, 0), (vault, 1, 0), (program, 0, 0)]
def Kit.writeCoreCall (buf : Ptr) (pp a0 a1 a2 a3 a4 a5 a6 : AccountView) (op : UInt8) (amt : UInt64) :
    SolanaM Unit :=
  storeU8 (buf + 544) 0 op >>= fun _ => storeU64 (buf + 544) 1 amt >>= fun _ =>
  writeMetasList (buf + 40) (coreMetas a0 a1 a2 a3 a4 a5 a6) >>= fun _ =>
  writeInfosList (buf + 152) [a0, a1, a2, a3, a4, a5, a6] >>= fun _ =>
  CPI.writeInstruction buf pp.keyPtr (buf + 40) 7 (buf + 544) 9
theorem Kit.writeCoreCall_linked {buf : Ptr} {pp a0 a1 a2 a3 a4 a5 a6 : AccountView} {op : UInt8}
    {amt : UInt64} {s u : SvmState} (h : writeCoreCall buf pp a0 a1 a2 a3 a4 a5 a6 op amt s = .ok () u) :
    u.linkedCalleeProgs = s.linkedCalleeProgs := by
  simp only [writeCoreCall, bind_ok_iff] at h
  obtain ⟨⟨⟩, s1, h1, ⟨⟩, s2, h2, ⟨⟩, s3, h3, ⟨⟩, s4, h4, h5⟩ := h
  exact ((CpiStaging.CfgKept.writeInstruction h5).trans <| (CpiStaging.CfgKept.writeInfosList _ _ h4).trans <|
    (CpiStaging.CfgKept.writeMetasList _ _ h3).trans <| (CpiStaging.CfgKept.storeU64 h2).trans <| .storeU8 h1).2.2
def Kit.CashChange.effects (change : CashChange) (s pre post : SvmState)
    (pool receipt market : AccountView) (off amount : UInt64) : Prop :=
  let cash := s.readU64 (market.dataPtr + off)
  change.allowed cash amount ∧ post.readU64 (market.dataPtr + off) = change.update cash amount ∧
    post.readU64 (market.dataPtr + MktOff.insFronted) = s.readU64 (market.dataPtr + MktOff.insFronted) ∧
    post.readU8 (market.dataPtr + MktOff.status) = s.readU8 (market.dataPtr + MktOff.status) ∧
    post.readU64 (pool.dataPtr + InsPoolOff.totalShares) = pre.readU64 (pool.dataPtr + InsPoolOff.totalShares) ∧
    ∀ roff : UInt64, roff.toNat + 8 ≤ InsRecOff.size.toNat →
      post.readU64 (receipt.dataPtr + roff) = pre.readU64 (receipt.dataPtr + roff)
theorem Kit.marketCpiEffects {s u t s' : SvmState} {buf sp sl off amt : Ptr} {change : CashChange}
    {pool receipt pp a0 mkt a2 a3 a4 a5 a6 : AccountView} {ps : List AccountView} {op : UInt8}
    (layout : LiquidityLayout s pool receipt a0 mkt pp ps [a0, mkt, a2, a3, a4, a5, a6])
    (cover : ∀ a ∈ [a0, mkt, a2, a3, a4, a5, a6], a ∈ ps ∨ a = pool ∧ accOwner s pool ≠ accKey s pp)
    (fit : off.toNat + 8 ≤ MktOff.size.toNat) {reserve : Ptr} (hbuf : buf = s.stackSp - reserve)
    (lo : reserve.toNat < s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hr : 560 ≤ reserve.toNat)
    (hW : writeCoreCall buf pp a0 mkt a2 a3 a4 a5 a6 op amt (SymExec.withStackSp s buf) = .ok () u)
    (scT : CpiInvokeAuto.CpiScratchFrame buf s.stackSp s u → CpiInvokeAuto.CpiScratchFrame buf s.stackSp s t)
    (hfr : memEqOutside t.mem u.mem fun x => buf.toNat + 560 ≤ x.toNat ∧ x.toNat < STACK_MEM_HI.toNat)
    (hO : accOwner s mkt = accKey s pp) (hL : MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat)
    (hC : change.contract (accKey s pp) s.cpiHandler op off)
    (hLk : s.linkedCalleeProgs = []) (hTl : t.linkedCalleeProgs = s.linkedCalleeProgs)
    (hI : sysInvokeSignedC buf (buf + 152) 7 sp sl t = .ok 0 s') :
    let inv := decodeCpiInvocation t.mem buf (buf + 152) 7 sp sl t.callerProgramId t.txDataAllocated
      t.callerSlotPrivileges t.slot t.epochStartTimestamp t.epoch t.leaderScheduleEpoch t.unixTimestamp t.rent
      t.callerSlotOrigDataLens
    (SplTokenSpecs.accCallerWritable s mkt = true → change.effects s s s' pool receipt mkt off amt) ∧
      (∀ roff : UInt64, roff.toNat + 8 ≤ InsRecOff.size.toNat →
        s'.readU64 (receipt.dataPtr + roff) = s.readU64 (receipt.dataPtr + roff)) ∧
      isProgInv (accKey s pp) t.mem inv ∧ inv.dataLen = 9 ∧
      t.mem inv.dataPtr = op ∧ memReadU64 t.mem (inv.dataPtr + 1) = amt ∧
      memEqOutside u.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by
  intro inv
  have ⟨vp, vr, marketSpan⟩ := layout.spans
  have mems : ∀ a ∈ [a0, mkt, a2, a3, a4, a5, a6], inAccMem a 88 := fun a ha =>
    (disjointSlotHeader (w := InsRecOff.size) (layout.cpiDisjRec a ha)).1
  have wins : ∀ a ∈ [a0, mkt, a2, a3, a4, a5, a6], CpiInvokeAuto.AccWindow a := fun a ha => .of_inAccMem (mems a ha)
  have b : CpiInvokeAuto.CpiScratchBudget s reserve buf := ⟨⟨Nat.le_of_lt lo, hi⟩, UInt64.lt_iff_toNat_lt.mpr lo, hbuf⟩
  have hB := (b.fit0 hr).2
  let L := CpiInvokeAuto.metasFirstLayout buf (coreMetas a0 mkt a2 a3 a4 a5 a6) [a0, mkt, a2, a3, a4, a5, a6] sp sl
  obtain ⟨_, _, _, u', hOp, hM, hV, hX, -, scU, -, mR, iR, hdr, ready, -⟩ := CpiStaging.stageWord (L := L) (km := 40)
    (ki := 152) (kd := 544) pp op amt b (b.fits_metasFirst (Nat.le_trans (by decide : 40 + 16 * 7 + 56 * 7 ≤ 560) hr)
    (by decide : 7 ≤ 255) (by decide : 7 ≤ 255)) mems rfl rfl rfl (by decide)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hr)
  obtain ⟨_, _, h1, h2⟩ := (bind_ok_iff ..).mp hOp
  obtain rfl := (SvmStep.ok.inj (hW.symm.trans ((bind_ok_iff ..).mpr ⟨_, _, h1, (bind_ok_iff ..).mpr ⟨_, _, h2,
    (bind_ok_iff ..).mpr ⟨_, _, hM, (bind_ok_iff ..).mpr ⟨_, _, hV, hX⟩⟩⟩⟩))).2
  have wire := CpiInvokeAuto.CpiInvokeSpec.of_slices (L := L) (program := pp) (ix := ⟨buf + 544, 9⟩) (scT scU)
      (mR.preserve hfr fun x (hx : inSpanNat (buf + 40) (16 * 7) x) => by svm_frame_arith)
      (iR.preserve hfr fun x (hx : inSpanNat (buf + 152) (56 * 7) x) => by svm_frame_arith)
      (hdr.preserve hfr fun x hx => by svm_frame_arith)
  have signed := CpiInvokeAuto.signedCall_of_run (call := L.call) hI
  have above (p : Ptr) (hp : inAccMem p 8) : memReadU64 t.mem p = s.readU64 p :=
    readU64_eq_of_memEqRange (s1 := { t with mem := t.mem }) (Nat.le_of_lt hp.2) fun x hx =>
      wire.above x (Nat.le_trans hi (Nat.le_trans hp.1 hx.1))
  have ⟨kop, kamt⟩ := List.cons.inj
    (ready.of_eqOn (t := t) fun x (hx : inSpanNat _ 9 x) => hfr x (by svm_frame_arith)).2
  have hPI : isProgInv (accKey s pp) t.mem inv :=
    (isProgInv_iff_readPubkey _ t inv).mpr (wire.programKey_inAccMem layout.percMem hi)
  have hOp : t.mem inv.dataPtr = op := wire.dataPtr ▸ kop
  have hAmt : memReadU64 t.mem (inv.dataPtr + 1) = amt :=
    wire.dataPtr ▸ u64ToLeBytes_injective ((memReadBytes_8_eq_u64ToLeBytes ..).symm.trans kamt)
  have mM := mems mkt (by simp)
  have dM := (CpiInvokeAuto.AccWindow.field_addrs mM).2.2.2
  have found : resolveKey (cpiInfoKey s.mem) (expectedCpiInfosList s (buf + 152) [a0, mkt, a2, a3, a4, a5, a6])
      (accKey s mkt) = some (expectedCpiInfo s (buf + 152 + 56) mkt) := by
    rw [resolveKey, expectedCpiInfosList, expectedCpiInfosList, List.find?_cons_of_neg, List.find?_cons_of_pos]
    · exact decide_eq_true rfl
    · exact fun e => layout.dexMktKeyNe (of_decide_eq_true e)
  have hMi : cpiMetaInfo t.mem inv 1 = some (expectedCpiInfo s (buf + 152 + 56) mkt) :=
    (wire.lookup_inAccMem hi mM mems (List.mem_cons_of_mem _ List.mem_cons_self) (i := 1) (w := 1) (sg := 0)
      rfl).trans found
  have slot := (layout.cpiDisjRec mkt (by simp)).2.2.1
  have wb (wrt : SplTokenSpecs.accCallerWritable s mkt = true) (o : UInt64) (fit : o.toNat + 8 ≤ MktOff.size.toNat) :=
    signed.writeback_view_owned_u64 wire hi (wins mkt (by simp)) (.of_inAccMem layout.percMem) wins (i := 1) rfl found
      (by decide) wrt hO (by omega) (off := o) (Nat.le_trans fit hL)
  have ⟨ok, cash, front, status⟩ :=
    hC _ _ (L.call.inv t) _ (wire.handler ▸ signed.success) hPI wire.dataLen hOp hMi hL
  dsimp only [expectedCpiInfo] at ok cash front status
  change memReadU64 t.mem ((L.call.inv t).dataPtr + 1) = amt at hAmt
  rw [hAmt, above _ (inAccMem_sub marketSpan fit)] at ok cash
  rw [above _ (inAccMem_sub marketSpan (by decide))] at front
  have sframe : AccountFrameAuto.StepFrame (CpiInvokeAuto.writableByte L.call t) s.stackSp.toNat s s' :=
    ⟨fun x out => (signed.frame.mem x fun h => out (h.imp (fun h => Nat.lt_of_lt_of_le ((scT scU).sp ▸ h)
      (Nat.le_trans (Nat.le_add_right _ _) hB)) id)).trans (wire.above x (Nat.le_of_not_gt fun h => out (.inl h))),
      ⟨Nat.sub_self _ ▸ Nat.zero_le _, Nat.le_trans signed.frame.stack.2 ((scT scU).sp ▸
        Nat.le_trans (Nat.le_add_right _ _) hB)⟩, signed.frame.slotEq.trans (scT scU).slot⟩
  have hDirect : cpiModeOf t (L.call.inv t) = .direct := by
    unfold cpiModeOf
    rw [hTl, hLk]
    rfl
  have keep (p : Ptr) (hp : inAccMem p 8) (hall : ∀ a ∈ [a0, mkt, a2, a3, a4, a5, a6], accSlotDisjointFrom s a p 8 ∨
      (accOwner s a ≠ accKey s pp ∧ a.toNat + 80 ≤ p.toNat)) : s'.readU64 p = s.readU64 p :=
    (readU64_eq_of_memEqRange (Nat.le_of_lt hp.2) (wire.preserve_window sframe hi (Nat.le_trans hi hp.1) hp.1 wins
      fun a ha x hx => Or.inr <| by
        have ⟨lam, _, _, dat⟩ := CpiInvokeAuto.AccWindow.field_addrs (mems a ha)
        simp only [inSpan, UInt64.reduceToNat] at hx
        rcases hall a ha with ⟨_, _, lim, sep⟩ | ⟨foreign, after⟩
        · exact sep.elim (fun r => CpiInvokeAuto.AccWindow.disjoint_above (s := s) (mems a ha) (by omega) (by omega)
              (mode := cpiModeOf t (L.call.inv t)))
            fun l => CpiInvokeAuto.AccWindow.disjoint_below (s := s) (mems a ha) (by omega) (by omega)
              (mode := cpiModeOf t (L.call.inv t))
        · exact ⟨Or.inr (by omega), Or.inl ⟨wire.not_owned_of_accOwner hi (wins a ha)
            (.of_inAccMem layout.percMem) foreign, hDirect⟩⟩)).symm
  have receiptKept (roff : UInt64) (ho : roff.toNat + 8 ≤ InsRecOff.size.toNat) :=
    keep _ (inAccMem_sub vr ho) (fun a ha => Or.inl ((layout.cpiDisjRec a ha).field vr ho))
  refine ⟨fun wrt => ⟨ok, (wb wrt _ fit).trans cash, (wb wrt _ (by decide)).trans front,
    (signed.writeback_view_owned_u8 wire hi (wins mkt (by simp)) (.of_inAccMem layout.percMem) wins (i := 1) rfl found
      (by decide) wrt hO (by omega) (off := MktOff.status)
      (Nat.lt_of_lt_of_le (by decide) hL)).trans (status.trans
      (wire.above _ (Nat.le_trans hi (inAccMem_sub marketSpan (off := MktOff.status) (w := 1) (by decide)).1))),
    keep _ (inAccMem_sub vp (by decide)) fun a ha => (cover a ha).elim (fun m => Or.inl (layout.cpiDisjPool a m))
      fun ⟨rfl, f⟩ => Or.inr ⟨f, by svm_frame_arith⟩, receiptKept⟩, receiptKept,
    hPI, wire.dataLen, hOp, hAmt, fun x hx => scU.agreeAccMem hi x (Nat.le_of_not_lt hx)⟩
end Percolator.Verify.AbstractInsuranceSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsuranceSpecs."
