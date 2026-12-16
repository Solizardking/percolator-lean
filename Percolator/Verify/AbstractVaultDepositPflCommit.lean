import Percolator.Verify.AbstractVaultDepositCoreExists
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep Percolator
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator.PercolatorVault
open Percolator.Verify.AbstractExactVaultSpecModel Percolator.Verify.AbstractExactVaultSpecFrame
open LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.TxForward LeanSVM.Verify.MathAuto

/-! Core dispatch portfolio frame, committed portfolio byte readback, and the deposit tail portfolio credit. -/

namespace Percolator.Verify.AbstractVaultDeposit

/-- Besides stack scratch, the Core collateral handler writes only the transfer footprint, two Dex words, capital. -/
theorem core_collateral_nav_frame {input : Ptr} {s t : SvmState}
    {dex pfl owner token mint vault tokProg : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : Core.VaultOps.VaultTransferAccs.unpack input s =
      .ok (dex, pfl, owner, token, mint, vault, tokProg, ix, pid) s)
    (policy : CpiPolicyAgave (bytesToPubkey s.callerProgramId) s.cpiHandler) (room : MathSpecs.StackRoom s 376)
    (geo : LeanSVM.Verify.SplTransferAuto.TransferGeometry s tokProg token mint vault owner)
    (tokenDisj : accKey s token ≠ accKey s vault → spansDisjoint token 253 vault 253)
    (run : Core.VaultOps.handleDepositCollateral input s = .ok () t) :
    SymFrame (fun x => AgaveAuto.transferWrites token vault x ∨ inSpan (dex.dataPtr + Dex.vaultBalanceOff) 8 x ∨
      inSpan (dex.dataPtr + Dex.totalCapitalOff) 8 x ∨ inSpan (pfl.dataPtr + PflOff.capital) 8 x) s t := by
  unfold Core.VaultOps.handleDepositCollateral at run
  obtain ⟨parsed, u, hp, rest⟩ := (bind_ok_iff ..).mp run
  cases parse.symm.trans hp
  dsimp only at rest
  unfold LeanSVM.Verify.checkOwnedMagic Core.Kernels.checkDexVaultAndMint Core.Kernels.checkTokenProg at rest
  clear run
  svm_symexec rest
  all_goals first
    | svm_frame_close
    | exact ⟨geo.tokenLo, geo.tokenEnd, geo.tokenId, geo.srcLo, geo.srcEnd, geo.dstLo, geo.dstEnd, geo.mintLo,
        geo.mintEnd, geo.authorityLo, geo.authorityEnd, hkeyNe, tokenDisj hkeyNe⟩
/-- Every portfolio byte other than capital (locked margin, legs, magic, reserved) survives the real Core dispatch. -/
theorem core_dispatch_portfolio_preserved {s t : SvmState} (I : CoreDepositInputs s)
    (handler : s.cpiHandler = defaultCpiHandler) (run : Core.dispatch ACC_MEM_LO s = .ok () t) :
    ∀ x, inSpan I.pfl.dataPtr PflOff.size x → ¬ inSpan (I.pfl.dataPtr + PflOff.capital) 8 x → t.mem x = s.mem x := by
  intro x hx hc
  refine (core_collateral_nav_frame I.unpack (handler ▸ defaultCpiHandler_satisfies_cpiPolicyAgave _) I.room I.transfer
    I.tokenDisj (core_dispatch_deposit_is_handler I.parseIx I.opcode run)).mem x ?_
  rintro (low | transfer | vaultBalance | totalCapital | capital)
  · exact Nat.not_lt_of_ge (Nat.le_trans I.above hx.1) low
  · exact I.avoid x hx transfer
  · exact not_inSpan_of_spansDisjoint I.disj hx (I.dexValid.inSpan_sub (by decide) vaultBalance)
  · exact not_inSpan_of_spansDisjoint I.disj hx (I.dexValid.inSpan_sub (by decide) totalCapital)
  · exact hc capital
/-- The byte frame and the exact non-wrapping credit hold simultaneously for the same Core post-state. -/
theorem core_dispatch_portfolio_credit {s t : SvmState} (I : CoreDepositInputs s)
    (handler : s.cpiHandler = defaultCpiHandler) (run : Core.dispatch ACC_MEM_LO s = .ok () t) :
    (∀ x, inSpan I.pfl.dataPtr PflOff.size x → ¬ inSpan (I.pfl.dataPtr + PflOff.capital) 8 x → t.mem x = s.mem x) ∧
    t.readU64 (I.pfl.dataPtr + PflOff.capital) = s.readU64 (I.pfl.dataPtr + PflOff.capital) + s.readU64 (I.ix.ptr + 1) ∧
    (t.readU64 (I.pfl.dataPtr + PflOff.capital)).toNat =
      (s.readU64 (I.pfl.dataPtr + PflOff.capital)).toNat + (s.readU64 (I.ix.ptr + 1)).toNat :=
  let ⟨credit, creditNat, _⟩ := core_dispatch_collateral_credit I handler run
  ⟨core_dispatch_portfolio_preserved I handler run, credit, creditNat⟩
/-- Capital commit geometry extended to every portfolio data byte (resolved caller addresses and write rights). -/
structure PortfolioCommitGeometry (mem : Ptr → UInt8) (inv : CpiInvocation) (pfl : AccountView)
    extends CollateralCommitGeometry mem inv pfl where
  allFit : PflOff.size.toNat ≤ (resolved[1]'index).dataLen.toNat
  selfLamAll : ∀ off : Nat, off < PflOff.size.toNat →
    ¬ inSpan (resolved[1]'index).lamportsPtr 8 ((resolved[1]'index).dataPtr + UInt64.ofNat off)
  laterAll : ∀ (j : Nat) (hj : j < resolved.length), 1 < j →
    ((cpiCalleeAccSpecs mem inv)[j]'(by
      rw [cpiCalleeAccSpecs_length resolve]
      exact hj)).isDup = false →
    cpiMetaAllowsWrite mem inv (resolved[j]'hj) = true →
    ∀ off : Nat, off < PflOff.size.toNat →
      ¬ inSpanNat (resolved[j]'hj).ownerPtr 32 ((resolved[1]'index).dataPtr + UInt64.ofNat off) ∧
      ¬ inSpanNat ((resolved[j]'hj).infoPtr + 16) 8 ((resolved[1]'index).dataPtr + UInt64.ofNat off) ∧
      ¬ inSpanNat ((resolved[j]'hj).lamportsPtr + 8) 8 ((resolved[1]'index).dataPtr + UInt64.ofNat off) ∧
      ¬ inSpanNat (resolved[j]'hj).dataPtr (resolved[j]'hj).dataLen.toNat
        ((resolved[1]'index).dataPtr + UInt64.ofNat off) ∧
      ¬ inSpan (resolved[j]'hj).lamportsPtr 8 ((resolved[1]'index).dataPtr + UInt64.ofNat off)
/-- All fitting portfolio bytes, including the leg array, are copied from the callee. -/
theorem PortfolioCommitGeometry.read_byte {mem : Ptr → UInt8} {inv : CpiInvocation} {pfl : AccountView}
    (G : PortfolioCommitGeometry mem inv pfl) (t : SvmState) (off : Nat) (fit : off < PflOff.size.toNat) :
    commitCpiCalleeWritable mem inv t (pfl.dataPtr + UInt64.ofNat off) =
      t.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1) + UInt64.ofNat off) := by
  simpa only [G.dataPtr] using commitCpiCalleeWritable_data_byte mem inv t G.resolve G.index off G.nonDup G.writable
    G.owned G.sourceBound (Nat.lt_of_lt_of_le fit G.allFit) (G.selfLamAll off fit)
    (fun j hj after nd writable => G.laterAll j hj after nd writable off fit)
/-- Universal header readback equations for the marshaled portfolio slot, independent of callee execution. -/
structure PortfolioHeaderGeometry (mem : Ptr → UInt8) (inv : CpiInvocation) (pfl : AccountView)
    (pid : Pubkey) : Prop where
  valid : SpanValid (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1) 88
  source : ∀ cs, marshalCpiCalleeState pid mem inv = some cs → ∀ n : Nat, 40 ≤ n → n < 88 →
      cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1 + UInt64.ofNat n) = mem (pfl + UInt64.ofNat n)
  target : ∀ ct : SvmState, ∀ n : Nat, n < 88 →
    commitCpiCalleeWritable mem inv ct (pfl + UInt64.ofNat n) =
      if n < 40 then mem (pfl + UInt64.ofNat n)
      else ct.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1 + UInt64.ofNat n)
  separate : ∀ cs, marshalCpiCalleeState pid mem inv = some cs →
    ∀ I : CoreDepositInputs cs, I.pfl = accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1 →
    WireAuto.CpiBufAuto.Avoids I.pfl 88 (fun x => AgaveAuto.transferWrites I.token I.vault x ∨
      inSpan (I.dex.dataPtr + Dex.vaultBalanceOff) 8 x ∨ inSpan (I.dex.dataPtr + Dex.totalCapitalOff) 8 x ∨
      inSpan (I.pfl.dataPtr + PflOff.capital) 8 x)
/-- Byte readback from the actual committed syscall state, for a resolved writable view. -/
theorem committed_view_byte {s u t : SvmState} {L : CpiBufLayout} {perc pfl : AccountView}
    {ix : LeanSVM.ByteSlice} {reserve : Nat} {amount off : UInt64}
    (I : LinkedCoreDepositInputs s u L perc pfl amount)
    (spec : CpiForwardSpec s u t L.call perc ix L.entries L.views reserve)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (fit : off.toNat < (s.readU64 (pfl + ABI.accDataLenOffset)).toNat) :
    t.mem (pfl.dataPtr + off) = proposal L.call u (pfl.dataPtr + off) := by
  obtain ⟨info, found, rights⟩ := resolveMeta spec.ok.privileges (spec.wire.metas ▸ I.idx)
  have lookup := spec.wire.lookup_window hi I.window I.windows I.idx
  rw [I.found, found] at lookup
  obtain rfl := Option.some.inj lookup
  have inside : pfl.dataPtr + off - pfl.dataPtr < s.readU64 (pfl + ABI.accDataLenOffset) := by
    rw [UInt64.add_comm pfl.dataPtr, UInt64.add_sub_cancel]
    exact UInt64.lt_iff_toNat_lt.mpr fit
  simp only [spec.ok.writeback (pfl.dataPtr + off), I.committed, CpiCommitted.committed_addr_writable rights.member
    (rights.writeAllowed (bne_iff_ne.mpr I.wnz)) I.lenMax inside, ite_true]
theorem portfolio_byte_in_span {base : Ptr} (valid : SpanValid base PflOff.size) {off : Nat}
    (fit : off < PflOff.size.toNat) : inSpan base PflOff.size (base + UInt64.ofNat off) := by
  have := valid.2
  unfold inSpan
  u64_arith
private theorem portfolio_byte_outside_capital {base : Ptr} (valid : SpanValid base PflOff.size)
    {off : Nat} (fit : off < PflOff.size.toNat) (outside : off < 88 ∨ 96 ≤ off) :
    ¬ inSpan (base + PflOff.capital) 8 (base + UInt64.ofNat off) := by
  have := valid.2
  intro inside
  unfold inSpan at inside
  simp only [PflOff.capital, PflOff.size] at *
  u64_arith
/-- The linked call's committed post-state preserves every non-capital portfolio data byte (real Core dispatch). -/
theorem linked_core_committed_portfolio_preserved {s u t : SvmState} {L : CpiBufLayout} {perc pfl : AccountView}
    {ix : LeanSVM.ByteSlice} {reserve : Nat} {amount : UInt64}
    (I : LinkedCoreDepositInputs s u L perc pfl amount) (G : PortfolioCommitGeometry u.mem (L.call.inv u) pfl)
    (spec : CpiForwardSpec s u t L.call perc ix L.entries L.views reserve)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (valid : SpanValid pfl.dataPtr PflOff.size)
    (len : s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size)
    (off : Nat) (fit : off < PflOff.size.toNat) (outside : off < 88 ∨ 96 ≤ off) :
    t.mem (pfl.dataPtr + UInt64.ofNat off) = s.mem (pfl.dataPtr + UInt64.ofNat off) := by
  obtain ⟨cs, ct, marshal, _, run, proposalEq⟩ := calleeLinkedProgramCpiHandler_callee_ok (accKey s perc) Core.dispatch
    defaultCpiHandler u.mem (proposal L.call u) (L.call.inv u) I.program (I.handler ▸ spec.ok.success)
  obtain ⟨CI, pflEq, _⟩ := I.inputs cs marshal
  have kept := core_dispatch_portfolio_preserved CI (marshalCpiCalleeState_fields marshal).2.2.2.2.2 run
    _ (portfolio_byte_in_span CI.valid fit) (portfolio_byte_outside_capital CI.valid fit outside)
  have before := marshalCpiCalleeState_data_byte marshal G.resolve G.index G.nonDup (Nat.lt_of_lt_of_le fit G.allFit)
  simp only [G.dataPtr, ← pflEq] at before
  have readback := committed_view_byte I spec hi (off := UInt64.ofNat off) (by
    rwa [len, show (UInt64.ofNat off).toNat = off from Nat.mod_eq_of_lt (Nat.lt_trans fit (by decide))])
  rw [proposalEq, G.read_byte ct off fit, ← pflEq, kept, before] at readback
  exact readback.trans (spec.wire.above _ (Nat.le_trans hi (Nat.le_trans valid.1 (portfolio_byte_in_span valid fit).1)))

private theorem tail_header_len {s table : SvmState} {a : AccountView}
    (frame : SymFrame (fun _ => False) s table) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hdr : WireAuto.CpiBufAuto.inAccMem a 88) :
    table.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset) :=
  let d := WireAuto.CpiBufAuto.inAccMem_hdr_dataLen hdr
  frame_false_u64 frame (Nat.le_trans hi d.1) (Nat.le_of_lt d.2)
/-- Capital credit and all non-capital portfolio bytes refer to the same staged invocation and committed post-state. -/
theorem deposit_tail_portfolio_credit {s t : SvmState}
    {pp dex pfl owner token mint vault tp : AccountView} {amount : UInt64} {vData : Ptr}
    (layout : DepositSupplyLayout s vData [dex, pfl, owner, token, mint, vault, tp])
    (valid : SpanValid pfl.dataPtr PflOff.size) (len : s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size)
    (run : depositTransferTail pp dex pfl owner token mint vault tp amount s = .ok () t) :
    ∃ table u,
      let L := depositLayout (table.stackSp - 1208) dex pfl owner token mint vault tp
      CpiForwardSpec table u t L.call pp ⟨table.stackSp - 1208 + 1120, 9⟩ L.entries L.views 1208 ∧
      SymFrame (fun _ => False) s table ∧ MathSpecs.StackStep s table 56 ∧ SplTransport.TailMeta s table ∧
      CpiStaging.CfgKept s table ∧ CpiStaging.CfgKept table u ∧
      memReadBytes u.mem (L.call.inv u).dataPtr 9 = [IxOp.depositCollateral] ++ u64ToLeBytes amount ∧
      (LinkedCoreDepositInputs table u L pp pfl amount → PortfolioCommitGeometry u.mem (L.call.inv u) pfl →
        t.readU64 (pfl.dataPtr + PflOff.capital) = s.readU64 (pfl.dataPtr + PflOff.capital) + amount ∧
        (t.readU64 (pfl.dataPtr + PflOff.capital)).toNat =
          (s.readU64 (pfl.dataPtr + PflOff.capital)).toNat + amount.toNat ∧
        ∀ off : Nat, off < PflOff.size.toNat → off < 88 ∨ 96 ≤ off →
          t.mem (pfl.dataPtr + UInt64.ofNat off) = s.mem (pfl.dataPtr + UInt64.ofNat off)) := by
  obtain ⟨table, u, frame, step, tailMeta, cfg, spec, staged, bytes⟩ :=
    deposit_tail_spec layout.room layout.nonzero layout.headers run
  have hi : table.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans step.2 layout.room.2
  refine ⟨table, u, spec, frame, step, tailMeta, cfg, staged, bytes, fun I G => ?_⟩
  have credit := I.credit spec hi
  rw [frame_false_u64 frame (Nat.le_trans layout.room.2 I.capitalMem.1) (Nat.le_of_lt I.capitalMem.2)] at credit
  exact ⟨credit.1, credit.2, fun off fit outside => (linked_core_committed_portfolio_preserved I G spec hi valid
    ((tail_header_len frame layout.room.2 (layout.headers pfl (by simp))).trans len) off fit outside).trans
    (frame_false_above frame (Nat.le_trans layout.room.2 (Nat.le_trans valid.1 (portfolio_byte_in_span valid fit).1)))⟩
/-- Portfolio byte preservation through the transfer tail's real table allocation and staged linked invocation. -/
theorem deposit_tail_portfolio_preserved {s t : SvmState}
    {pp dex pfl owner token mint vault tp : AccountView} {amount : UInt64} {vData : Ptr}
    (layout : DepositSupplyLayout s vData [dex, pfl, owner, token, mint, vault, tp])
    (valid : SpanValid pfl.dataPtr PflOff.size) (len : s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size)
    (run : depositTransferTail pp dex pfl owner token mint vault tp amount s = .ok () t) :
    ∃ table u,
      let L := depositLayout (table.stackSp - 1208) dex pfl owner token mint vault tp
      CpiForwardSpec table u t L.call pp ⟨table.stackSp - 1208 + 1120, 9⟩ L.entries L.views 1208 ∧
      (LinkedCoreDepositInputs table u L pp pfl amount → PortfolioCommitGeometry u.mem (L.call.inv u) pfl →
        ∀ off : Nat, off < PflOff.size.toNat → off < 88 ∨ 96 ≤ off →
          t.mem (pfl.dataPtr + UInt64.ofNat off) = s.mem (pfl.dataPtr + UInt64.ofNat off)) := by
  obtain ⟨table, u, spec, _, _, _, _, _, _, h⟩ := deposit_tail_portfolio_credit layout valid len run
  exact ⟨table, u, spec, fun I G => (h I G).2.2⟩
/-- Bytes outside all forwarded account windows survive the complete transfer tail (staging and syscall writeback). -/
theorem deposit_tail_byte_outside {s t : SvmState}
    {pp dex pfl owner token mint vault tp : AccountView} {amount : UInt64} {vData x : Ptr}
    (layout : DepositSupplyLayout s vData [dex, pfl, owner, token, mint, vault, tp])
    (above : STACK_MEM_HI.toNat ≤ x.toNat)
    (outside : ¬ CpiCommitted.CpiFoot s [dex, pfl, owner, token, mint, vault, tp] x)
    (run : depositTransferTail pp dex pfl owner token mint vault tp amount s = .ok () t) : t.mem x = s.mem x :=
  deposit_tail_keeps layout.room layout.nonzero layout.headers layout.nowrap run x above outside
private theorem mem_at_nat_off {s t : SvmState} {base len x : Ptr}
    (valid : SpanValid base len) (hx : inSpan base len x)
    (h : t.mem (base + UInt64.ofNat (x.toNat - base.toNat)) =
      s.mem (base + UInt64.ofNat (x.toNat - base.toNat))) : t.mem x = s.mem x := by
  have addr : base + UInt64.ofNat (x.toNat - base.toNat) = x := by
    have := valid.2
    unfold inSpan at hx
    u64_arith
  rwa [addr] at h
theorem linked_core_committed_header_preserved {s u t : SvmState} {L : CpiBufLayout} {perc pfl : AccountView}
    {ix : LeanSVM.ByteSlice} {reserve : Nat} {amount : UInt64}
    (I : LinkedCoreDepositInputs s u L perc pfl amount)
    (G : PortfolioHeaderGeometry u.mem (L.call.inv u) pfl (accKey s perc))
    (spec : CpiForwardSpec s u t L.call perc ix L.entries L.views reserve)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (valid : SpanValid pfl 88) : RegionAgreement s t pfl 88 := by
  obtain ⟨cs, ct, marshal, _, run, proposalEq⟩ := calleeLinkedProgramCpiHandler_callee_ok (accKey s perc) Core.dispatch
    defaultCpiHandler u.mem (proposal L.call u) (L.call.inv u) I.program (I.handler ▸ spec.ok.success)
  obtain ⟨CI, pflEq, _⟩ := I.inputs cs marshal
  have fields := marshalCpiCalleeState_fields marshal
  have frame := core_collateral_nav_frame CI.unpack (fields.2.2.2.2.2 ▸ defaultCpiHandler_satisfies_cpiPolicyAgave _)
    CI.room CI.transfer CI.tokenDisj (core_dispatch_deposit_is_handler CI.parseIx CI.opcode run)
  have h88 : (88 : Ptr).toNat = 88 := rfl
  have copied (n : Nat) (fit : n < 88) : t.mem (pfl + UInt64.ofNat n) = s.mem (pfl + UInt64.ofNat n) := by
    have := valid.2
    have addr : (pfl + UInt64.ofNat n).toNat = pfl.toNat + n := u64_add_ofNat_toNat_noWrap (by omega)
    have orig := spec.wire.above (pfl + UInt64.ofNat n)
      (Nat.le_trans hi (addr ▸ Nat.le_trans valid.1 (Nat.le_add_right _ _)))
    rw [spec.ok.writeback (pfl + UInt64.ofNat n), proposalEq, G.target ct n fit]
    repeat' split
    · exact orig
    · have calleeInside : inSpan CI.pfl 88 (CI.pfl + UInt64.ofNat n) := by
        have := G.valid.2
        rw [pflEq]
        unfold inSpan
        u64_arith
      rw [← pflEq, frame.mem _ (fun h => h.elim (fun low => Nat.not_lt_of_ge
        (Nat.le_trans (pflEq ▸ G.valid.1) calleeInside.1) (fields.2.2.1 ▸ low))
        (G.separate cs marshal CI pflEq _ calleeInside)), pflEq, G.source cs marshal n (by omega) fit]
      exact orig
    · exact orig
  exact ⟨valid, fun x hx => mem_at_nat_off valid hx (copied _ (Nat.sub_lt_left_of_lt_add hx.1 hx.2))⟩
/-- Convert the committed byte readback to any fitting region avoiding the capital word. -/
theorem portfolio_noncapital_region {s t : SvmState} {base off width : Ptr}
    (valid : SpanValid base PflOff.size)
    (fit : off.toNat + width.toNat ≤ PflOff.size.toNat)
    (outside : off.toNat + width.toNat ≤ 88 ∨ 96 ≤ off.toNat)
    (kept : ∀ n : Nat, n < PflOff.size.toNat → n < 88 ∨ 96 ≤ n →
      t.mem (base + UInt64.ofNat n) = s.mem (base + UInt64.ofNat n)) :
    RegionAgreement s t (base + off) width := by
  refine ⟨valid.subspan fit, fun x hx => ?_⟩
  obtain ⟨wl, wu⟩ := valid.inSpan_sub fit hx
  obtain ⟨xl, xu⟩ := hx
  rw [(valid.field_noWrap fit).1] at xl xu
  exact mem_at_nat_off valid ⟨wl, wu⟩ (kept (x.toNat - base.toNat) (by omega)
    (outside.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))))
/-- Every leg lies beyond capital, including all reserved bytes in the leg slot. -/
theorem portfolio_leg_region {s t : SvmState} {base j : Ptr}
    (valid : SpanValid base PflOff.size) (index : j.toNat < 8)
    (kept : ∀ n : Nat, n < PflOff.size.toNat → n < 88 ∨ 96 ≤ n →
      t.mem (base + UInt64.ofNat n) = s.mem (base + UInt64.ofNat n)) :
    RegionAgreement s t (base + PflOff.headerSize + j * PflOff.legStride) LegOff.size := by
  have mul : (j * PflOff.legStride).toNat = j.toNat * 104 := toNat_mul_eq (show j.toNat * 104 < 2 ^ 64 by omega)
  have off : (PflOff.headerSize + j * PflOff.legStride).toNat = 144 + j.toNat * 104 :=
    (toNat_add_eq (a := PflOff.headerSize) (show 144 + (j * PflOff.legStride).toNat < 2 ^ 64 by omega)).trans
      (congrArg (144 + ·) mul)
  rw [UInt64.add_assoc]
  exact portfolio_noncapital_region valid (off ▸ show 144 + j.toNat * 104 + 104 ≤ 976 by omega)
    (Or.inr (off ▸ show 96 ≤ 144 + j.toNat * 104 by omega)) kept

end Percolator.Verify.AbstractVaultDeposit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultDeposit."
