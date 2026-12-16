import Percolator.Verify.AbstractVaultQueueCpiTakeoverGeomHelpers
import Percolator.Verify.AbstractVaultLpTakeoverLiqCpi
import LeanSVM.Verify.Hygiene

/-! Authentic-CPI bridge for Op 4's Core Op 12 takeover CPI (`cpiTakeoverLiquidateSigned`). -/

set_option autoImplicit false
namespace Percolator.Verify.AbstractVaultQueueCpiTakeoverGeom

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.Core Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerVaultOps Percolator.Verify.AbstractShareLedgerVaultTakeover
open Percolator.Verify.AbstractShareLedgerVaultTakeoverCommit
open Percolator.Verify.AbstractVaultQueueCpiTakeoverAuthHelpers Percolator.Verify.AbstractVaultQueueCpiTakeoverAuth
open Percolator.Verify.AbstractVaultLpTakeoverLiqCpi Percolator.Verify.AbstractVaultQueueCpiTakeoverWire
open Percolator.Verify.AbstractVaultQueueCpiTakeoverGeomHelpers
open Percolator.Verify.AbstractVaultQueueCpiTransfer

/-- Authentic-CPI discharge of Op 4's Core Op 12 takeover CPI (`cpiTakeoverLiquidateSigned`). -/
theorem takeover_liq_cpi_authentic {ι : Type} [DecidableEq ι] {L : OriginalSlotLayout ι}
    {percProgId : Pubkey} {s t : SvmState} {perc trail : AccountView} {accs qty vk count : Ptr}
    {bump : UInt8} {trails : List AccountView} {i0 i9 : ι}
    (hAuth : s.cpiHandler = calleeLinkedProgramCpiHandler percProgId Core.dispatch defaultCpiHandler)
    (room : 1929 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hPercAb : STACK_MEM_HI.toNat ≤ perc.toNat ∧ perc.toNat + 88 < 2 ^ 64)
    (hProg : readPubkey s (AccountView.keyPtr perc) = percProgId)
    (hPfl : s.readU64 (accs + 56) = L.slotPtr i9)
    (hPflOwn : readPubkey s (L.ownerPtr i9) = percProgId)
    (hPflLen : L.origLen i9 = PflOff.size.toNat)
    (hDistinctKeys : ∀ i j : ι, i ≠ j →
      readPubkey s (AccountView.keyPtr (L.slotPtr i)) ≠ readPubkey s (AccountView.keyPtr (L.slotPtr j)))
    (hMap : ∀ v ∈ tkBaseViews s accs ++ trails, ∃ i, v = L.slotPtr i)
    (hNd : (tkBaseViews s accs ++ trails).Nodup)
    (hNot0 : L.slotPtr i0 ∉ tkBaseViews s accs ++ trails)
    (hLens : ∀ i, (s.readU64 (L.lamportsPtr i + 8)).toNat = L.origLen i)
    (trailing : count.toNat ≤ 16) (trailLength : trails.length = count.toNat)
    (trailPath : TakeoverTrailPath s trail trails)
    (run : cpiTakeoverLiquidateSigned perc accs qty vk bump trail count s = .ok () t) :
    (∀ x : Ptr, inSpanNat (L.slotPtr i0) (88 + L.origLen i0) x → t.mem x = s.mem x) ∧
    readPubkey t (L.ownerPtr i9) = percProgId ∧
    t.readU64 (L.lamportsPtr i9 + 8) = PflOff.size ∧
    t.readU32 (L.dataPtr i9 + PflOff.magic) = s.readU32 (L.dataPtr i9 + PflOff.magic) ∧
    readPubkey t (L.dataPtr i9 + PflOff.dex) = readPubkey s (L.dataPtr i9 + PflOff.dex) ∧
    readPubkey t (L.dataPtr i9 + PflOff.owner) = readPubkey s (L.dataPtr i9 + PflOff.owner) ∧
    readPubkey t (L.dataPtr i9 + PflOff.matcherCtx) = readPubkey s (L.dataPtr i9 + PflOff.matcherCtx) ∧
    ((∀ x : Ptr, inSpanNat (L.slotPtr i9) (88 + L.origLen i9) x → t.mem x = s.mem x) ∨
      ∃ cs cs' specs, AbstractVaultQueueCpiLiqPost.CoreOp12TakeoverCert cs cs' specs) ∧
    (∀ i : ι, t.readU64 (L.lamportsPtr i + 8) = s.readU64 (L.lamportsPtr i + 8)) ∧
    (∀ i : ι, readPubkey t (AccountView.keyPtr (L.slotPtr i)) =
      readPubkey s (AccountView.keyPtr (L.slotPtr i))) ∧
    StackStep s t 1928 ∧ t.cpiHandler = s.cpiHandler ∧
    t.callerSlotPrivileges = s.callerSlotPrivileges := by
  have hBase : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64),
      ∃ i, s.readU64 (accs + k) = L.slotPtr i := fun k hk =>
    hMap _ (List.mem_append_left _ (List.mem_map_of_mem (f := fun k => s.readU64 (accs + k)) hk))
  have hWin : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64),
      AccWindow (s.readU64 (accs + k)) := by
    intro k hk
    obtain ⟨i, hiEq⟩ := hBase k hk
    rw [hiEq]
    have hF := L.fits i
    exact ⟨L.above i, by omega⟩
  obtain ⟨buf, u, wire, call, scratch, hOp, hBuf⟩ :=
    takeover_liquidate_payload_wire room hi hWin trailing trailLength trailPath run
  have hStLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  obtain ⟨hF9, hD9, hAb9, hAb0⟩ : _ ∧ _ ∧ _ ∧ _ := ⟨L.fits i9, L.dataPtr_toNat i9, L.above i9, L.above i0⟩
  let cArgs : CpiCallArgs := ⟨buf, buf + 440, 9 + count, buf + 1856 + 56, 1⟩
  let inv := cArgs.inv u
  have hWireInfos : inv.infos = expectedCpiInfosList s (buf + 440) (tkBaseViews s accs ++ trails) := wire.infos
  have hWireMetas : decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat =
      expectedCpiMetasList (tkBaseEntries s accs ++ trails.map (fun a => (a, 0, 0))) := wire.metas
  have hBindAll : ∀ info ∈ inv.infos, ∃ k, L.Binds info k ∧ info.dataLen.toNat ≤ L.origLen k := by
    rw [hWireInfos]
    intro info hIn
    obtain ⟨k, hb, he⟩ := expectedCpiInfos_bind hLens wire.infosEnd hMap info hIn
    exact ⟨k, hb, Nat.le_of_eq he⟩
  have hInj : ∀ a ∈ inv.infos, ∀ b ∈ inv.infos, ∀ k, L.Binds a k → L.Binds b k → a = b := by
    rw [hWireInfos]
    exact expectedCpiInfos_inj_of_nodup hNd hMap
  have hKeyU (i : ι) : readPubkey u (AccountView.keyPtr (L.slotPtr i)) =
      readPubkey s (AccountView.keyPtr (L.slotPtr i)) := by
    have hF := L.fits i
    have hAi := L.above i
    have hKP : (AccountView.keyPtr (L.slotPtr i)).toNat = (L.slotPtr i).toNat + 8 :=
      u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    exact readPubkey_eq_of_memEqRange (by omega) fun x ⟨_, _⟩ => wire.above x (by omega)
  have hProgU : isProgInv percProgId u.mem inv := by
    unfold isProgInv
    rw [wire.programPtr]
    have hKP : (AccountView.keyPtr perc).toNat = perc.toNat + 8 :=
      u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    have hEq : readPubkey u (AccountView.keyPtr perc) = percProgId :=
      (readPubkey_eq_of_memEqRange (by omega) fun x ⟨_, _⟩ => wire.above x (by omega)).trans hProg
    simp only [memReadU64_eq_readU64]
    exact ⟨congrArg Pubkey.w0 hEq, congrArg Pubkey.w1 hEq,
      congrArg Pubkey.w2 hEq, congrArg Pubkey.w3 hEq⟩
  let mi := expectedCpiInfo s (buf + 440 + 392) (L.slotPtr i9)
  have hP : buf + 440 + 392 = buf + 440 + 56 + 56 + 56 + 56 + 56 + 56 + 56 := by
    simp only [u64_add_assoc]
    rfl
  have hMiMem : mi ∈ inv.infos := by
    rw [hWireInfos]
    simp [mi, hP, tkBaseViews, expectedCpiInfosList, hPfl]
  have hMiBind : L.Binds mi i9 := by
    obtain ⟨k, hb, _⟩ := hBindAll mi hMiMem
    exact layout_dataPtr_inj hb.2.2.2.1.symm ▸ hb
  have hMiLen : mi.dataLen = PflOff.size := UInt64.toNat_inj.mp (by
    simpa only [mi, expectedCpiInfo, OriginalSlotLayout.lamportsPtr, u64_add_assoc,
      show ABI.accLamportsOffset + 8 = ABI.accDataLenOffset from rfl, hPflLen] using hLens i9)
  have hGeom := takeover_slot7_geom (mem := u.mem) hBindAll hInj hMiMem hMiBind hMiLen
  have hNeBaseIdx (k : Nat) (hk : k < 7) :
      ∃ ik, (tkBaseViews s accs)[k]'(by simp [tkBaseViews]
                                        omega) = L.slotPtr ik ∧ ik ≠ i9 := by
    have hk9 : k < (tkBaseViews s accs).length := by
      simp [tkBaseViews]
      omega
    obtain ⟨ik, hik⟩ := hMap _ (List.mem_append_left trails (List.getElem_mem hk9))
    refine ⟨ik, hik, fun hEq => ?_⟩
    have hNd9 := (List.nodup_append.mp hNd).1
    have h7 : (tkBaseViews s accs)[7]'(by simp [tkBaseViews]) = L.slotPtr i9 := by
      simp [tkBaseViews, hPfl]
    have hNeG := List.pairwise_iff_getElem.mp hNd9 k 7 hk9 (by simp [tkBaseViews]) hk
    exact hNeG ((hik.trans (hEq ▸ rfl)).trans h7.symm)
  have hNeBasePk (k : Nat) (hk : k < 7) :
      readPubkey u (AccountView.keyPtr ((tkBaseViews s accs)[k]'(by simp [tkBaseViews]
                                                                    omega))) ≠
        readPubkey u (AccountView.keyPtr (L.slotPtr i9)) := by
    obtain ⟨ik, hik, hNe⟩ := hNeBaseIdx k hk
    rw [hik, hKeyU ik, hKeyU i9]
    exact hDistinctKeys ik i9 hNe
  have hKeyNe7 : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64),
      readPubkey s (AccountView.keyPtr (s.readU64 (accs + k))) ≠
        readPubkey s (AccountView.keyPtr (s.readU64 (accs + 56))) := by
    have hAt (k : Nat) (hk : k < 7) :
        readPubkey s (AccountView.keyPtr ((tkBaseViews s accs)[k]'(by simp [tkBaseViews]
                                                                      omega))) ≠
          readPubkey s (AccountView.keyPtr (s.readU64 (accs + 56))) := by
      obtain ⟨ik, hik, hNe⟩ := hNeBaseIdx k hk
      rw [hik, hPfl]
      exact hDistinctKeys ik i9 hNe
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨hAt 0 (by decide), hAt 1 (by decide), hAt 2 (by decide), hAt 3 (by decide),
      hAt 4 (by decide), hAt 5 (by decide), hAt 6 (by decide)⟩
  have hMi7 : AbstractInsuranceSpecs.cpiMetaInfo u.mem inv 7 = some mi := by
    unfold AbstractInsuranceSpecs.cpiMetaInfo
    rw [hWireMetas]
    simp only [tkBaseEntries, List.cons_append, expectedCpiMetasList, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.bind_some, hPfl]
    unfold resolveCpiInfo
    rw [hWireInfos]
    simp only [tkBaseViews, List.map, List.cons_append, expectedCpiInfosList, List.find?,
      expectedCpiInfo, expectedCpiMeta, resolveKey, cpiInfoKey, memReadPubkey_eq_readPubkey,
      hPfl, beq_self_eq_true, mi, hP]
    split
    · rename_i hT
      exact False.elim (hNeBasePk 0 (by decide) (by simpa [tkBaseViews] using hT))
    · split
      · rename_i hT
        exact False.elim (hNeBasePk 1 (by decide) (by simpa [tkBaseViews] using hT))
      · split
        · rename_i hT
          exact False.elim (hNeBasePk 2 (by decide) (by simpa [tkBaseViews] using hT))
        · split
          · rename_i hT
            exact False.elim (hNeBasePk 3 (by decide) (by simpa [tkBaseViews] using hT))
          · split
            · rename_i hT
              exact False.elim (hNeBasePk 4 (by decide) (by simpa [tkBaseViews] using hT))
            · split
              · rename_i hT
                exact False.elim (hNeBasePk 5 (by decide) (by simpa [tkBaseViews] using hT))
              · split
                · rename_i hT
                  exact False.elim (hNeBasePk 6 (by decide) (by simpa [tkBaseViews] using hT))
                · rfl
  have hOwn7 : memEq32 u.mem mi.ownerPtr inv.progKeyPtr = true := by
    rw [memEq32_iff_memReadPubkey, wire.programPtr]
    simp only [memReadPubkey_eq_readPubkey, mi, expectedCpiInfo]
    have hO9 := L.ownerPtr_toNat i9
    have hKP : (AccountView.keyPtr perc).toNat = perc.toNat + 8 := u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    exact ((readPubkey_eq_of_memEqRange (by omega) fun x ⟨_, _⟩ => wire.above x (by omega)).trans hPflOwn).trans
      ((readPubkey_eq_of_memEqRange (by omega) fun x ⟨_, _⟩ => wire.above x (by omega)).trans hProg).symm
  have hLen9 : 9 ≤ (decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat).length := by
    rw [hWireMetas]
    simp [tkBaseEntries, expectedCpiMetasList]
  obtain ⟨hNd7, hSz7⟩ := takeover_liq_nd7_sz7 hWireMetas hMi7 rfl hMiLen hNeBasePk
  have hV0Out := takeover_liq_v0_out (u := u) hWireInfos hMap hNot0 hBindAll
  have hAuthU : u.cpiHandler = calleeLinkedProgramCpiHandler percProgId Core.dispatch defaultCpiHandler :=
    scratch.handler.trans hAuth
  have hOpU : u.mem inv.dataPtr = IxOp.liquidate := wire.dataPtr ▸ hOp
  have hAt {z z' : SvmState} (h : ∀ x : Ptr, inSpanNat (L.slotPtr i9) (88 + L.origLen i9) x → z.mem x = z'.mem x)
      (off w : Ptr) (hO : off.toNat + w.toNat ≤ PflOff.size.toNat) :
      (L.dataPtr i9 + off).toNat + w.toNat ≤ 2 ^ 64 ∧ memEqRange z.mem z'.mem (L.dataPtr i9 + off) w := by
    have hAdd := u64_add_toNat_noWrap (a := L.dataPtr i9) (b := off) (by omega)
    exact ⟨by omega, fun x ⟨_, _⟩ => h x ⟨by omega, by omega⟩⟩
  have hCore : (∀ x : Ptr, inSpanNat (L.slotPtr i0) (88 + L.origLen i0) x → t.mem x = u.mem x) ∧
      readPubkey t (L.ownerPtr i9) = percProgId ∧ t.readU64 (L.lamportsPtr i9 + 8) = PflOff.size ∧
      t.readU32 (L.dataPtr i9 + PflOff.magic) = u.readU32 (L.dataPtr i9 + PflOff.magic) ∧
      readPubkey t (L.dataPtr i9 + PflOff.dex) = readPubkey u (L.dataPtr i9 + PflOff.dex) ∧
      readPubkey t (L.dataPtr i9 + PflOff.owner) = readPubkey u (L.dataPtr i9 + PflOff.owner) ∧
      readPubkey t (L.dataPtr i9 + PflOff.matcherCtx) = readPubkey u (L.dataPtr i9 + PflOff.matcherCtx) ∧
      ((∀ x : Ptr, inSpanNat (L.slotPtr i9) (88 + L.origLen i9) x → t.mem x = u.mem x) ∨
        ∃ cs cs' specs, AbstractVaultQueueCpiLiqPost.CoreOp12TakeoverCert cs cs' specs) := by
    cases hAw : cpiMetaAllowsWrite u.mem inv mi
    · have hPres0 := takeover_liq_noWrite_pres call hBindAll (fun info hIn hB0 => by
        obtain ⟨v, hv, hvd⟩ := expectedCpiInfos_mem_dataPtr (hWireInfos ▸ hIn)
        obtain ⟨iv, rfl⟩ := hMap v hv
        exact False.elim (hNot0 (layout_dataPtr_inj (i := iv) (j := i0) (hvd.symm.trans hB0.2.2.2.1) ▸ hv)))
      have hPres9 := takeover_liq_noWrite_pres call hBindAll (fun info hIn hB9 =>
        (hInj info hIn mi hMiMem i9 hB9 hMiBind) ▸ hAw)
      obtain ⟨hO9, hL9⟩ : _ ∧ _ := ⟨L.ownerPtr_toNat i9, L.lamportsPtr_toNat i9⟩
      have hL98 : (L.lamportsPtr i9 + 8).toNat = (L.lamportsPtr i9).toNat + 8 :=
        u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
      have hW : (8 : UInt64).toNat = 8 ∧ (32 : UInt64).toNat = 32 := ⟨rfl, rfl⟩
      have hTU := hAt hPres9
      exact ⟨hPres0,
        (readPubkey_eq_of_memEqRange (by omega) fun x ⟨_, _⟩ => hPres9 x ⟨by omega, by omega⟩).trans
          ((readPubkey_eq_of_memEqRange (by omega) fun x ⟨_, _⟩ => wire.above x (by omega)).trans hPflOwn),
        (readU64_eq_of_memEqRange (by omega) fun x ⟨_, _⟩ => hPres9 x ⟨by omega, by omega⟩).trans
          ((readU64_eq_of_memEqRange (by omega) fun x ⟨_, _⟩ => wire.above x (by omega)).trans
            (UInt64.toNat_inj.mp ((hLens i9).trans hPflLen))),
        (hTU PflOff.magic 4 (by decide)).elim readU32_eq_of_memEqRange,
        (hTU PflOff.dex 32 (by decide)).elim readPubkey_eq_of_memEqRange,
        (hTU PflOff.owner 32 (by decide)).elim readPubkey_eq_of_memEqRange,
        (hTU PflOff.matcherCtx 32 (by decide)).elim readPubkey_eq_of_memEqRange, Or.inl hPres9⟩
    · obtain ⟨_, hV0, hOwnT, hLenT, hMagT, hDexT, hOwnPT, hCtxT, cs, cs', hCert⟩ :=
        authenticCpi_sysInvoke_takeover hAuthU call.run hProgU wire.dataLen hOpU hMi7 hAw hOwn7
          hLen9 hNd7 hGeom hV0Out
      exact ⟨hV0, hOwnT, hLenT, hMagT, hDexT, hOwnPT, hCtxT, Or.inr ⟨cs, cs', _, hCert⟩⟩
  obtain ⟨hV0, hOwnT, hLenT, hMagT, hDexT, hOwnPT, hCtxT, hLiqCert⟩ := hCore
  obtain ⟨_, _, hLensT, hKeysT, _⟩ := takeover_liq_cpi_headers (L := L) hAuth room hi hPercAb hProg
    hBase
    trailing trailLength trailPath (fun a ha => hMap a (List.mem_append_right _ ha)) hLens hKeyNe7 run
  have hSp := call.frame.stack
  unfold StackStep at hSp
  rw [scratch.sp] at hSp
  have hMetaC := sysInvokeSignedC_meta call.run
  have hUS := hAt (z := u) (z' := s) fun x ⟨_, _⟩ => wire.above x (by omega)
  exact ⟨fun x hx => (hV0 x hx).trans (wire.above x (by unfold inSpanNat at hx
                                                        omega)),
    hOwnT, hLenT, hMagT.trans ((hUS PflOff.magic 4 (by decide)).elim readU32_eq_of_memEqRange),
    hDexT.trans ((hUS PflOff.dex 32 (by decide)).elim readPubkey_eq_of_memEqRange),
    hOwnPT.trans ((hUS PflOff.owner 32 (by decide)).elim readPubkey_eq_of_memEqRange),
    hCtxT.trans ((hUS PflOff.matcherCtx 32 (by decide)).elim readPubkey_eq_of_memEqRange),
    hLiqCert.imp (fun h x hx => (h x hx).trans (wire.above x (by unfold inSpanNat at hx
                                                                 omega))) id,
    fun i => UInt64.toNat_inj.mp ((hLensT i).trans (hLens i).symm), hKeysT, ⟨by omega, by omega⟩,
    hMetaC.1.trans scratch.handler, hMetaC.2.trans scratch.privileges⟩

end Percolator.Verify.AbstractVaultQueueCpiTakeoverGeom

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultQueueCpiTakeoverGeom."
