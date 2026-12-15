import Percolator.Verify.TypedVaultWithdrawFull

/-! Immediate withdrawals on a book with no active legs. Instantiating both
    scratch budgets at zero gives the 80 byte prefix and 136 byte call site. -/
namespace Percolator.Verify.AbstractVaultWithdrawFlat
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open Percolator Percolator.PercolatorVault LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem inAccMem_sub)
open Percolator.Verify.TypedReduceOnlyForward Percolator.Verify.TypedReduceOnlyForwardStep
open Percolator.Verify.TypedVaultWithdrawExists Percolator.Verify.TypedVaultWithdrawCpi
open Percolator.Verify.TypedVaultWithdrawFinal
open Percolator.Verify.TypedVaultWithdrawFull

theorem toTrail {a : Accs} {bump : UInt8} {s : SvmState} (h : CpiMemH a bump s) :
    CpiMemHTrail a [] bump s :=
  ⟨h.nodup, h.wDex, h.wPfl, h.wDest, h.wDexV, by simp, trivial, h.pdaEq, h.offCurve, h.link,
    ⟨h.geom.span, h.geom.lenMax, h.geom.pFit, h.geom.dFit, h.geom.vFit⟩⟩

theorem frame {a : Accs} {bump : UInt8} {s P : SvmState} {W : Ptr → Prop} (h : CpiMemH a bump s)
    (f : MemStackOr s P W) (pl : Plain s P) (mem : ∀ x ∈ Hdrs a, inAccMem x 88)
    (av : ∀ x ∈ Hdrs a, CpiBufAuto.Avoids x 88 W) : CpiMemH a bump P := by
  have t := (toTrail h).frame f pl mem av
  exact ⟨t.nodup, t.wDex, t.wPfl, t.wDest, t.wDexV, t.pdaEq, t.offCurve, t.link,
    ⟨t.geom.span, t.geom.lenMax, t.geom.pFit, t.geom.dFit, t.geom.vFit⟩⟩

private theorem emptyTrail (prog accs : Ptr) (op : UInt8) (amount vk : UInt64) (bump : UInt8) (cursor : Ptr) :
    cpiVaultTransfer7 prog accs op amount vk bump 1 cursor 0 =
      cpiVaultTransfer7 prog accs op amount vk bump 1 (trailStartOf []) (UInt64.ofNat ([] : List AccountView).length) :=
  funext fun s => (body_shape prog accs op amount vk bump cursor s).trans
    (body_shape prog accs op amount vk bump (trailStartOf []) s).symm

theorem cpiVaultTransfer7_committed_exists {s : SvmState}
    {percProg dex vaultPfl pda destTok mint dexVault tokProg : AccountView} {accs7 vk : Ptr}
    {amount : UInt64} {bump : UInt8} {ts : AccountView}
    (table : s.readU64 (accs7 + 0) = dex ∧ s.readU64 (accs7 + 8) = vaultPfl ∧ s.readU64 (accs7 + 16) = pda ∧
      s.readU64 (accs7 + 24) = destTok ∧ s.readU64 (accs7 + 32) = mint ∧ s.readU64 (accs7 + 40) = dexVault ∧
      s.readU64 (accs7 + 48) = tokProg)
    (room : StackRoom s 1208) (bufNz : (1208 : UInt64) < s.stackSp)
    (mems : ∀ a ∈ [dex, vaultPfl, pda, destTok, mint, dexVault, tokProg], inAccMem a 88)
    (mProg : inAccMem percProg 88)
    (callerSlots : ∀ a ∈ [dex, vaultPfl, pda, destTok, mint, dexVault, tokProg], CallerAccount s a)
    (nodup : ([dex, vaultPfl, pda, destTok, mint, dexVault, tokProg].map (accKey s)).Nodup)
    (wDex : SplTokenSpecs.accCallerWritable s dex = true) (wPfl : SplTokenSpecs.accCallerWritable s vaultPfl = true)
    (wDest : SplTokenSpecs.accCallerWritable s destTok = true)
    (wDexV : SplTokenSpecs.accCallerWritable s dexVault = true)
    (vkHi : STACK_MEM_HI.toNat ≤ vk.toNat) (vkNW : vk.toNat + 32 ≤ 2 ^ 64)
    (callerLen : s.callerProgramId.length = 32)
    (pdaEq : pdaDerive (pda3SeedsBytes TAG_PV_AUTH (readPubkey s vk) bump) s.callerProgramId =
      pubkeyToBytes (accKey s pda))
    (offCurve : ConcreteIsOffCurvePda (accKey s pda))
    (noBase : s.cpiBaselineMem = none)
    (link : s.linkedCalleeProgs.contains (pubkeyToBytes (accKey s percProg)) = true)
    (G : VtGeom s dex vaultPfl pda destTok mint dexVault tokProg)
    (C : CoreVaultWithdrawPaymentContract s percProg dex vaultPfl pda destTok mint dexVault tokProg amount) :
    ∃ sPost, cpiVaultTransfer7 percProg accs7 IxOp.withdrawCollateral amount vk bump 1 ts 0 s = .ok () sPost ∧
      splBalance sPost destTok = splBalance s destTok + amount ∧
      splBalance sPost dexVault = splBalance s dexVault - amount ∧
      (splBalance s destTok).toNat + amount.toNat < 2 ^ 64 ∧
      amount.toNat ≤ (splBalance s dexVault).toNat ∧
      GateWords sPost.readU64 (AccountView.dataPtr vaultPfl) ∧
      MemStackOr s sPost (CpiFoot s [dex, vaultPfl, pda, destTok, mint, dexVault, tokProg]) := by
  obtain ⟨v, run, d, b, dn, bn, gate, frame, _⟩ :=
    cpiVaultTransfer7_trail_committed_exists (mkts := []) table (by decide) room bufNz mems mProg callerSlots
      nodup wDex wPfl wDest wDexV (by simp) trivial vkHi vkNW callerLen pdaEq offCurve noBase link
      ⟨G.span, G.lenMax, G.pFit, G.dFit, G.vFit⟩ C
  rw [emptyTrail]
  exact ⟨v, run, d, b, dn, bn, gate, frame⟩

theorem hwCpi_run (a : Accs) (pay mk : UInt64) (u : SvmState) (hp : pay > 0) (room : StackRoom u 1300)
    (mem : ∀ x ∈ Hdrs a, inAccMem x 88) (mV : inAccMem (AccountView.dataPtr a.vault) PvOff.size.toNat)
    (callerSlots : ∀ x ∈ Seven a, CallerAccount u x)
    (H : CpiMemH a (u.readU8 (AccountView.dataPtr a.vault + PvOff.pdaBump)) u)
    (callerLen : u.callerProgramId.length = 32) (noBase : u.cpiBaselineMem = none)
    (C : ∀ P, MemStackOr u P (fun _ => False) → Plain u P → P.stackSp = u.stackSp - 56 →
      CoreVaultWithdrawPaymentContract P a.percProg a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault
        a.tokProg pay) :
    ∃ v, hwCpi a pay mk 0 u = .ok () v ∧ splBalance v a.destTok = splBalance u a.destTok + pay ∧
      splBalance v a.dexVault = splBalance u a.dexVault - pay ∧
      (splBalance u a.destTok).toNat + pay.toNat < 2 ^ 64 ∧
      pay.toNat ≤ (splBalance u a.dexVault).toNat ∧
      MemStackOr u v (CpiFoot u (Seven a)) := by
  obtain ⟨v, run, d, b, dn, bn, _, _, frame, _⟩ :=
    hwCpi_trail_run a [] pay u hp (by decide) room mem mV callerSlots (toTrail H) callerLen noBase C
  refine ⟨v, ?_, d, b, dn, bn, frame⟩
  rw [hwCpi_eq a pay mk 0 u hp, emptyTrail]
  rwa [hwCpi_eq a pay _ _ u hp] at run

theorem immediateQueue {a : Accs} {ix : LeanSVM.ByteSlice} {s : SvmState}
    (hz : s.readU64 (a.vault.dataPtr + PvOff.withdrawDelaySlots) = 0) : QueueHyp a ix s.slot s := by
  constructor
  all_goals simp [hz]

theorem handleWithdrawVault_flat_cps (input : Ptr) (a : Accs) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (s : SvmState) {P : SvmState → Prop} (hdr : Hdr input a ix progId s) (room : StackRoom s 600)
    (align : s.stackSp.toNat % 8 = 0) (lay : Lay a ix) (nh : NavHyp a ix s.slot s) (fh : FreshHyp a s)
    (h : B1Hyp a ix (capOf a s) s)
    (T : ∀ r u, r.toNat = floorMulDiv (s.readU64 (ix.ptr + 1)).toNat (capOf a s).toNat
        (s.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)).toNat →
      PreCpi a (s.readU64 (ix.ptr + 1)) (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares))
        (s.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)) (Wall a) 80 s u →
      u.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares) =
        s.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares) -
          (if s.readU64 (ix.ptr + 1) ≥ s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
            then s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
            else s.readU64 (ix.ptr + 1)) →
      ∃ v, hwCpi a r 0 0 u = .ok () v ∧ P v) :
    ∃ v, handleWithdrawVault input s = .ok () v ∧ P v := by
  refine withdrawPrefix input a [] ix progId s (AbstractVaultWithdrawMarket.flat lay fh h) (q := 0)
    (Or.inr h.hdel) hdr (room.mono (by decide)) align lay nh ⟨h.hb, h.fitL, h.fit⟩ (immediateQueue h.hdel)
    fun live u eq pc hp => ?_
  simp only [expectedPayoutOf, h.hdel, beq_self_eq_true, ↓reduceIte]
  exact T live u eq ⟨pc.frame, pc.plain, pc.step, pc.tot, pc.rqf.1⟩ hp

theorem handleWithdrawVault_flat_zero_exists (input : Ptr) (a : Accs) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (s : SvmState) (hdr : Hdr input a ix progId s) (room : StackRoom s 600) (align : s.stackSp.toNat % 8 = 0)
    (lay : Lay a ix) (nh : NavHyp a ix s.slot s) (fh : FreshHyp a s) (h : B1Hyp a ix (capOf a s) s)
    (hz : capOf a s = 0 ∨ floorMulDiv (s.readU64 (ix.ptr + 1)).toNat (capOf a s).toNat
      (s.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)).toNat = 0) :
    ∃ u, handleWithdrawVault input s = .ok () u ∧ MemStackOr s u (Wall a) ∧
      u.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares) =
        s.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares) - s.readU64 (ix.ptr + 1) ∧
      u.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares) =
        s.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares) -
          (if s.readU64 (ix.ptr + 1) ≥ s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
            then s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
            else s.readU64 (ix.ptr + 1)) ∧
      RecFactsV a (s.readU64 (ix.ptr + 1)) (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares)) s u := by
  refine handleWithdrawVault_flat_cps input a ix progId s hdr room align lay nh fh h fun r u hr pc hp => ?_
  have r0 : r = 0 := UInt64.toNat_inj.mp (by
    rw [hr]
    rcases hz with h0 | h0
    · simp [h0, floorMulDiv]
    · exact h0)
  subst r0
  exact ⟨u, cpi_zero a 0 0 u (fit_wall a ix lay s u pc.frame h.fit), pc.frame, pc.tot, hp, pc.rcf⟩

theorem handleWithdrawVault_flat_exists (input : Ptr) (a : Accs) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (s : SvmState) (hdr : Hdr input a ix progId s) (room : StackRoom s 2000) (align : s.stackSp.toNat % 8 = 0)
    (lay : Lay a ix) (nh : NavHyp a ix s.slot s) (fh : FreshHyp a s) (h : B1Hyp a ix (capOf a s) s)
    (BH : BalHyps a) (PH : 0 < (payoutOf a ix s).toNat → PayHyps a ix s)
    (C : 0 < (payoutOf a ix s).toNat → PayContract a ix s) :
    ∃ v, handleWithdrawVault input s = .ok () v ∧
      WithdrawPost a ix s v (fun x => Wall a x ∨ CpiFoot s (Seven a) x) := by
  have eq := payoutOfFull_flat_eq a ix s h.hdel
  obtain ⟨v, hv, fr, t, p, r, d, b, dn, bn, _⟩ :=
    settleWithdrawal input a [] ix progId s (AbstractVaultWithdrawMarket.flat lay fh h) (q := 0)
      (Or.inr h.hdel) (by decide) hdr room align lay nh ⟨h.hb, h.fitL, h.fit⟩ (immediateQueue h.hdel) BH
      (fun hp => by
        rw [eq] at hp
        have x := PH hp
        exact ⟨by decide, x.mem, x.slots, toTrail x.mems, x.callerLen, x.noBase, x.avW, x.avF⟩)
      (fun hp => by
        rw [eq] at hp ⊢
        exact C hp)
  rw [eq] at d b dn bn
  exact ⟨v, hv, fr, t, p, r.1, d, b, dn, bn⟩

theorem handleWithdrawVault_flat_pos_exists (input : Ptr) (a : Accs) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (s : SvmState) (hdr : Hdr input a ix progId s) (room : StackRoom s 2000) (align : s.stackSp.toNat % 8 = 0)
    (lay : Lay a ix) (nh : NavHyp a ix s.slot s) (fh : FreshHyp a s) (h : B1Hyp a ix (capOf a s) s)
    (hpos : 0 < (payoutOf a ix s).toNat) (BH : BalHyps a) (PH : PayHyps a ix s) (C : PayContract a ix s) :
    ∃ v, handleWithdrawVault input s = .ok () v ∧
      WithdrawPost a ix s v (fun x => Wall a x ∨ CpiFoot s (Seven a) x) := by
  have _ := hpos
  exact handleWithdrawVault_flat_exists input a ix progId s hdr room align lay nh fh h BH
    (fun _ => PH) (fun _ => C)

end Percolator.Verify.AbstractVaultWithdrawFlat

namespace Percolator.Verify.TypedVaultWithdrawFinal
export Percolator.Verify.AbstractVaultWithdrawFlat
  (hwCpi_run handleWithdrawVault_flat_exists handleWithdrawVault_flat_pos_exists)
namespace CpiMemH
export Percolator.Verify.AbstractVaultWithdrawFlat (frame)
end CpiMemH
end Percolator.Verify.TypedVaultWithdrawFinal

namespace Percolator.Verify.TypedVaultWithdrawCpi
export Percolator.Verify.AbstractVaultWithdrawFlat (cpiVaultTransfer7_committed_exists)
end Percolator.Verify.TypedVaultWithdrawCpi

namespace Percolator.Verify.TypedVaultWithdrawExists
export Percolator.Verify.AbstractVaultWithdrawFlat (handleWithdrawVault_flat_cps handleWithdrawVault_flat_zero_exists)
end Percolator.Verify.TypedVaultWithdrawExists

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultWithdrawFlat."
