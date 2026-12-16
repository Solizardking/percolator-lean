import Percolator.OracleAdapter
import LeanSVM.Verify
import LeanSVM.Verify.Hygiene

/-!
The staged Core `UpdateOracle` CPI of `OracleAdapter` Op 1 (Issue #176).

`invoke_spec` runs `invokeOracleUpdate` backwards from a successful result: it exposes the syscall state `v`
(after the 18-byte instruction, the two metas, the two infos, the header and the PDA seed table were
written), the marshalled wire `CpiInvokeSpec`, the successful `sysInvokeSignedC`, the fact that `v` is the
entry state with new memory and stack pointer only, and the opcode byte of the instruction.
-/
namespace Percolator.Verify.AbstractOracleLinkedInvoke

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.CPI LeanSVM.Verify.CpiStaging Percolator OracleAdapter WireAuto.CpiBufAuto

/-- `t` is `s` with new memory that differs only inside `W`. -/
def Wr (W : Ptr → Prop) (s t : SvmState) : Prop :=
  (∃ m, t = { s with mem := m }) ∧ ∀ x, ¬ W x → t.mem x = s.mem x

theorem Wr.trans {W : Ptr → Prop} {s u t : SvmState} (h : Wr W s u) (g : Wr W u t) : Wr W s t := by
  obtain ⟨⟨m, rfl⟩, hm⟩ := h
  obtain ⟨⟨m', rfl⟩, hm'⟩ := g
  exact ⟨⟨m', rfl⟩, fun x hx => (hm' x hx).trans (hm x hx)⟩

theorem wr_u8 {W : Ptr → Prop} {p off : Ptr} {v : UInt8} {s t : SvmState}
    (run : storeU8 p off v s = .ok () t) (hW : ∀ x, WSpan (p + off) 1 x → W x) : Wr W s t := by
  unfold storeU8 rawStoreU8 at run
  cases run
  exact ⟨⟨_, rfl⟩, fun x hx => mem_writeU8_of_not_wspan s v fun h => hx (hW x h)⟩

theorem wr_u32 {W : Ptr → Prop} {p off : Ptr} {v : UInt32} {s t : SvmState}
    (run : storeU32 p off v s = .ok () t) (hW : ∀ x, WSpan (p + off) 4 x → W x) : Wr W s t := by
  unfold storeU32 rawStoreU32 at run
  cases run
  exact ⟨⟨_, rfl⟩, fun x hx => mem_writeU32_of_not_wspan s v fun h => hx (hW x h)⟩

theorem wr_u64 {W : Ptr → Prop} {p off v : Ptr} {s t : SvmState}
    (run : storeU64 p off v s = .ok () t) (hW : ∀ x, WSpan (p + off) 8 x → W x) : Wr W s t := by
  unfold storeU64 rawStoreU64 at run
  cases run
  exact ⟨⟨_, rfl⟩, fun x hx => mem_writeU64_of_not_wspan s v fun h => hx (hW x h)⟩

theorem sh1 {b c x : Ptr} {k N : Nat} (h : WSpan (b + c) k x) (hle : c.toNat + k ≤ N) : WSpan b N x :=
  h.of_shift.mono hle

theorem sh2 {b c d x : Ptr} {k N : Nat} (h : WSpan (b + c + d) k x) (hle : c.toNat + (d.toNat + k) ≤ N) :
    WSpan b N x := h.of_shift.of_shift.mono hle

/-- The PDA seed table writer returns `sbuf + 56` and writes only inside `[sbuf, sbuf + 72)`. -/
theorem seeds_wr {sbuf key ret : Ptr} {bump : UInt8} {s t : SvmState}
    (run : writeOracPdaSeeds sbuf key bump s = .ok ret t) : ret = sbuf + 56 ∧ Wr (WSpan sbuf 72) s t := by
  unfold writeOracPdaSeeds at run
  obtain ⟨_, s1, h1, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, s2, h2, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, s3, h3, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, s4, h4, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, s5, h5, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, s6, h6, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, s7, h7, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, s8, h8, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, s9, h9, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, s10, h10, run⟩ := (bind_ok_iff ..).mp run
  cases run
  refine ⟨rfl, ?_⟩
  exact (wr_u32 h1 fun x h => sh1 h (by decide)).trans <| (wr_u8 h2 fun x h => sh1 h (by decide)).trans <|
    (wr_u64 h3 fun x h => sh2 h (by decide)).trans <| (wr_u64 h4 fun x h => sh2 h (by decide)).trans <|
    (wr_u64 h5 fun x h => sh2 h (by decide)).trans <| (wr_u64 h6 fun x h => sh2 h (by decide)).trans <|
    (wr_u64 h7 fun x h => sh2 h (by decide)).trans <| (wr_u64 h8 fun x h => sh2 h (by decide)).trans <|
    (wr_u64 h9 fun x h => sh2 h (by decide)).trans (wr_u64 h10 fun x h => sh2 h (by decide))

theorem ne_of_shift {b c x : Ptr} {k : Nat} (h : WSpan (b + c) k x) (hc : 0 < c.toNat)
    (hk : c.toNat + k ≤ 2 ^ 64) : x ≠ b := by
  rintro rfl
  unfold WSpan at h
  have := x.toNat_lt
  have := c.toNat_lt
  rw [UInt64.toNat_add] at h
  omega

/-- The CPI buffer layout of `invokeOracleUpdate` at scratch base `buf`. -/
def orcLayout (buf : Ptr) (mkt orac : AccountView) : CpiBufLayout :=
  ⟨buf, buf + 40, buf + 72, [(mkt, 1, 0), (orac, 0, 1)], [mkt, orac], buf + 208 + 56, 1⟩

theorem invoke_spec {u t : SvmState} {adp mkt orac perc : AccountView} {newP fe : UInt64} {fs : UInt8}
    (room : StackRoom u 280) (nz : (280 : UInt64) < u.stackSp)
    (mM : inAccMem mkt 88) (mO : inAccMem orac 88)
    (run : invokeOracleUpdate adp mkt orac perc newP fs fe u = .ok () t) :
    let buf := u.stackSp - 280
    let L := orcLayout buf mkt orac
    ∃ v, CpiInvokeSpec u v L.call perc ⟨buf + 184, 18⟩ L.entries L.views ∧
      sysInvokeSignedC L.call.ixPtr L.call.infosPtr L.call.infosLen L.call.seedsPtr L.call.seedsLen v = .ok 0 t ∧
      v.linkedCalleeProgs = u.linkedCalleeProgs ∧ v.txDataAllocated = u.txDataAllocated ∧
      v.mem (buf + 184) = IxOp.updateOracle := by
  intro buf L
  have bg : CpiScratchBudget u 280 buf := CpiScratchBudget.of_room room nz
  obtain ⟨alloc, _, sc0⟩ := CpiScratchBudget.alloc_frame_eq (reserve := 280) rfl room nz (rfl : _ = buf)
  have hB : buf.toNat + 280 = u.stackSp.toNat := by
    rw [bg.bNat]
    exact Nat.sub_add_cancel room.1
  have hHi := room.2
  have hStH : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hO1 (k : UInt64) (hk : k.toNat ≤ 280) : (buf + k).toNat = buf.toNat + k.toNat :=
    u64_add_toNat_noWrap (by omega)
  have hO2 (k j : UInt64) (hk : k.toNat + j.toNat ≤ 280) : (buf + k + j).toNat = buf.toNat + k.toNat + j.toNat := by
    rw [u64_add_toNat_noWrap (by
      rw [hO1 k (by omega)]
      omega), hO1 k (by omega)]
  unfold invokeOracleUpdate at run
  obtain ⟨b0, s1, hA, run⟩ := (bind_ok_iff ..).mp run
  rw [alloc] at hA
  cases hA
  obtain ⟨_, d1, hd1, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, d2, hd2, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, d3, hd3, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, d4, hd4, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, m1, hm1, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, m2, hm2, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, i1, hi1, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, i2, hi2, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, x, hx, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨bump, x', hbump, run⟩ := (bind_ok_iff ..).mp run
  cases hbump
  obtain ⟨sa, v, hseed, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, hWr⟩ := seeds_wr hseed
  have bd (k j : UInt64) (a b w : Nat) (ha : k.toNat = a) (hb : j.toNat = b) (h : a + b + w ≤ 280) :
      buf.toNat ≤ (buf + k + j).toNat ∧ (buf + k + j).toNat + w ≤ u.stackSp.toNat := by
    rw [hO2 k j (by omega), ha, hb]
    omega
  have sc1 := sc0.step_storeU8 (bd 184 0 184 0 1 rfl rfl (by decide)) hd1
  have sc2 := sc1.step_storeU64 (bd 184 1 184 1 8 rfl rfl (by decide)) hd2
  have sc3 := sc2.step_storeU8 (bd 184 9 184 9 1 rfl rfl (by decide)) hd3
  have sc4 := sc3.step_storeU64 (bd 184 10 184 10 8 rfl rfl (by decide)) hd4
  have hM : writeMetasList L.metasPtr L.entries d4 = .ok () m2 :=
    (bind_ok_iff ..).mpr ⟨(), m1, hm1, (bind_ok_iff ..).mpr ⟨(), m2, hm2, rfl⟩⟩
  have hI : writeInfosList L.infosPtr L.views m2 = .ok () i2 :=
    (bind_ok_iff ..).mpr ⟨(), i1, hi1, (bind_ok_iff ..).mpr ⟨(), i2, hi2, rfl⟩⟩
  have hX : CPI.writeInstruction L.ixPtr perc.keyPtr L.metasPtr (UInt64.ofNat L.entries.length)
      (buf + 184) 18 i2 = .ok () x := hx
  have e40 := hO1 40 (by decide)
  have e72 := hO1 72 (by decide)
  have e208 := hO1 208 (by decide)
  have n40 : (40 : UInt64).toNat = 40 := rfl
  have n72 : (72 : UInt64).toNat = 72 := rfl
  have n208 : (208 : UInt64).toNat = 208 := rfl
  have fit : L.Fits buf u.stackSp := by
    refine ⟨?_, ?_, ?_, hHi, ?_, ?_, ?_, (by decide : 2 ≤ 255), (by decide : 2 ≤ 255)⟩
    all_goals
      simp only [L, orcLayout, List.length_cons, List.length_nil]
      omega
  have wins : ∀ a ∈ L.views, AccWindow a := fun a ha => by
    simp only [L, orcLayout, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact AccWindow.of_inAccMem88 mM
    · exact AccWindow.of_inAccMem88 mO
  obtain ⟨wire, _, scX, wMem⟩ := bg.marshal_metasFirst_within (L := L) (wAll := 184) (kM := 40) (kI := 72)
    (wM := 32) (wI := 112) perc ⟨buf + 184, 18⟩ fit sc4 wins rfl rfl rfl rfl rfl (by decide) (by decide)
    (by decide) (by decide) hM hI hX
  have hdr := IxHdrReady.of_write (show buf.toNat + 40 ≤ STACK_MEM_HI.toNat by omega) hX
  have metasR : MetasReady x L.metasPtr L.entries := by
    refine ⟨by
      simp only [L, orcLayout, List.length_cons, List.length_nil]
      omega, ?_⟩
    have hm := wire.metas
    change decodeCpiMetas x.mem (x.readU64 (buf + 8)) (x.readU64 (buf + 16)).toNat = _ at hm
    rw [show x.readU64 (buf + 8) = buf + 40 from hdr.2.2.1, show x.readU64 (buf + 16) = 2 from hdr.2.2.2.1] at hm
    exact hm
  have infosR : InfosReady u x L.infosPtr L.views :=
    ⟨by
      simp only [L, orcLayout, List.length_cons, List.length_nil]
      omega, wire.infos⟩
  have hNW : (buf + 208).toNat + 72 ≤ 2 ^ 64 := by omega
  have hOut (y : Ptr) (hy : y.toNat < buf.toNat + 208) : ¬ WSpan (buf + 208) 72 y := fun h => by
    have := (WSpan.iff_inSpanNat hNW).mp h
    unfold inSpanNat at this
    omega
  obtain ⟨⟨mv, rfl⟩, hmem⟩ := hWr
  have metasV := metasR.preserve (t := { x with mem := mv }) hmem fun y hy => hOut y (by
    simp only [L, orcLayout, List.length_cons, List.length_nil, inSpanNat] at hy
    omega)
  have infosV := infosR.preserve (t := { x with mem := mv }) hmem fun y hy => hOut y (by
    simp only [L, orcLayout, List.length_cons, List.length_nil, inSpanNat] at hy
    omega)
  have hdrV := hdr.preserve (t := { x with mem := mv }) hmem fun y hy => hOut y (by
    have hy' : buf.toNat ≤ y.toNat ∧ y.toNat < buf.toNat + 40 := hy
    omega)
  have scV : CpiScratchFrame buf u.stackSp u { x with mem := mv } :=
    scX.step rfl rfl rfl rfl rfl rfl rfl hmem fun y hy => by
      have := (WSpan.iff_inSpanNat hNW).mp hy
      unfold inSpanNat at this
      omega
  have cfg : CfgKept u x :=
    (CfgKept.writeInstruction hX).trans <| (CfgKept.writeInfosList _ _ hI).trans <|
      (CfgKept.writeMetasList _ _ hM).trans <| (CfgKept.storeU64 hd4).trans <| (CfgKept.storeU8 hd3).trans <|
      (CfgKept.storeU64 hd2).trans ((CfgKept.storeU8 hd1).trans ⟨rfl, rfl, rfl⟩)
  refine ⟨_, CpiInvokeSpec.of_slices scV metasV infosV hdrV, cpi_require_rc0_elim (err := id) run, cfg.2.2,
    scV.txAlloc, ?_⟩
  have e184 := hO1 184 (by decide)
  have n184 : (184 : UInt64).toNat = 184 := rfl
  refine (hmem (buf + 184) (hOut _ (by omega))).trans ((wMem (buf + 184) (by
    unfold inSpanNat
    rw [u64_add_0]
    omega)).trans ?_)
  let Wd : Ptr → Prop := fun y => WSpan (buf + 184) 18 y ∧ y ≠ buf + 184
  have w2 : Wr Wd d1 d2 := wr_u64 hd2 fun y h => ⟨sh1 h (by decide), ne_of_shift h (by decide) (by decide)⟩
  have w3 : Wr Wd d2 d3 := wr_u8 hd3 fun y h => ⟨sh1 h (by decide), ne_of_shift h (by decide) (by decide)⟩
  have w4 : Wr Wd d3 d4 := wr_u64 hd4 fun y h => ⟨sh1 h (by decide), ne_of_shift h (by decide) (by decide)⟩
  rw [(w2.trans (w3.trans w4)).2 _ fun h => h.2 rfl]
  unfold storeU8 rawStoreU8 at hd1
  cases hd1
  rw [u64_add_0]
  exact mem_writeU8_same _ _ _

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOracleLinkedInvoke."
end Percolator.Verify.AbstractOracleLinkedInvoke
