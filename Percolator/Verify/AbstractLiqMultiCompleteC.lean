import Percolator.Verify.AbstractLiqMultiCompleteB

namespace Percolator.Verify.AbstractLiqMultiCompleteC

open LeanSVM Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs AbstractKernelInvPfl
  AbstractLiqMultiExistsA AbstractLiqMultiExistsI AbstractLiqMultiFinalH AbstractLiqMultiCompleteB
  AbstractLiqMultiCompleteB.CoverageWitness

namespace CoverageWitness

private def twoWords : FixtureWords :=
  (.branch 2711 100 (.branch 1353 10000 (.branch 1320 464 (.branch 13 5 (.branch 6 10 (.branch 1 65791 (.branch 0 8
  .empty .empty) (.branch 2 1 .empty .empty)) (.branch 11 136 (.branch 10 1 .empty .empty) (.branch 12 1480934480 .empty
  .empty))) (.branch 1310 65791 (.branch 24 200 (.branch 17 6 .empty .empty) (.branch 28 10 .empty .empty)) (.branch
  1315 10 (.branch 1311 2 .empty .empty) (.branch 1319 1 .empty .empty)))) (.branch 1338 100 (.branch 1331 10000
  (.branch 1322 1 (.branch 1321 1347701581 .empty .empty) (.branch 1323 1 .empty .empty)) (.branch 1335 10 (.branch 1332
  100 .empty .empty) (.branch 1337 200 .empty .empty))) (.branch 1350 1000000 (.branch 1348 1000000 (.branch 1347
  1000000 .empty .empty) (.branch 1349 1000000 .empty .empty)) (.branch 1352 1000000000 (.branch 1351 1000000000 .empty
  .empty) .empty)))) (.branch 2684 400 (.branch 2669 1 (.branch 1371 10 (.branch 1357 1 (.branch 1354 10000 .empty
  .empty) (.branch 1358 100 .empty .empty)) (.branch 2661 3 (.branch 2660 65791 .empty .empty) (.branch 2665 10 .empty
  .empty))) (.branch 2673 100 (.branch 2671 9920333392 (.branch 2670 976 .empty .empty) (.branch 2672 1 .empty .empty))
  (.branch 2678 9 (.branch 2674 1 .empty .empty) (.branch 2683 200 .empty .empty)))) (.branch 2700 100 (.branch 2695
  1000000 (.branch 2690 1 (.branch 2689 16777473 .empty .empty) (.branch 2691 2 .empty .empty)) (.branch 2698 100
  (.branch 2696 10010000 .empty .empty) (.branch 2699 200 .empty .empty))) (.branch 2704 8 (.branch 2702 16777729
  (.branch 2701 50 .empty .empty) (.branch 2703 2 .empty .empty)) (.branch 2709 10000 (.branch 2708 1000000 .empty
  .empty) .empty))))) (.branch 7956 12428223917890587609 (.branch 5374 12178014311288245306 (.branch 4081
  10463932726783620124 (.branch 4074 65791 (.branch 2713 100 (.branch 2712 200 .empty .empty) (.branch 2714 50 .empty
  .empty)) (.branch 4079 10637895772709248262 (.branch 4075 4 .empty .empty) (.branch 4080 12428223917890587609 .empty
  .empty))) (.branch 5367 5 (.branch 4083 1 (.branch 4082 12178014311288245306 .empty .empty) (.branch 5366 255 .empty
  .empty)) (.branch 5372 12428223917890587609 (.branch 5371 10637895772709248262 .empty .empty) (.branch 5373
  10463932726783620124 .empty .empty)))) (.branch 6667 1 (.branch 6663 10637895772709248262 (.branch 6658 65791 (.branch
  5375 1 .empty .empty) (.branch 6659 6 .empty .empty)) (.branch 6665 10463932726783620124 (.branch 6664
  12428223917890587609 .empty .empty) (.branch 6666 12178014311288245306 .empty .empty))) (.branch 7953
  10463932726783620124 (.branch 7951 10637895772709248262 (.branch 7950 255 .empty .empty) (.branch 7952
  12428223917890587609 .empty .empty)) (.branch 7955 10637895772709248262 (.branch 7954 12178014311288245306 .empty
  .empty) .empty)))) (.branch 9270 100 (.branch 9252 464 (.branch 9242 255 (.branch 7958 12178014311288245306 (.branch
  7957 10463932726783620124 .empty .empty) (.branch 7959 1 .empty .empty)) (.branch 9247 10 (.branch 9243 8 .empty
  .empty) (.branch 9251 1 .empty .empty))) (.branch 9263 10000 (.branch 9254 2 (.branch 9253 1347701581 .empty .empty)
  (.branch 9255 1 .empty .empty)) (.branch 9267 10 (.branch 9264 100 .empty .empty) (.branch 9269 200 .empty .empty))))
  (.branch 9286 10000 (.branch 9282 1000000 (.branch 9280 1000000 (.branch 9279 1000000 .empty .empty) (.branch 9281
  1000000 .empty .empty)) (.branch 9284 1000000000 (.branch 9283 1000000000 .empty .empty) (.branch 9285 10000 .empty
  .empty))) (.branch 10592 10 (.branch 9290 100 (.branch 9289 1 .empty .empty) (.branch 9303 10 .empty .empty)) (.branch
  10594 655360 (.branch 10593 12 .empty .empty) .empty))))))

private def smallWords : FixtureWords :=
  (((twoWords.set 2673 125).set 2696 270000).set 2701 25).set 2714 100

private def increasingWords : FixtureWords :=
  (.branch 4092 6578265718914566014 (.branch 1354 10000 (.branch 1316 6738183225759319724 (.branch 12 280376946017360
  (.branch 6 13069268253147808456 (.branch 3 2014822435548475087 (.branch 1 65791 (.branch 0 10 .empty .empty) (.branch
  2 586493738162864214 .empty .empty)) (.branch 5 13964761437185726837 (.branch 4 4800658207026962696 .empty .empty)
  .empty)) (.branch 9 9818252964530392193 (.branch 8 2680782695528375560 (.branch 7 6738183225759319724 .empty .empty)
  .empty) (.branch 11 136 (.branch 10 1 .empty .empty) .empty))) (.branch 24 100 (.branch 19 673637723842562055 (.branch
  17 1747376017611121744 (.branch 13 5 .empty .empty) (.branch 18 7214685204223234083 .empty .empty)) (.branch 23 1120
  (.branch 20 6578265718914566014 .empty .empty) .empty)) (.branch 1310 65791 (.branch 28 20 (.branch 26 1000 .empty
  .empty) .empty) (.branch 1315 13069268253147808456 (.branch 1311 2 .empty .empty) .empty)))) (.branch 1335 10 (.branch
  1323 586493738162864214 (.branch 1320 464 (.branch 1318 9818252964530392193 (.branch 1317 2680782695528375560 .empty
  .empty) (.branch 1319 1 .empty .empty)) (.branch 1322 1 (.branch 1321 1347701581 .empty .empty) .empty)) (.branch 1326
  13964761437185726837 (.branch 1325 4800658207026962696 (.branch 1324 2014822435548475087 .empty .empty) .empty)
  (.branch 1332 100 (.branch 1331 100 .empty .empty) .empty))) (.branch 1348 1000000 (.branch 1343 1000 (.branch 1338
  100 (.branch 1337 200 .empty .empty) .empty) (.branch 1347 1000000 (.branch 1345 5 .empty .empty) .empty)) (.branch
  1351 1000000000 (.branch 1350 1000000 (.branch 1349 1000000 .empty .empty) .empty) (.branch 1353 10000 (.branch 1352
  1000000000 .empty .empty) .empty))))) (.branch 2696 10000 (.branch 2672 1 (.branch 2666 6738183225759319724 (.branch
  2660 65791 (.branch 1358 100 (.branch 1357 1 .empty .empty) (.branch 1371 10 .empty .empty)) (.branch 2665
  13069268253147808456 (.branch 2661 3 .empty .empty) .empty)) (.branch 2669 1 (.branch 2668 9818252964530392193
  (.branch 2667 2680782695528375560 .empty .empty) .empty) (.branch 2671 9920333392 (.branch 2670 976 .empty .empty)
  .empty))) (.branch 2683 190 (.branch 2676 4800658207026962696 (.branch 2674 586493738162864214 (.branch 2673 100
  .empty .empty) (.branch 2675 2014822435548475087 .empty .empty)) (.branch 2678 9 (.branch 2677 13964761437185726837
  .empty .empty) .empty)) (.branch 2690 1 (.branch 2689 16777473 (.branch 2684 200 .empty .empty) .empty) (.branch 2695
  1000000 (.branch 2691 2 .empty .empty) .empty)))) (.branch 4074 65791 (.branch 2708 1000000 (.branch 2702 16777729
  (.branch 2699 100 (.branch 2698 90 .empty .empty) (.branch 2700 100 .empty .empty)) (.branch 2704 8 (.branch 2703 2
  .empty .empty) .empty)) (.branch 2712 100 (.branch 2711 100 (.branch 2709 10000 .empty .empty) .empty) (.branch 2714
  100 (.branch 2713 100 .empty .empty) .empty))) (.branch 4083 1 (.branch 4080 12428223917890587609 (.branch 4079
  10637895772709248262 (.branch 4075 4 .empty .empty) .empty) (.branch 4082 12178014311288245306 (.branch 4081
  10463932726783620124 .empty .empty) .empty)) (.branch 4089 1747376017611121744 (.branch 4085 5 (.branch 4084 165
  .empty .empty) .empty) (.branch 4091 673637723842562055 (.branch 4090 7214685204223234083 .empty .empty) .empty))))))
  (.branch 9311 4800658207026962696 (.branch 6708 6578265718914566014 (.branch 6692 7214685204223234083 (.branch 5395
  12178014311288245306 (.branch 5392 10637895772709248262 (.branch 5387 255 (.branch 4098 4294967296 .empty .empty)
  (.branch 5388 5 .empty .empty)) (.branch 5394 10463932726783620124 (.branch 5393 12428223917890587609 .empty .empty)
  .empty)) (.branch 5403 1099511627776 (.branch 5397 82 (.branch 5396 1 .empty .empty) .empty) (.branch 6691
  1747376017611121744 (.branch 6690 65791 .empty .empty) .empty))) (.branch 6699 1 (.branch 6696 12428223917890587609
  (.branch 6694 6578265718914566014 (.branch 6693 673637723842562055 .empty .empty) (.branch 6695 10637895772709248262
  .empty .empty)) (.branch 6698 12178014311288245306 (.branch 6697 10463932726783620124 .empty .empty) .empty)) (.branch
  6705 1747376017611121744 (.branch 6701 5 (.branch 6700 165 .empty .empty) .empty) (.branch 6707 673637723842562055
  (.branch 6706 7214685204223234083 .empty .empty) .empty)))) (.branch 9295 65791 (.branch 8007 12178014311288245306
  (.branch 8004 10637895772709248262 (.branch 6714 4294967296 (.branch 6709 1120 .empty .empty) (.branch 8003 16777471
  .empty .empty)) (.branch 8006 10463932726783620124 (.branch 8005 12428223917890587609 .empty .empty) .empty)) (.branch
  8010 10463932726783620124 (.branch 8009 12428223917890587609 (.branch 8008 10637895772709248262 .empty .empty) .empty)
  (.branch 8012 1 (.branch 8011 12178014311288245306 .empty .empty) .empty))) (.branch 9304 1 (.branch 9301
  6738183225759319724 (.branch 9300 13069268253147808456 (.branch 9296 11 .empty .empty) .empty) (.branch 9303
  9818252964530392193 (.branch 9302 2680782695528375560 .empty .empty) .empty)) (.branch 9307 2 (.branch 9306 1330398800
  (.branch 9305 976 .empty .empty) .empty) (.branch 9310 2014822435548475087 (.branch 9309 586493738162864214 .empty
  .empty) .empty))))) (.branch 12023 100 (.branch 12006 13069268253147808456 (.branch 10715 12428223917890587609
  (.branch 10709 511 (.branch 9313 12 (.branch 9312 13964761437185726837 .empty .empty) (.branch 9317 1000 .empty
  .empty)) (.branch 10714 10637895772709248262 (.branch 10710 12 .empty .empty) .empty)) (.branch 10718 1 (.branch 10717
  12178014311288245306 (.branch 10716 10463932726783620124 .empty .empty) .empty) (.branch 12002 8 (.branch 12001 255
  .empty .empty) .empty))) (.branch 12013 2 (.branch 12010 1 (.branch 12008 2680782695528375560 (.branch 12007
  6738183225759319724 .empty .empty) (.branch 12009 9818252964530392193 .empty .empty)) (.branch 12012 1347701581
  (.branch 12011 464 .empty .empty) .empty)) (.branch 12016 4800658207026962696 (.branch 12015 2014822435548475087
  (.branch 12014 586493738162864214 .empty .empty) .empty) (.branch 12022 100 (.branch 12017 13964761437185726837 .empty
  .empty) .empty)))) (.branch 12044 10000 (.branch 12038 1000000 (.branch 12030 100 (.branch 12028 200 (.branch 12026 10
  .empty .empty) (.branch 12029 100 .empty .empty)) (.branch 12036 5 (.branch 12034 1000 .empty .empty) .empty))
  (.branch 12041 1000000 (.branch 12040 1000000 (.branch 12039 1000000 .empty .empty) .empty) (.branch 12043 1000000000
  (.branch 12042 1000000000 .empty .empty) .empty))) (.branch 13352 268 (.branch 12049 100 (.branch 12048 1 (.branch
  12045 10000 .empty .empty) .empty) (.branch 13351 10 (.branch 12062 10 .empty .empty) .empty)) (.branch 13355
  984176137851133314 (.branch 13354 15416246903530894687 (.branch 13353 6790151886583889920 .empty .empty) .empty)
  (.branch 13357 34881 (.branch 13356 8146248400912852276 .empty .empty) .empty)))))))

/-- Two individually deficient legs, with zero free capital. -/
def twoUnderfunded : SvmState := { mode0Runtime with mem := fixtureMem twoWords }

/-- Target collateral 25, loss 26, cached maintenance 100. -/
def smallShortfall : SvmState := { mode0Runtime with mem := fixtureMem smallWords }

/-- Old target MM 90 and sibling MM 100, followed by refreshed target MM 100. -/
def increasingMm : SvmState := { Mode1KernelWitness.pre with mem := fixtureMem increasingWords }

/-- A check on the actual compiled dispatch result, with all three strict decreases. -/
def progressCheck (s : SvmState) (p : Ptr) : Bool :=
  match Core.dispatch ACC_MEM_LO s with
  | .ok _ t => decide ((
      (Leg.read t (legPtrAt p 0)).rawBasis.toNat < (Leg.read s (legPtrAt p 0)).rawBasis.toNat ∧
      (PortfolioHeader.read t p).totalMm.toNat < (PortfolioHeader.read s p).totalMm.toNat ∧
      activeLegCount t p < activeLegCount s p) ∧
      (PortfolioHeader.read t p).totalMm.toNat =
        (PortfolioHeader.read s p).totalMm.toNat - (Leg.read s (legPtrAt p 0)).cachedMm.toNat)
  | .err _ _ => false

theorem progress_of_check {s : SvmState} {p : Ptr} (check : progressCheck s p = true) :
    ∃ t, Core.dispatch ACC_MEM_LO s = .ok () t ∧
      (Leg.read t (legPtrAt p 0)).rawBasis.toNat < (Leg.read s (legPtrAt p 0)).rawBasis.toNat ∧
      (PortfolioHeader.read t p).totalMm.toNat < (PortfolioHeader.read s p).totalMm.toNat ∧
      activeLegCount t p < activeLegCount s p := by
  unfold progressCheck at check
  cases run : Core.dispatch ACC_MEM_LO s with
  | err code t => simp only [run, Bool.false_eq_true] at check
  | ok value t => exact ⟨t, rfl, (decide_eq_true_eq.mp (run ▸ check)).1⟩

theorem exact_mm_of_check {s : SvmState} {p : Ptr} {t : SvmState}
    (check : progressCheck s p = true) (run : Core.dispatch ACC_MEM_LO s = .ok () t) :
    (PortfolioHeader.read t p).totalMm.toNat =
      (PortfolioHeader.read s p).totalMm.toNat - (Leg.read s (legPtrAt p 0)).cachedMm.toNat := by
  unfold progressCheck at check
  exact (decide_eq_true_eq.mp (run ▸ check)).2

theorem two_underfunded_coherent : PortfolioMarginCoherent twoUnderfunded p0 := by
  refine ⟨?_, by decide +kernel, by decide +kernel, fun j hj => ?_⟩
  · unfold PflMmExactRead
    decide +kernel
  · rcases u64_cases8 hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

end CoverageWitness

end Percolator.Verify.AbstractLiqMultiCompleteC

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMultiCompleteC."
