import FixedMass.RareBesselTalentiOperator

/-! Multiplication by the nonnegative L² tail followed by Bessel
integration is a positive bounded map on each required Lᵖ space. -/

open ContinuousLinearMap Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped BigOperators Convolution ContDiff ENNReal Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 650000
set_option maxRecDepth 3000

theorem exists_rareBesselTailOperator
    (hSobolev : TalentiSharpSobolev4) {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (hq : 2 < q) (hq₄ : q ≤ 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : Coordinates 4 → ℝ) (hh : MemLp h 2 volume),
      (∀ x, 0 ≤ h x) →
      ∃ (T : RareRealLp q →L[ℝ] RareRealLp q), ‖T‖ ≤ C*‖hh.toLp h‖ ∧ Monotone T ∧
        ∀ v : RareRealLp q, ⇑(T v) =ᵐ[(volume : Measure (Coordinates 4))]
          rareBesselConvolution (fun y => h y*v y) := by
  let s := rareBesselInputExponent q
  obtain ⟨hs,hs₂⟩ := rareBesselInputExponent_bounds hq (hq₄.trans_lt (by simp))
  letI : Fact (1 ≤ s) := ⟨hs.le⟩
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : ENNReal.HolderTriple (2 : ℝ≥0∞) q s := rareBesselInputExponent_holder q
  obtain ⟨A,J,hA,hNorm,hMon,hAct⟩ :=
    exists_rareBesselOperator_Lp_of_Talenti hSobolev hq hq₄
  let B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ
  let P := B.holderL (volume : Measure (Coordinates 4)) 2 q s
  refine ⟨A*‖B‖,mul_nonneg hA (norm_nonneg B),fun h hh h₀ => ?_⟩
  let H : EuclideanRealL2 := hh.toLp h
  let M := P H
  have hM (v : RareRealLp q) : ⇑(M v) =ᵐ[(volume : Measure (Coordinates 4))] fun y => h y*v y := by
    have hHolder := B.coeFn_holder (r := s) H v
    filter_upwards [hHolder,hh.coeFn_toLp] with y hy hy'
    change (M v) y = h y*v y
    change (M v) y = B (H y) (v y) at hy
    rw [hy,show H y = h y from hy']
    rfl
  have hBound : ‖M‖ ≤ ‖B‖*‖H‖ :=
    (P.le_opNorm H).trans (mul_le_mul_of_nonneg_right
      (B.norm_holderL_le (μ := (volume : Measure (Coordinates 4))) (p := 2) (q := q) (r := s))
      (norm_nonneg _))
  have hOrder : Monotone M := by
    intro v w hVW
    apply (Lp.coeFn_le (M v) (M w)).1
    filter_upwards [hM v,hM w,(Lp.coeFn_le v w).2 hVW] with x hx hy hz
    rw [hx,hy]
    exact mul_le_mul_of_nonneg_left hz (h₀ x)
  let T := J.comp M
  refine ⟨T,?_,hMon.comp hOrder,fun v => ?_⟩
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact (mul_le_mul hNorm hBound (norm_nonneg _) hA).trans_eq (mul_assoc _ _ _).symm
  · exact (hAct (M v)).2.trans (.of_forall fun x => congrFun (rareBesselConvolution_congr (hM v)) x)

end FixedMass
