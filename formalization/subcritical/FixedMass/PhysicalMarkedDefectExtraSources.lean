import FixedMass.PhysicalMarkedTreeClockBounds

/-! Weighted contributions from differentiating the marked principal
tree coefficient and removing the mass factor. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2300000 in
theorem exists_physicalMarkedDefect_extraSources_norm_le {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m r R : ℝ}, 0 ≤ m → 0 < r → r ≤ R →
      ∀ (markedFirst : Bool) (b j db dj : ℂ) (E : (Fin 3 → UnitTorus) → ℂ), Integrable E →
      let W := physicalMarkedMixedTreeFixedHeat markedFirst (α*R^2) (r^2)
      let dW := physicalMarkedMixedTreeFixedHeatDerivative markedFirst (α*R^2) (r^2)
      scaledCumulantNorm (-2) R (fun z => E z+((Real.exp (-(m*r^2)):ℂ)-1)*(b*j)*dW z-
        (db*j+b*dj)*W z) ≤ scaledCumulantNorm (-2) R E+C*(r/R)^2*
          (m*r^2*‖b‖*‖j‖+‖db‖*‖j‖+‖b‖*‖dj‖) := by
  obtain ⟨C,hC,hTree⟩ := exists_physicalMarkedTree_clockBounds hα
  refine ⟨C,hC,?_⟩
  intro m r R hm hr hrR markedFirst b j db dj E hE W dW
  have hR := hr.trans_le hrR
  let Z := Fin 3 → UnitTorus
  let t := α*R^2
  have ht : 0 < t := mul_pos hα (sq_pos_of_pos hR)
  have hWi : Integrable W := by
    letI (s : Bool) : IsFiniteMeasure (physicalMarkedMixedRaw (r^2) markedFirst s) :=
      physicalMarkedMixedRaw_isFiniteMeasure (r^2) markedFirst s
    have hW := (compactRelativeMeasureSmoothing4_continuous_constant ht (physicalMarkedMixedRaw (r^2) markedFirst false)).add
      (compactRelativeMeasureSmoothing4_continuous_constant ht (physicalMarkedMixedRaw (r^2) markedFirst true))
    exact hW.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let k (y : UnitTorus) := 2*r^2*compactTorusHeat4 1 (r^2) y
  have hkC : Continuous k := continuous_const.mul (uvCompactTorusHeat4_continuous (sq_pos_of_pos hr))
  have hk : Integrable k := hkC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hk₀ (y : UnitTorus) : 0 ≤ k y := mul_nonneg (by positivity) (periodHeat4Real_nonneg _ _ _)
  have hdWi : Integrable dW := by
    letI (s : Bool) : IsFiniteMeasure (physicalMarkedMixedRawDerivative (r^2) markedFirst s) :=
      physicalMarkedMixedDensity_isFiniteMeasure k hk hk₀ markedFirst s
    have hD := (compactRelativeMeasureSmoothing4_continuous_constant ht (physicalMarkedMixedRawDerivative (r^2) markedFirst false)).add
      (compactRelativeMeasureSmoothing4_continuous_constant ht (physicalMarkedMixedRawDerivative (r^2) markedFirst true))
    exact hD.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let M := ((Real.exp (-(m*r^2)):ℂ)-1)*(b*j)
  let J := -(db*j+b*dj)
  let d := m*r^2*‖b‖*‖j‖+‖db‖*‖j‖+‖b‖*‖dj‖
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hMass : ‖(Real.exp (-(m*r^2)):ℂ)-1‖ ≤ m*r^2 := by
    have h₀ : Real.exp (-(m*r^2)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.mpr (mul_nonneg hm (sq_nonneg _)))
    have h₁ := Real.add_one_le_exp (-(m*r^2))
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr h₀)]
    linarith only [h₁]
  have hM : ‖M‖ ≤ m*r^2*‖b‖*‖j‖ := by
    dsimp only [M]
    exact ((norm_mul_le _ _).trans (mul_le_mul hMass (norm_mul_le _ _) (norm_nonneg _) (by positivity))).trans_eq
      (by ring)
  have hJ : ‖J‖ ≤ ‖db‖*‖j‖+‖b‖*‖dj‖ := by
    dsimp only [J]
    rw [norm_neg]
    exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
  have hMd : ‖M‖ ≤ d := hM.trans (by
    dsimp only [d]
    linarith only [mul_nonneg (norm_nonneg db) (norm_nonneg j),mul_nonneg (norm_nonneg b) (norm_nonneg dj)])
  have hJd : ‖J‖ ≤ d := hJ.trans (by dsimp only [d]; nlinarith only [show 0 ≤ m*r^2*‖b‖*‖j‖ by positivity])
  let N : (Z → ℂ) → ℝ := scaledCumulantNorm (-2) R
  have hN (F : Z → ℂ) : 0 ≤ N F := scaledCumulantNorm_nonneg hR _ _
  have hEq : (fun z : Z => E z+((Real.exp (-(m*r^2)):ℂ)-1)*(b*j)*dW z-(db*j+b*dj)*W z) =
      (fun z => E z+(M*dW z+J*W z)) := by funext z; dsimp only [M,J]; ring
  rw [hEq]
  change N (fun z => E z+(M*dW z+J*W z)) ≤ N E+C*(r/R)^2*d
  refine (scaledCumulantNorm_add_le hR (-2) hE ((hdWi.const_mul M).add (hWi.const_mul J))).trans (add_le_add_left ?_ _)
  refine (scaledCumulantNorm_add_le hR (-2) (hdWi.const_mul M) (hWi.const_mul J)).trans ?_
  rw [scaledCumulantNorm_const_mul,scaledCumulantNorm_const_mul]
  change ‖M‖*N dW+‖J‖*N W ≤ _
  calc
    _ ≤ d*N dW+d*N W := add_le_add (mul_le_mul_of_nonneg_right hMd (hN dW)) (mul_le_mul_of_nonneg_right hJd (hN W))
    _ = d*(N W+N dW) := by ring
    _ ≤ d*(C*(r/R)^2) := mul_le_mul_of_nonneg_left (hTree hr hrR markedFirst) hd
    _ = _ := by ring

end FixedMass
