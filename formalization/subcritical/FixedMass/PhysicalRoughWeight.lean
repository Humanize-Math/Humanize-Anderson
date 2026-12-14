import FixedMass.PhysicalCutoffIncrementKernel
import FixedMass.PhysicalExponentialTailIntegral
import FixedMass.CumulantCrudeGeometry
import PAM4D.MixedDiagonalWeight

/-! Intrinsic polynomial weights for kernel products in the rough norm. -/

open Filter MeasureTheory PAM4D
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem uvScaledRelativeWeight_add_le {r : ℝ} (hr : 0 < r) (p : ℕ) (u v : UnitTorus) :
    uvScaledRelativeWeight r p (u+v) ≤ uvScaledRelativeWeight r p u * uvScaledRelativeWeight r p v := by
  have hTri : dist (u+v) 0 ≤ dist u 0 + dist v 0 := by
    simpa only [dist_zero_right] using norm_add_le u v
  have hFirst := div_le_div_of_nonneg_right hTri hr.le
  rw [add_div] at hFirst
  have hu : 0 ≤ dist u 0/r := div_nonneg dist_nonneg hr.le
  have hv : 0 ≤ dist v 0/r := div_nonneg dist_nonneg hr.le
  unfold uvScaledRelativeWeight
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity) _ p
  nlinarith only [hFirst,mul_nonneg hu hv]

theorem uvScaledRelativeWeight_le_compactTorusHeatWeight {r : ℝ} (hr : 0 < r) (p : ℕ)
    (x : UnitTorus) : ENNReal.ofReal (uvScaledRelativeWeight r p x) ≤ compactTorusHeatWeight 1 r p x := by
  unfold compactTorusHeatWeight periodHeatWeight
  apply le_iInf
  intro k
  have h := torusProjection4_dist_le_lift 1 (torusRepresentative4 1 x + gridPoint 1 k)
  rw [torusProjection4_add_grid, torusProjection4_representative] at h
  apply ENNReal.ofReal_le_ofReal
  unfold heatWeight uvScaledRelativeWeight
  exact pow_le_pow_left₀ (by positivity) (add_le_add_left (div_le_div_of_nonneg_right h hr.le) 1) p

theorem exists_cutoffIncrementHeatKernel_relative_weight (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m r b α : ℝ}, 0 ≤ m → 0 < r → r ≤ 1 → 0 ≤ α → α ≤ 1/10 →
      r^2 ≤ b → b ≤ 4*r^2 →
      (∫⁻ x : UnitTorus, ENNReal.ofReal (uvScaledRelativeWeight r p x * cutoffIncrementHeatKernel m (r^2) b α x)) ≤
        ENNReal.ofReal (C * (b-r^2)) := by
  obtain ⟨C,hC,h⟩ := exists_cutoffIncrementHeatKernel_bounds p
  refine ⟨C,hC,?_⟩
  intro m r b α hm hr hr₁ hα hα₁ hb hb₁
  refine (lintegral_mono fun x : UnitTorus ↦ ?_).trans (h hm hr hr₁ hα hα₁ hb hb₁).2
  rw [ENNReal.ofReal_mul ((zero_le_one.trans (uvScaledRelativeWeight_one_le hr p x)))]
  exact mul_le_mul_right' (uvScaledRelativeWeight_le_compactTorusHeatWeight hr p x) _

theorem exists_unitHaar_lintegral_weight_exp_distance_le {β : ℝ} (hβ : 0 < β) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ}, 0 < r →
      (∫⁻ x : UnitTorus, ENNReal.ofReal (uvScaledRelativeWeight r p x * Real.exp (-β*(dist x 0/r)))) ≤
        ENNReal.ofReal (C*r^4) := by
  obtain ⟨B,hB,h⟩ := exists_unitHaar_lintegral_exp_distance_le (half_pos hβ)
  let A := (1 + ((p : ℝ)+1)/(β/2))^p
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨A*B,mul_nonneg hA hB,?_⟩
  intro r hr
  have hDom (x : UnitTorus) : uvScaledRelativeWeight r p x * Real.exp (-β*(dist x 0/r)) ≤
      A * Real.exp (-(β/2)*(dist (0 : UnitTorus) x/r)) := by
    let d := dist x (0 : UnitTorus)/r
    have hPoly : uvScaledRelativeWeight r p x ≤ A * Real.exp ((β/2)*d) :=
      one_add_pow_le_scaled_exp (half_pos hβ) (div_nonneg dist_nonneg hr.le) p
    refine (mul_le_mul_of_nonneg_right hPoly (Real.exp_nonneg _)).trans_eq ?_
    change A * Real.exp (β/2*d) * Real.exp (-β*d) = _
    rw [mul_assoc, ← Real.exp_add, dist_comm (0 : UnitTorus) x]
    congr 2
    change β/2*d + -β*d = -(β/2)*d
    ring
  calc
    _ ≤ ∫⁻ x : UnitTorus, ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-(β/2)*(dist (0 : UnitTorus) x/r))) := by
      apply lintegral_mono
      intro x
      change ENNReal.ofReal (uvScaledRelativeWeight r p x * Real.exp (-β*(dist x 0/r))) ≤
        ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-(β/2)*(dist (0 : UnitTorus) x/r)))
      rw [← ENNReal.ofReal_mul hA]
      exact ENNReal.ofReal_le_ofReal (hDom x)
    _ ≤ _ := by
      have hM : Measurable (fun x : UnitTorus ↦ ENNReal.ofReal (Real.exp (-(β/2)*(dist (0 : UnitTorus) x/r)))) :=
        (Real.continuous_exp.measurable.comp ((measurable_const.dist measurable_id).div_const r |>.const_mul _)).ennreal_ofReal
      rw [lintegral_const_mul _ hM]
      refine (mul_le_mul_left' (h hr 0) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul hA]
      congr 1
      ring

end FixedMass
