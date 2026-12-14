import FixedMass.RareHeatSchur
import PAM4D.Heat

/-! The Euclidean heat convolution on the physical L² space. -/

open Function MeasureTheory PAM4D Filter
open scoped ENNReal InnerProductSpace

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

theorem rareEuclideanHeat_bound {t : ℝ} (ht : 0 ≤ t) (x : Coordinates 4) :
    euclideanHeat4 t x ≤ ((4 * Real.pi * t) ^ 2)⁻¹ := by
  unfold euclideanHeat4
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (squareSum_nonneg _))
      (mul_nonneg (by norm_num) ht)))

private theorem euclideanHeat_even (t : ℝ) (x : Coordinates 4) :
    euclideanHeat4 t (-x) = euclideanHeat4 t x := by
  simp only [euclideanHeat4,squareSum,Pi.neg_apply,neg_sq]

theorem rareEuclideanHeat_integrable_sub (y : Coordinates 4) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : Coordinates 4 => euclideanHeat4 t (x - y)) := by
  simpa only [Function.comp_def,sub_eq_add_neg] using
    ((measurePreserving_add_right (volume : Measure (Coordinates 4)) (-y)).integrable_comp
      (euclideanHeat4_measurable t).aestronglyMeasurable).2 (euclideanHeat4_integrable ht)

theorem rareEuclideanHeat_integral_sub (y : Coordinates 4) {t : ℝ} (ht : 0 < t) :
    (∫ x : Coordinates 4, euclideanHeat4 t (x - y)) = 1 :=
  (integral_sub_right_eq_self (euclideanHeat4 t) y).trans (euclideanHeat4_integral ht)

theorem rareEuclideanL2_integrable_sq (u : EuclideanRealL2) :
    Integrable (fun x => u x ^ (2 : ℕ)) :=
  (memLp_two_iff_integrable_sq (Lp.stronglyMeasurable u).aestronglyMeasurable).1 (Lp.memLp u)

def rareEuclideanHeatFn (t : ℝ) (u : EuclideanRealL2) (x : Coordinates 4) : ℝ :=
  ∫ y, euclideanHeat4 t (x - y) * u y

private theorem rareEuclideanHeat_estimates {t : ℝ} (ht : 0 < t) (u : EuclideanRealL2) :
    (∀ x, Integrable (fun y : Coordinates 4 => euclideanHeat4 t (x - y) * u y)) ∧
      Integrable (fun x => rareEuclideanHeatFn t u x ^ (2 : ℕ)) ∧
      (∫ x, rareEuclideanHeatFn t u x ^ (2 : ℕ)) ≤ ‖u‖ ^ 2 := by
  rw [← rareL2_integral_sq]
  let k (z : Coordinates 4 × Coordinates 4) := euclideanHeat4 t (z.1 - z.2)
  have hk : Measurable k := (euclideanHeat4_measurable t).comp (measurable_fst.sub measurable_snd)
  have hRow (x y : Coordinates 4) : euclideanHeat4 t (x - y) = euclideanHeat4 t (y - x) := by
    rw [← neg_sub x y,euclideanHeat_even]
  simpa only [one_mul] using integral_sq_apply_kernel_le (μ := volume) (ν := volume) hk
    (fun z => euclideanHeat4_nonneg t (z.1-z.2))
    (D := ((4 * Real.pi * t) ^ 2)⁻¹) (C := 1)
    (fun z => rareEuclideanHeat_bound ht.le (z.1-z.2)) zero_le_one
    (fun x => (rareEuclideanHeat_integrable_sub x ht).congr
      (.of_forall fun y => (hRow x y).symm))
    (.of_forall fun y => rareEuclideanHeat_integrable_sub y ht)
    (fun x => le_of_eq ((integral_congr_ae (.of_forall fun y => hRow x y)).trans
      (rareEuclideanHeat_integral_sub x ht)))
    (.of_forall fun y => le_of_eq (rareEuclideanHeat_integral_sub y ht))
    (Lp.stronglyMeasurable u).measurable (rareEuclideanL2_integrable_sq u)

theorem rareEuclideanHeatFn_measurable (t : ℝ) (u : EuclideanRealL2) :
    Measurable (rareEuclideanHeatFn t u) :=
  ((((euclideanHeat4_measurable t).comp (measurable_fst.sub measurable_snd)).mul
    ((Lp.stronglyMeasurable u).measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right').measurable

theorem rareEuclideanHeatFn_integrable_row {t : ℝ} (ht : 0 < t) (u : EuclideanRealL2) (x : Coordinates 4) :
    Integrable (fun y : Coordinates 4 => euclideanHeat4 t (x-y) * u y) :=
  (rareEuclideanHeat_estimates ht u).1 x

theorem rareEuclideanHeatFn_sub {t : ℝ} (ht : 0 < t) (u v : EuclideanRealL2) (x : Coordinates 4) :
    rareEuclideanHeatFn t (u-v) x = rareEuclideanHeatFn t u x - rareEuclideanHeatFn t v x := by
  rw [rareEuclideanHeatFn,rareEuclideanHeatFn,rareEuclideanHeatFn,
    ← integral_sub (rareEuclideanHeatFn_integrable_row ht u x) (rareEuclideanHeatFn_integrable_row ht v x)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub u v] with y hy
  change euclideanHeat4 t (x-y) * (u-v) y = _
  rw [hy,Pi.sub_apply,mul_sub]

theorem rareEuclideanHeatFn_memLp {t : ℝ} (ht : 0 < t) (u : EuclideanRealL2) :
    MemLp (rareEuclideanHeatFn t u) 2 volume :=
  (memLp_two_iff_integrable_sq (rareEuclideanHeatFn_measurable t u).aestronglyMeasurable).2
    (rareEuclideanHeat_estimates ht u).2.1

private def rareEuclideanHeatLinear {t : ℝ} (ht : 0 < t) :
    EuclideanRealL2 →ₗ[ℝ] EuclideanRealL2 where
  toFun u := (rareEuclideanHeatFn_memLp ht u).toLp (rareEuclideanHeatFn t u)
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(rareEuclideanHeatFn_memLp ht (u + v)).coeFn_toLp,
      (rareEuclideanHeatFn_memLp ht u).coeFn_toLp,(rareEuclideanHeatFn_memLp ht v).coeFn_toLp,
      Lp.coeFn_add ((rareEuclideanHeatFn_memLp ht u).toLp (rareEuclideanHeatFn t u))
        ((rareEuclideanHeatFn_memLp ht v).toLp (rareEuclideanHeatFn t v))] with x h₁ h₂ h₃ h₄
    rw [h₁,h₄,Pi.add_apply,h₂,h₃]
    unfold rareEuclideanHeatFn
    rw [← integral_add ((rareEuclideanHeat_estimates ht u).1 x) ((rareEuclideanHeat_estimates ht v).1 x)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add u v] with y hy
    rw [hy,Pi.add_apply,mul_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(rareEuclideanHeatFn_memLp ht (c • u)).coeFn_toLp,
      (rareEuclideanHeatFn_memLp ht u).coeFn_toLp,
      Lp.coeFn_smul c ((rareEuclideanHeatFn_memLp ht u).toLp (rareEuclideanHeatFn t u))]
      with x h₁ h₂ h₃
    change ((rareEuclideanHeatFn_memLp ht (c • u)).toLp (rareEuclideanHeatFn t (c • u))) x =
      (c • (rareEuclideanHeatFn_memLp ht u).toLp (rareEuclideanHeatFn t u) : EuclideanRealL2) x
    rw [h₁,h₃,Pi.smul_apply,h₂,smul_eq_mul]
    unfold rareEuclideanHeatFn
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c u] with y hy
    rw [hy,Pi.smul_apply,smul_eq_mul,mul_left_comm]

private theorem rareEuclideanHeatLinear_norm {t : ℝ} (ht : 0 < t) (u : EuclideanRealL2) :
    ‖rareEuclideanHeatLinear ht u‖ ≤ ‖u‖ := by
  have hSq : ‖rareEuclideanHeatLinear ht u‖ ^ (2 : ℕ) ≤ ‖u‖ ^ (2 : ℕ) := by
    rw [← rareL2_integral_sq]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (rareEuclideanHeat_estimates ht u).2.2
    filter_upwards [(rareEuclideanHeatFn_memLp ht u).coeFn_toLp] with x hx
    exact congrArg (fun z : ℝ => z ^ (2 : ℕ)) hx
  nlinarith only [hSq,sq_nonneg (‖rareEuclideanHeatLinear ht u‖ - ‖u‖),
    norm_nonneg (rareEuclideanHeatLinear ht u),norm_nonneg u]

/-- Euclidean heat smoothing in the same normalization as the torus. -/
def rareEuclideanHeat {t : ℝ} (ht : 0 < t) : EuclideanRealL2 →L[ℝ] EuclideanRealL2 :=
  (rareEuclideanHeatLinear ht).mkContinuous 1 fun u => by
    rw [one_mul]
    exact rareEuclideanHeatLinear_norm ht u

theorem rareEuclideanHeat_norm_le {t : ℝ} (ht : 0 < t) : ‖rareEuclideanHeat ht‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem rareEuclideanHeat_coe {t : ℝ} (ht : 0 < t) (u : EuclideanRealL2) :
    ⇑(rareEuclideanHeat ht u) =ᵐ[(volume : Measure (Coordinates 4))] rareEuclideanHeatFn t u :=
  (rareEuclideanHeatFn_memLp ht u).coeFn_toLp

end FixedMass
