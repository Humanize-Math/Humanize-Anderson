import Critical.ResetRMS
import Critical.RadialCompareUpdate
import FixedMass.PhysicalKernelCellPairing

/-! Local mean square control of a response implies a uniform bound
after the actual cropped heat operator in a mask layer. The loss is
polynomial in the mesh parameter, without an inverse microscopic
volume. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 420000
local notation "ν" => (volume : Measure UnitTorus)

open Screen.CutHeat Method.MeanPath

private theorem product (t a b : ℝ) (ht : 0 < t) :
    a*b ≤ t^2*a^2 + (t^2)⁻¹*b^2 := by
  have he : (t^2)⁻¹*b^2 = (b/t)^2 := by ring
  have hf : t*a*(b/t) = a*b := by field_simp; ring
  rw [he,← hf]
  nlinarith only [sq_nonneg (t*a-b/t),sq_nonneg (t*a+b/t)]

theorem heat_rms :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t n : ℝ} (ht : 0 < t) (hn : 0 < n), t/n^2 ≤ 1 →
      ∀ (u : UnitTorusL2) {A : ℝ},
      (∀ x, (∫ y in Metric.ball x (Real.sqrt t), ‖u y‖^2 ∂ν) ≤
        (25*Real.sqrt t)^4*A) →
      ∀ᵐ x ∂ν, ‖Sync.heat ht hn u x‖ ≤ C*n^4 + 25^4*A := by
  obtain ⟨C,hC,h⟩ := exists_physicalHeatVector_norm_le_inverse
  refine ⟨C^2,sq_nonneg _,?_⟩
  intro t n ht hn hu u A hA
  let σ := t/n^2
  have hp : 0 < σ := div_pos ht (sq_pos_of_pos hn)
  rw [Sync.heat,operator]
  filter_upwards [boundedIntegralKernelOperator_coe
    (Screen.CutHeat.kernel_measurable σ (χ_measurable t)) (torusHeatKernel_bounded (L := 1) hp).choose_spec.1
    (fun z => (kernel_norm_le σ (χ_range t) z).trans
      ((torusHeatKernel_bounded (L := 1) hp).choose_spec.2 z)) u] with x hx
  let H := physicalHeatVector hp x
  let v := restrictedTorusL2 (Metric.ball x (Real.sqrt t)) measurableSet_ball u
  have hv : ⇑v =ᵐ[ν] (Metric.ball x (Real.sqrt t)).indicator u := MemLp.coeFn_toLp _
  have hf := (Lp.memLp H).norm.integrable_sq.const_mul (t^2)
  have hg := (Lp.memLp v).norm.integrable_sq.const_mul ((t^2)⁻¹)
  rw [hx,boundedIntegralKernelFn]
  refine (norm_integral_le_of_norm_le (hf.add hg) ?_).trans ?_
  · filter_upwards [hv,eventuallyEq_physicalHeatVector hp x] with y hy hhy
    change _ ≤ t^2*‖H y‖^2+(t^2)⁻¹*‖v y‖^2
    refine le_trans ?_ (product t ‖H y‖ ‖v y‖ ht)
    rw [norm_mul,hy]
    by_cases hxy : y ∈ Metric.ball x (Real.sqrt t)
    · rw [indicator_of_mem hxy]
      unfold H
      rw [hhy]
      exact mul_le_mul_of_nonneg_right (kernel_norm_le σ (χ_range t) _) (norm_nonneg _)
    have he := not_lt.mp (mt Metric.mem_ball.mpr hxy)
    rw [dist_comm] at he
    rw [Screen.CutHeat.kernel,χ_outer ht x y (by linarith only [he,Real.sqrt_nonneg t]),
      Complex.ofReal_zero,zero_mul,norm_zero,zero_mul]
    positivity
  change (∫ y, t^2*‖H y‖^2+(t^2)⁻¹*‖v y‖^2 ∂ν) ≤ _
  rw [integral_add hf hg,integral_const_mul,integral_const_mul,complexL2_integral_norm_sq,
    complexL2_integral_norm_sq]
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h hp hu x) 2)
      (sq_nonneg _)).trans_eq ?_
    unfold σ
    field_simp
    ring
  unfold v
  rw [restrictedTorusL2_norm_sq]
  refine (mul_le_mul_of_nonneg_left (hA x) (by positivity : 0 ≤ (t^2)⁻¹)).trans_eq ?_
  rw [mul_pow,show Real.sqrt t ^ 4 = t^2 by
    rw [show (4:ℕ) = 2*2 by norm_num,pow_mul,Real.sq_sqrt ht.le]]
  field_simp
  ring

end Critical.Shield.Reset
