import Critical.AnnulusFreeGradientKernel
import Critical.AnnulusFreeGradientTilt

noncomputable section
namespace Critical.Shield.Spatial.Gate
open PAM4D FixedMass MeasureTheory
open scoped FixedMass InnerProductSpace ContinuousMap
open Method.Vary.Gauge.Room Method.MeanPath Screen.CutHeat
local instance gradientOpNormFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance gradientOpNormHaar : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "ν" => (volume : Measure UnitTorus)
local notation "V" => UnitTorusL2
set_option maxHeartbeats 420000

theorem pulse_square (u : V) :
    ‖u‖^2 = ∫ y, ‖u y‖^2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards with y
  exact real_inner_self_eq_norm_sq _

theorem pulse_integral (u : V) : (∫ y, ‖u y‖ ∂ν) ≤ ‖u‖ := by
  have ha := (Lp.memLp u).norm
  have hb : MemLp (fun _ => (1:ℝ)) 2 ν := memLp_const _
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f:=fun _ => (1:ℝ)) (g:=fun y => ‖u y‖) (μ:=ν)
    (.of_forall fun _ => zero_le_one) (.of_forall fun _ => norm_nonneg _)
      (by simpa using hb) (by simpa using ha)
  simpa only [one_mul,Real.rpow_two,one_pow,integral_const,Measure.real_def,measure_univ,ENNReal.toReal_one,one_smul,Real.sqrt_one,
    ← Real.sqrt_eq_rpow,← pulse_square,Real.sqrt_sq (norm_nonneg _)] using hh

theorem kernel_lift {n t : ℝ} (ht : 0 < t) (hn : 0 < n)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ z, H (t/n^2) z ≤ C) (u : V) :
    ∀ᵐ y ∂ν, ‖Sync.heat ht hn u y‖ ≤ C * ‖u‖ := by
  let σ := t/n^2
  have hσ := div_pos ht (sq_pos_of_pos hn)
  have hB := (torusHeatKernel_bounded (L:=1) hσ).choose_spec
  have hm := Screen.CutHeat.kernel_measurable σ (Seed.χ_measurable t)
  have hK := fun z => (kernel_norm_le σ (Seed.χ_range t) z).trans (hB.2 z)
  have he := boundedIntegralKernelOperator_coe hm hB.1 hK u
  filter_upwards [he] with y hy
  unfold Sync.heat Screen.CutHeat.operator
  rw [hy,boundedIntegralKernelFn]
  have hi := ((Lp.memLp u).integrable (by norm_num)).norm
  refine (norm_integral_le_of_norm_le (hi.const_mul C) ?_).trans ?_
  · filter_upwards with x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((kernel_norm_le σ (Seed.χ_range t) (y,x)).trans
      ((heat_norm σ _).le.trans (hc _))) (norm_nonneg _)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (pulse_integral u) hC

theorem perturb_bound {u : V} {D : ℝ} (Q : C(UnitTorus,ℝ))
    (hD : 0 ≤ D) (hu : ∀ᵐ y ∂ν, ‖u y‖ ≤ D) :
    ‖perturbing Q u‖ ≤ energy Q * D := by
  have hi : Integrable (fun y => Q y^2) ν :=
    (Q.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply le_of_sq_le_sq _ (mul_nonneg (energy_nn _) hD)
  rw [pulse_square,mul_pow,energy_sq,← integral_mul_const]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (hi.mul_const _) ?_
  unfold perturbing
  filter_upwards [torusMultiplication_coe (extendField Q) u,hu] with y hy hw
  rw [hy,norm_mul,mul_pow]
  change ‖(Q y:ℂ)‖^2 * ‖u y‖^2 ≤ _
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 2) (sq_nonneg _)

def kernelPrice (σ : ℝ) := periodHeat4Real_uniform.choose * (σ⁻¹^2 + 1)
theorem kernelPrice_nn (σ : ℝ) : 0 ≤ kernelPrice σ :=
  mul_nonneg periodHeat4Real_uniform.choose_spec.1 (by positivity)

theorem heat_price {n t : ℝ} (ht : 0 < t) (hn : 0 < n) (u : V) :
    ∀ᵐ y ∂ν, ‖Sync.heat ht hn u y‖ ≤ kernelPrice (t/n^2) * ‖u‖ := by
  refine kernel_lift ht hn (kernelPrice_nn _) (fun z => ?_) u
  have he := periodHeat4Real_uniform.choose_spec.2 zero_lt_one
    (div_pos ht (sq_pos_of_pos hn)) (torusRepresentative4 1 (z.1-z.2))
  rw [inv_one,one_pow] at he
  exact he

theorem heat_op_price {n t : ℝ} (ht : 0 < t) (hn : 0 < n) :
    ‖Sync.heat ht hn‖ ≤ kernelPrice (t/n^2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (kernelPrice_nn _) ?_
  intro u
  apply le_of_sq_le_sq _ (mul_nonneg (kernelPrice_nn _) (norm_nonneg _))
  rw [pulse_square]
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (integrable_const ((kernelPrice (t/n^2) * ‖u‖)^2)) ?_).trans_eq ?_
  · filter_upwards [heat_price ht hn u] with y hy
    exact pow_le_pow_left₀ (norm_nonneg _) hy 2
  simp

end Critical.Shield.Spatial.Gate
