import Critical.SpatialCrop
import Critical.AlarmDiagonalSchur

/-! A nearby cropped heat kernel has bounded norm after exponential
conjugation. Only the smoothing radius, not the larger cutoff radius,
must be short on the scale of that weight. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 170000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {m : ℕ} {s τ β M A d ε C : ℝ}

open Decay Screen.CutHeat Method.MeanPath
variable {κ η k t n σ : ℝ} {ψ : C(UnitTorus,ℝ)}

def shortCost := 4*Real.exp 2
theorem shortCost_pos : 0 < shortCost := by unfold shortCost; positivity

theorem weighted_heat (hσ : 0 < σ) (h : Gauge ψ k) (hσ' : σ*(4*k)^2 ≤ 1)
    (x y : UnitTorus) : H σ (x,y) * Real.exp (ψ x - ψ y) ≤ shortCost*H (2*σ) (x,y) := by
  have he := compactUnitHeat_weight_le_doubled (β := 4*k) hσ zero_lt_one (x-y)
  simp only [one_pow,mul_one,div_one] at he
  rw [show dist (x-y) 0 = dist x y by rw [← dist_sub_right x y y,sub_self]] at he
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    ((le_abs_self _).trans (h.lipschitz x y))) (heat_nonneg σ (x,y))).trans ?_
  change H σ (x,y) * Real.exp (4*k*dist x y) ≤
    4*Real.exp (2*σ*(4*k)^2) * H (2*σ) (x,y) at he
  have hh : 2*σ*(4*k)^2 ≤ 2 := by linarith only [hσ']
  exact he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hh)
      (by norm_num : (0:ℝ) ≤ 4)) (heat_nonneg (2*σ) (x,y)))

theorem cropped_near (ht : 0 < t) (hn : 0 < n) (h : Gauge ψ k)
    (hsmall : t/n^2*(4*k)^2 ≤ 1) (u : UnitTorusL2) :
    ‖Decay.weight ψ (Sync.heat ht hn u)‖ ≤ shortCost * ‖Decay.weight ψ u‖ := by
  let σ := t/n^2
  have hσ : 0 < σ := div_pos ht (sq_pos_of_pos hn)
  have he : 0 < 2*σ := by positivity
  let K := Screen.CutHeat.kernel σ (Seed.χ t)
  let Q (z : UnitTorus × UnitTorus) := shortCost * H (2*σ) z
  have hQ : Continuous Q := continuous_const.mul
    ((uvCompactTorusHeat4_continuous he).comp (continuous_fst.sub continuous_snd))
  have hK : Measurable K := Screen.CutHeat.kernel_measurable σ (χ_measurable t)
  have hb := (torusHeatKernel_bounded (L := 1) hσ).choose_spec
  have hK' (z) := (kernel_norm_le σ (χ_range t) z).trans (hb.2 z)
  have hdom (z : UnitTorus × UnitTorus) :
      ‖K z‖ * Real.exp (-((-ψ) z.1 + ψ z.2)) ≤ Q z := by
    rw [ContinuousMap.neg_apply,neg_add_rev,neg_neg,add_comm,← sub_eq_add_neg]
    exact (mul_le_mul_of_nonneg_right ((kernel_norm_le σ (χ_range t) z).trans_eq
      (heat_norm σ z)) (Real.exp_pos _).le).trans (weighted_heat hσ h hsmall _ _)
  have hrow (x : UnitTorus) : (∫ y : UnitTorus, Q (x,y)) ≤ shortCost := by
    unfold Q
    rw [integral_const_mul,row_mass he,mul_one]
  have hcol (y : UnitTorus) : (∫ x : UnitTorus, Q (x,y)) ≤ shortCost := by
    unfold Q
    rw [integral_const_mul,column_mass he,mul_one]
  obtain ⟨D,hD⟩ := isCompact_univ.exists_bound_of_continuousOn hQ.continuousOn
  let F := Decay.weight ψ
  let v := F (Sync.heat ht hn u)
  have hh := norm_integral_torusKernel_weighted_pair_le_of_schur hK hQ.measurable
    shortCost_pos.le (fun z => (Real.le_norm_self _).trans (hD z (Set.mem_univ _)))
    (-ψ) ψ hdom hrow hcol u (F v)
  rw [← boundedIntegralKernelOperator_inner hK hb.1 hK' u (F v)] at hh
  have hi : Decay.weight (-ψ) (F v) = v := by
    apply Lp.ext
    filter_upwards [torusMultiplication_coe (unitTorusExponentialWeight (-ψ)) (F v),
      torusMultiplication_coe (unitTorusExponentialWeight ψ) v] with y h₁ h₂
    rw [Decay.weight,h₁]
    unfold F Decay.weight
    rw [h₂,← mul_assoc]
    change (Real.exp (-(ψ y)):ℂ) * (Real.exp (ψ y):ℂ) * v y = v y
    rw [← Complex.ofReal_mul,← Real.exp_add,neg_add_cancel,Real.exp_zero,Complex.ofReal_one,one_mul]
  change ‖⟪F v,Sync.heat ht hn u⟫_ℂ‖ ≤ shortCost * ‖Decay.weight (-ψ) (F v)‖ * ‖F u‖ at hh
  rw [hi] at hh
  have hf : ⟪F v,Sync.heat ht hn u⟫_ℂ = ⟪v,v⟫_ℂ := (weight_sym (ψ := ψ) v (Sync.heat ht hn u)).symm
  rw [hf,← inner_self_re_eq_norm,inner_self_eq_norm_sq,pow_two,mul_right_comm shortCost] at hh
  change ‖v‖ ≤ shortCost * ‖F u‖
  rcases (norm_nonneg v).eq_or_lt with hz|hz
  · rw [← hz]; exact mul_nonneg shortCost_pos.le (norm_nonneg _)
  exact le_of_mul_le_mul_right hh hz

end Critical.Shield.Spatial
