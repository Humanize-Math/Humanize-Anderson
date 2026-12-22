import Critical.SpatialRestartGreenWeight
import Critical.SpatialNear
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.Green
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance greenHeatFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 90000
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "Fn" => C(UnitTorus, ℝ)
local notation "PT" => UnitTorus × UnitTorus
open Shot.Thermal Tangent Decay
variable {Y : Type} [MeasurableSpace Y] {β τ r κ C D L : ℝ} {a b : Contact Y β}

open Spatial (shortCost shortCost_pos weighted_heat)
open Screen.CutHeat
theorem heat_growth {σ k : ℝ} (hσ : 0 < σ) {ψ : Fn} (h : Decay.Gauge ψ k)
    (hsmall : σ*(4*k)^2 ≤ 1) (u : UV) :
    ‖Decay.weight ψ (torusFourierHeat σ hσ.le u)‖ ≤ shortCost * ‖Decay.weight ψ u‖ := by
  have he : 0 < 2*σ := by positivity
  let K := torusHeatKernel 1 σ
  let Q (z : UnitTorus × UnitTorus) := shortCost * Screen.CutHeat.H (2*σ) z
  have hQ : Continuous Q := continuous_const.mul
    ((uvCompactTorusHeat4_continuous he).comp (continuous_fst.sub continuous_snd))
  have hK : Measurable K := torusHeatKernel_measurable _
  have hb := (torusHeatKernel_bounded (L := 1) hσ).choose_spec
  have hK' (z) := hb.2 z
  have hdom (z : UnitTorus × UnitTorus) :
      ‖K z‖ * Real.exp (-((-ψ) z.1 + ψ z.2)) ≤ Q z := by
    rw [ContinuousMap.neg_apply,neg_add_rev,neg_neg,add_comm,← sub_eq_add_neg]
    exact (mul_le_mul_of_nonneg_right (heat_norm σ z).le (Real.exp_pos _).le).trans (weighted_heat hσ h hsmall _ _)
  have hrow (x : UnitTorus) : (∫ y : UnitTorus, Q (x,y)) ≤ shortCost := by
    unfold Q
    rw [integral_const_mul,row_mass he,mul_one]
  have hcol (y : UnitTorus) : (∫ x : UnitTorus, Q (x,y)) ≤ shortCost := by
    unfold Q
    rw [integral_const_mul,column_mass he,mul_one]
  obtain ⟨D,hD⟩ := isCompact_univ.exists_bound_of_continuousOn hQ.continuousOn
  let F := Decay.weight ψ
  let v := F (torusFourierHeat σ hσ.le u)
  have hh := norm_integral_torusKernel_weighted_pair_le_of_schur hK hQ.measurable
    shortCost_pos.le (fun z => (Real.le_norm_self _).trans (hD z (Set.mem_univ _)))
    (-ψ) ψ hdom hrow hcol u (F v)
  rw [← boundedIntegralKernelOperator_inner hK hb.1 hK' u (F v)] at hh
  have hi : Decay.weight (-ψ) (F v) = v := weight_cancel ψ v
  have hop := torusHeatIntegralOperator_eq_fourier (L:=1) σ hσ
  change ‖⟪F v,torusHeatIntegralOperator σ hσ u⟫_ℂ‖ ≤ _ at hh
  rw [hop] at hh
  change ‖⟪F v,torusFourierHeat σ hσ.le u⟫_ℂ‖ ≤ shortCost * ‖Decay.weight (-ψ) (F v)‖ * ‖F u‖ at hh
  rw [hi] at hh
  have hf : ⟪F v,torusFourierHeat σ hσ.le u⟫_ℂ = ⟪v,v⟫_ℂ := (weight_sym (ψ := ψ) v (torusFourierHeat σ hσ.le u)).symm
  rw [hf,← inner_self_re_eq_norm,inner_self_eq_norm_sq,pow_two,mul_right_comm shortCost] at hh
  change ‖v‖ ≤ shortCost * ‖F u‖
  rcases (norm_nonneg v).eq_or_lt with hz|hz
  · rw [← hz]; exact mul_nonneg shortCost_pos.le (norm_nonneg _)
  exact le_of_mul_le_mul_right hh hz


end Critical.Shield.Method.Vary.Gauge.Board.Green
