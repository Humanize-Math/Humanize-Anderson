import Critical.AnnulusVector

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Clipping
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularInitialInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000
variable {Ω : Type} [MeasurableSpace Ω] {v R : Ω → Operator} {K : ℝ} {a L : Operator}






local notation "μ" => (volume : Measure UnitTorus)


theorem jet_norm (b : ℝ) (f d : Gauge.Field) : ‖jet b f d‖ ≤ ‖d‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [jet_ae b f d x] with u hu
  rw [hu,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  split_ifs
  · exact (Complex.abs_re_le_norm _).trans (d.norm_coe_le_norm _)
  · rw [abs_zero];exact norm_nonneg _

def tangent (B strength ε : ℝ) (v d : Gauge.Field) :=
  -jet (B/ε^2) (coupling strength ε • v) (coupling strength ε • d)

theorem clip_actual (B strength ε : ℝ) (v : Gauge.Field) :
    clampedPotential B strength ε v = level (B/ε^2) (coupling strength ε • v) := by
  ext x : 1
  simp only [clampedPotential,level,clip,ContinuousMap.coe_mk,ContinuousMap.smul_apply,
    Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    neg_div]

theorem initial_lip (B strength ε C : ℝ) :
    LipschitzWith ‖coupling strength ε‖₊
      (fun r => -initialEffectivePotential B strength ε C r) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm,dist_eq_norm,neg_sub_neg,initialEffectivePotential,initialEffectivePotential,
    clip_actual,clip_actual]
  change ‖torusMultiplicationCLM _ - torusMultiplicationCLM _‖ ≤ _
  rw [← map_sub,sub_sub_sub_cancel_right]
  refine (torusMultiplication_norm_le _).trans ((level_gap _ _ _).trans ?_)
  rw [← smul_sub,norm_smul,norm_sub_rev]
  exact le_rfl

theorem initial_derivative (B strength ε C : ℝ) {f d : ℝ → Gauge.Field} {D : ℝ≥0}
    (hf : LipschitzWith D f) (hm : Continuous d) (hd : ∀ t, HasDerivAt f (d t) t) :
    ∀ᵐ t : ℝ, ∀ u, HasDerivAt (fun r => (-initialEffectivePotential B strength ε C (f r)) u)
      (tangent B strength ε (f t) (d t) u) t := by
  let g := coupling strength ε
  have hh : LipschitzWith (‖g‖₊ * D) (fun u => g • f u) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm,← smul_sub,norm_smul,NNReal.coe_mul,coe_nnnorm,mul_assoc,← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (hf.dist_le_mul x y) (norm_nonneg _)
  have he := level_jet (B/ε^2) hh (continuous_const.smul hm)
    (fun t => (hd t).const_smul g)
  filter_upwards [he] with t ht
  intro u
  have hc : ∀ r, (-initialEffectivePotential B strength ε C (f r)) u =
      -(torusMultiplication (level (B/ε^2) (g • f r)) u -
        torusMultiplication (ContinuousMap.const UnitTorus (C:ℂ)) u) := by
    intro r
    rw [ContinuousLinearMap.neg_apply,initialEffectivePotential,clip_actual]
    change -(torusMultiplicationCLM _ u) = _
    rw [map_sub,ContinuousLinearMap.sub_apply]
    rfl
  simp_rw [hc]
  exact ((ht u).sub_const _).neg

end Critical.Shield.Method.Vary.Gauge.Clipping
