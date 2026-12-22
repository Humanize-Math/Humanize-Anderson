import Critical.AnnulusCharge

noncomputable section
namespace Critical.Shield.Method.Vary.Lens.Annular
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularLinearInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000
variable {Ω : Type} [MeasurableSpace Ω] {v R : Ω → Operator} {K : ℝ} {a L : Operator}

namespace Elliptic

variable (c : Elliptic v R K) (u : UnitTorusL2) (b r : ℝ)
  {F : Ω → ℝ} {D : Ω → Operator →L[ℝ] ℝ}

def linear (hu : ‖u‖ = 1) (hf : ∀ z, F z = r * (entry u (R z)-b)) :
    Tangent.Sensor R F (fun _ => r • entry u) where
  read X := r * (entry u X-b)
  actual z := (hf z).symm
  smooth z := contDiffAt_const.mul ((entry u).contDiff.contDiffAt.sub contDiffAt_const)
  derivative z := (((entry u).hasFDerivAt).sub_const b).const_smul r
  bound := by
    refine ⟨‖r‖*(K+‖b‖),fun z => ?_⟩
    rw [hf,norm_mul]
    have he := entry_le u (R z)
    rw [hu,one_pow,one_mul] at he
    exact mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add (he.trans (c.upper z)) le_rfl)) (norm_nonneg _)
  lip := by
    refine ⟨⟨‖r‖,norm_nonneg _⟩,LipschitzOnWith.of_dist_le_mul ?_⟩
    intro X _ Y _
    rw [dist_eq_norm,dist_eq_norm,← mul_sub,sub_sub_sub_cancel_right,
      ← map_sub,norm_mul,NNReal.coe_mk]
    have he := entry_le u (X-Y)
    rw [hu,one_pow,one_mul] at he
    exact mul_le_mul_of_nonneg_left he (norm_nonneg _)

theorem scalar (hu : ‖u‖ = 1) : ‖r • entry u‖ ≤ |r| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) ?_
  intro T
  rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs]
  have he := entry_le u T
  rw [hu,one_pow,one_mul] at he
  exact mul_le_mul_of_nonneg_left he (abs_nonneg _)

include c in
omit [MeasurableSpace Ω] in
theorem map_direction (hd : ∀ z, D z = (-r) • (entry (R z u))) (z : Ω) (T : Operator) :
    D z T = (r • entry u) (Gauge.Shot.MotionData.sandwich (R z) T) := by
  rw [hd,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply]
  change -r • (⟪R z u,T (R z u)⟫_ℂ).re = r • (⟪u,-R z (T (R z u))⟫_ℂ).re
  rw [c.symm,inner_neg_right,Complex.neg_re,neg_smul,smul_neg]

end Elliptic
end Critical.Shield.Method.Vary.Lens.Annular
