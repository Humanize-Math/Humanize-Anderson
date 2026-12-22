import PaperAlignment.KineticSmoothedPair
import Critical.AlarmMaskPair

/-! Pointwise bounds for the compensated heat against Morrey data. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance heatProbeUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3100



variable {B : KineticMatrix} (hB : B.det ≠ 0) {u : H} {t M γ : ℝ}

def heatVector (t : ℝ) (u : H) := revertOp hB (rareEuclideanHeatAtTime t) u

def heatFunction (t : ℝ) (u : H) :=
  pullFun (inv_det hB) (rareEuclideanHeatFn t (unitary hB u))

theorem heatFunction_coe (ht : 0 < t) (u : H) :
    ⇑(heatVector hB t u) =ᵐ[volume] heatFunction hB t u := by
  have he : ⇑(rareEuclideanHeatAtTime t (unitary hB u)) =ᵐ[volume]
      rareEuclideanHeatFn t (unitary hB u) := by
    rw [rareEuclideanHeatAtTime,dif_pos ht]
    exact rareEuclideanHeat_coe ht _
  exact pull_coe (inv_det hB) he

theorem heatFunction_cont (ht : 0 < t) (u : H) :
    Continuous (heatFunction hB t u) :=
  continuous_const.mul ((rareEuclideanHeatFn_continuous ht _).comp (change (inv_det hB)).continuous)

theorem heatVector_norm (t : ℝ) (u : H) : ‖heatVector hB t u‖ ≤ ‖u‖ := by
  rw [heatVector,revert_apply,LinearIsometryEquiv.norm_map]
  simpa only [one_mul,LinearIsometryEquiv.norm_map] using
    (rareEuclideanHeatAtTime t).le_of_opNorm_le (rareEuclideanHeatAtTime_norm_le t) (unitary hB u)

theorem heatVector_zero (u : H) : Tendsto (fun r => heatVector hB r u) (𝓝 0) (𝓝 u) := by
  have ht := ((unitary hB).symm.continuous.tendsto _).comp
    (tendsto_rareEuclideanHeatAtTime_zero (unitary hB u))
  rw [LinearIsometryEquiv.symm_apply_apply] at ht
  exact ht

theorem heatFunction_bound (hγ : 0 < γ) (hu : γ ≤ 1) (hm : 0 ≤ M)
    (hc : ∀ (y : X) {r : ℝ}, 0 < r →
      (∫ t in Metric.closedBall y r, (u t)^2) ≤ M*r^(2*γ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X, ∀ {r : ℝ}, 0 < r →
      ‖heatFunction hB (r^2) u x‖ ≤ C * (r^γ / r^2) := by
  obtain ⟨C,hC,hheat⟩ := exists_rareEuclideanHeat_pointwise_of_morrey
  let V := M*(‖(change hB).toContinuousLinearMap‖+1)^(2*γ)
  refine ⟨‖jac (B⁻¹)‖ * Real.sqrt (C*V),by positivity,?_⟩
  intro x r hr
  have hv : 0 ≤ V := by unfold V; positivity
  have hh := hheat (unitary hB u) hγ.le hu hv (morrey_pull hB hc) (change (inv_det hB) x) hr
  rw [heatFunction,pullFun,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (norm_nonneg _)

end Critical.Modes.Anisotropic
