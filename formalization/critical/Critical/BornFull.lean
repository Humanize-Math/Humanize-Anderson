import Critical.BornFinite
import Critical.BornLimit

/-! A density estimate holds for every linear-Gaussian response
whose Fourier coefficients are linear tests, by taking a spectral
exhaustion of this same field. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance densityFullFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 230000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) (k : Grid 4)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

local notation "I" => Grid 4
variable {Q : KineticMatrix} {τ N K a c : ℝ} {p : TwoLoop.Endpoint}
open Ward
namespace Density
local notation "ν" => (volume : Measure UnitTorus)
variable {W} {D : UnitTorus → Ω → ℝ} {T : Ω → UnitTorusOperator} {B : ℝ}


theorem Small.response {V : Ω → UnitTorusL2} (h : Small P D a) (ht : Bounds D T)
    (hx : ∀ j, LinearTest W (fun z => (torusOperatorFourierBasis 1).repr (V z) j))
    (hm : ∀ j, Measurable (fun z => (torusOperatorFourierBasis 1).repr (V z) j))
    (hb : Stay.Second μ V B) :
    Stay.Second μ (fun z => T z (V z)) (3*a*B) := by
  let Y (j : I) (z : Ω) := (torusOperatorFourierBasis 1).repr (V z) j
  let F (s : Finset I) (z : Ω) := ∑ j ∈ s, Y j z • torusOperatorMode 1 j
  have hh (s) : Stay.Second μ (F s) B := by
    have hc : Continuous (fun w : I → ℂ => ∑ j ∈ s, w j • torusOperatorMode 1 j) :=
      continuous_finset_sum s fun j _ => (continuous_apply j).smul continuous_const
    have he : Measurable (F s) := hc.measurable.comp (measurable_pi_lambda _ hm)
    have hl (z) : ‖F s z‖^2 ≤ ‖V z‖^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (projected_norm _ _) _
    have hi : Integrable (fun z => ‖F s z‖^2) μ := by
      refine hb.integrable.mono' (he.norm.pow_const _).aestronglyMeasurable
        (.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hl z
    exact ⟨hi,(integral_mono hi hb.integrable hl).trans hb.bound⟩
  obtain ⟨s,hs⟩ := (atTop : Filter (Finset I)).exists_seq_tendsto
  refine second_limit (fun n => h.finite ht (s n) Y hx hm (hh _)) ?_ tendsto_const_nhds
  filter_upwards with z
  have hv : Tendsto (fun s => F s z) atTop (𝓝 (V z)) := by
    have he := (torusOperatorFourierBasis 1).hasSum_repr (V z)
    simp_rw [torusOperatorFourierBasis_apply] at he
    exact he
  exact ((T z).continuous.tendsto _).comp (hv.comp hs)

end Density
end Critical.Trajectory.FirstContact.Outer
