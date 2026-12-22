import Critical.ResidualFinite

/-! Passage to the complete linear response by an increasing
sequence of spectral projections. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance responseAllFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance responseAllTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => Grid 4
variable (k : I)

variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual
variable {W} {D : UnitTorus → Ω → ℝ}

theorem Weight.response {V : Ω → UnitTorusL2} (h : Weight P D a) (ht : Density.Bounds D T)
    (hx : ∀ j, LinearTest W (fun z => (torusOperatorFourierBasis 1).repr (V z) j))
    (hm : ∀ j, Measurable (fun z => (torusOperatorFourierBasis 1).repr (V z) j))
    (hv : Measurable V) (hb : Stay.Second μ V B) :
    Fourth P (fun z => T z (V z)) (16*a*B) := by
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
  refine Fourth.limit (fun n => h.finite ht (s n) Y hx hm (hh _))
    (measurable_operator_apply_random _ ht.meas hv) ?_ tendsto_const_nhds
  intro z
  have hv : Tendsto (fun s => F s z) atTop (𝓝 (V z)) := by
    have he := (torusOperatorFourierBasis 1).hasSum_repr (V z)
    simp_rw [torusOperatorFourierBasis_apply] at he
    exact he
  exact ((T z).continuous.tendsto _).comp (hv.comp hs)

end Residual

end Critical.Trajectory.FirstContact.Outer
