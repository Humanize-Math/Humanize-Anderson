import Critical.ResidualNoise
import Critical.ResidualRules

/-! Testing a deterministic Fourier multiplier of the random
potential against an arbitrary L² input. No support or independence
condition is placed on the random density. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance responseWaveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance responseWaveTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
variable {w : I → ℝ} {D₀ : UnitTorus → Ω → ℝ}

theorem finite_test (h : Translated M 0 w) (t γ : ℝ)
    (s : Finset I) (c : I → ℂ) (j : I) :
    LinearTest W (fun z => (torusOperatorFourierBasis 1).repr
      (M (source φ W i t γ z (∑ l ∈ s, c l • torusOperatorMode 1 l))) j) := by
  let e (l : I) := torusOperatorMode 1 l
  let b (l) := (w j:ℂ)*((t:ℂ)*((γ:ℂ)*c l))
  have he (z : Ω) : (torusOperatorFourierBasis 1).repr
      (M (source φ W i t γ z (∑ l ∈ s, c l • e l))) j =
      ∑ l ∈ s, b l * ξ φ W i (j-l) z := by
    have hh := h (source φ W i t γ z (∑ l ∈ s, c l • e l)) j
    rw [zero_add] at hh
    rw [hh,HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply]
    simp only [source,freeNoise,ContinuousLinearMap.smul_apply,map_sum,map_smul,
      inner_smul_right,inner_sum,e,ξ_entry,Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by unfold b;ring
  unfold e at he
  simp_rw [he]
  exact LinearTest.sum s (U := fun l z => b l*ξ φ W i (j-l) z)
    (fun l => (mode_test φ W i (j-l)).mul _)

theorem measured_source (t γ : ℝ) (u : H) :
    Measurable (fun z => source φ W i t γ z u) :=
  (density_bounds φ W i t γ).meas u

theorem response (h : Translated M 0 w) (hm : ‖M‖ ≤ 1) (t γ : ℝ)
    (hh : Covered P (source φ W i t γ) A) (hx : Covered P T B) (f : H) :
    Fourth P (fun z => T z (M (source φ W i t γ z f))) (16*B*(A*‖f‖^2)) := by
  obtain ⟨_,h₁,h₂⟩ := hh
  obtain ⟨_,h₃,h₄⟩ := hx
  let F (u : H) (z : Ω) := M (source φ W i t γ z u)
  have hc (u) : Measurable (F u) := M.continuous.measurable.comp (h₂.meas u)
  have hv (u) : Fourth P (F u) (A*‖u‖^2) := by
    simpa only [one_pow,one_mul] using (h₁.fixed h₂ u).image (hc u) zero_le_one
      (fun z => M.le_of_opNorm_le hm (source φ W i t γ z u))
  let c := (torusOperatorFourierBasis 1).repr f
  let g (s : Finset I) := ∑ l ∈ s, c l • torusOperatorMode 1 l
  have hf (s) : Fourth P (fun z => T z (F (g s) z)) (16*B*(A*‖g s‖^2)) := by
    refine h₃.response (W := W) h₄ (finite_test φ W i h t γ s c) ?_ (hc _) (hv _).second
    intro j
    simp_rw [HilbertBasis.repr_apply_apply]
    exact (innerSL ℂ _).measurable.comp (hc _)
  have hs : Tendsto g atTop (𝓝 f) := by
    have he := (torusOperatorFourierBasis 1).hasSum_repr f
    simp_rw [torusOperatorFourierBasis_apply] at he
    exact he
  obtain ⟨s,hs'⟩ := (atTop : Filter (Finset I)).exists_seq_tendsto
  refine Fourth.limit (fun n => hf (s n)) (measurable_operator_apply_random _ h₄.meas (hc f))
    (fun z => ?_) (((((hs.comp hs').norm.pow 2).const_mul A).const_mul (16*B)))
  exact ((T z).continuous.tendsto _).comp ((M.continuous.tendsto _).comp
    (((source φ W i t γ z).continuous.tendsto _).comp (hs.comp hs')))

end Residual

end Critical.Trajectory.FirstContact.Outer
