import Critical.WardEquation
import Critical.WardMean

/-! The centered cubic approximation has exactly zero expectation
on the given noise law. No invariance of the sample space is used. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 146000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) (k : Grid 4)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

local notation "I" => Grid 4
variable {Q : KineticMatrix} {τ N K a c : ℝ} {p : TwoLoop.Endpoint}
open Ward
open Wick

theorem centered_linear : Wick.Centered μ (ξ φ W i k) := by
  refine ⟨?_,odd_one φ W i k⟩
  simpa [Fin.prod_univ_succ] using integrable_modes φ W i ![k]

theorem centered_triple (v : I × I) : Wick.Centered μ (triple φ W i v) := by
  refine ⟨?_,odd_three φ W i _ _ _⟩
  unfold triple
  simpa [Fin.prod_univ_succ,mul_assoc] using
    integrable_modes φ W i ![-v.1,v.1-v.2,v.2]

theorem centered_double : Wick.Centered μ (second φ W i k) := by
  have hi : Integrable (monomial φ W i 0 k) μ := ξ_two_integrable _ _ _ _ _
  let M := ∫ x, monomial φ W i 0 k x ∂μ
  refine ⟨hi.sub (integrable_const M),?_⟩
  unfold second centeredPair
  rw [integral_sub hi (integrable_const _),integral_const]
  simp

theorem centered_approx (g q c : ℝ) (s : Finset I) :
    Wick.Centered μ (cubicApprox φ W i Q τ g q c s) := by
  have h := centered_linear φ W i 0
  have hc : Wick.Centered μ (cubicSum φ W i Q τ s) :=
    Wick.Centered.sum (centered_triple φ W i) _ _
  have hb : Wick.Centered μ (quadraticSum φ W i Q τ s) :=
    Wick.Centered.sum (centered_double φ W i) _ _
  exact (h.combine (hc.combine h q (-2*greenAt Q τ 0*(c-1))) 1 1).combine hb g q

end Critical.Trajectory.FirstContact.Outer
