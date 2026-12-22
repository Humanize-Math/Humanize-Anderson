import Critical.WardDominated
import Critical.OuterQuadratic

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance commonPhiBornContractionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 790000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

variable {Q : KineticMatrix} {τ N K a c : ℝ} {p : TwoLoop.Endpoint}
open ProbabilityTheory
variable {C : ℝ}
attribute [local instance] Critical.fourier_separable
open Readout
namespace ScreenCost
variable {U t θ w : ℝ}

theorem matched (h : matrixCube Q (1/8)) (z : Ω) :
    diagValue φ W i h (i.ε^2*i.length) 0 1 1 0 z =
      ⟪oneMode, (physical φ W i Q h).X z ((physical φ W i Q h).v z)⟫_ℂ := by
  let a := physical φ W i Q h
  have ht := mul_pos (sq_pos_of_pos i.positive) i.length_pos
  have he : response φ W i h (i.ε^2*i.length) 0 z = (a.v z:UnitTorusL2) := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [response_repr φ W i k h ht,sub_zero,Setup.v,Setup.K_repr,
      HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply]
    rfl
  simp only [diagValue,returnValue,Complex.ofReal_one,Complex.ofReal_zero,
    zero_mul,mul_zero,zero_add,sub_self,sub_zero,add_zero,one_mul,he]
  <;> rfl

theorem contraction_sum (h : matrixCube Q (1/8)) :
    HasSum (fun j => greenAt Q (i.ε^2*i.length) j * covariance φ i.ε j)
      ((physical φ W i Q h).contraction μ) := by
  have ht := mul_pos (sq_pos_of_pos i.positive) i.length_pos
  have hh := diag_mean φ W i h ht 0 1 1 0
  have hi := (return_dominated φ W i h ht 0 1 1 0).int
  have he : (∫ z, diagValue φ W i h (i.ε^2*i.length) 0 1 1 0 z ∂μ).re =
      (physical φ W i Q h).contraction μ := by
    refine (integral_re (𝕜:=ℂ) hi).symm.trans (integral_congr_ae ?_)
    filter_upwards with z
    exact congrArg Complex.re (matched φ W i h z)
  simpa only [one_mul,add_zero,sub_self,he] using hh

end ScreenCost
end Critical.Trajectory.FirstContact.Outer
