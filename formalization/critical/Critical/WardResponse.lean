import Critical.WardExact
import Critical.AlarmMassGreen

/-! Spectral projections of the actual first Green response
to a Fourier mode. No smoothness of the sample is needed here. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance greenReturnFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 230000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) (k : Grid 4)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

local notation "I" => Grid 4
variable {Q : KineticMatrix} {τ N K a c : ℝ} {p : TwoLoop.Endpoint}
open Shield.Alarm.Mass

def response (h : matrixCube Q (1/8)) (τ : ℝ) (l : I) (x : Ω) : UnitTorusL2 :=
  green (matrixHeat Q h) τ
    (torusMultiplication (φ.sample W i.ε x) (torusOperatorMode 1 l))

def partialResponse (Q : KineticMatrix) (τ : ℝ) (l : I) (s : Finset I) (x : Ω) :
    UnitTorusL2 :=
  ∑ j ∈ s, ((greenAt Q τ j : ℂ)*ξ φ W i (j-l) x) • torusOperatorMode 1 j

theorem response_repr (h : matrixCube Q (1/8)) (ht : 0 < τ) (l : I) (x : Ω) :
    (torusOperatorFourierBasis 1).repr (response φ W i h τ l x) k =
      (greenAt Q τ k : ℂ)*ξ φ W i (k-l) x := by
  rw [response,green_repr _ ht,HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
    ξ_entry]
  rfl

theorem response_limit (h : matrixCube Q (1/8)) (ht : 0 < τ) (l : I) (x : Ω) :
    Tendsto (fun s => partialResponse φ W i Q τ l s x) atTop
      (𝓝 (response φ W i h τ l x)) := by
  have hh := (torusOperatorFourierBasis 1).hasSum_repr (response φ W i h τ l x)
  simp_rw [response_repr φ W i _ h ht,torusOperatorFourierBasis_apply] at hh
  exact hh

end Critical.Trajectory.FirstContact.Outer
