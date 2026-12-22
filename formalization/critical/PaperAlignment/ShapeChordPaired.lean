import PaperAlignment.ShapeChordSource
import Critical.TangentStartTest

/-! Pairing the actual shape insertion with the two resolved legs.
The minus sign is the one in the bare operator c-1-gY. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Start
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 600000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
open TwoLoop.Return
open Ward Shield.RollingNoise.Six
open Shield.Alarm Residual.Touch
open Modulation

variable (φ ψ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
  {B C γ ℓ t s : ℝ} {E : Set Ω} {δ : ℝ} {y : Contact Ω δ}

theorem shape_test (B : ℝ) :
    ∃ C : ℝ, B ≤ C ∧ ∀ {i : Cutoff} {E : Set Ω} {δ : ℝ} {y : Contact Ω δ} {γ ℓ t : ℝ}
      {F T : Ω → Op},
    1 ≤ i.length → 16416 ≤ Real.exp i.length →
    i.ε * (2*(max φ.radius ψ.radius+3)) < 1 →
    γ*Real.sqrt i.length ≤ 16 → y.S/i.ε^2 ≤ ℓ →
    0 < t → i.ε^2/y.S ≤ 4/t^2 → γ^2*ℓ^3 ≤ γ/t^2 →
    Trial P E y F T B γ ℓ →
    Test P E y (fun z => -shapeSource φ ψ W i γ z) (pairPrice B C*(γ/t^2)) := by
  obtain ⟨C,hC,h⟩ := shape_source_limit φ ψ W B
  refine ⟨C,hC,?_⟩
  intro i E δ y γ ℓ t F T hl he hi hg hh ht hs hr k
  have ha := h (E:=E) hl he hi k.positive hg k.small hh k.regular ht hs
  have hu : Test P E y (shapeSource φ ψ W i γ) (pairPrice B C*(γ/t^2)) :=
    k.pair ha ((zero_le_one.trans k.regular.big).trans hC) hr
  exact hu.congr (.of_forall fun _ => Or.inr rfl)

end Critical.Trajectory.FirstContact.Outer.Start
end