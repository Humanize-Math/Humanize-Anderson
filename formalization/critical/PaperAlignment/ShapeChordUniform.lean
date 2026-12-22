import PaperAlignment.ShapeChordSegment
import PaperAlignment.ShapeChordPaired

/-! Common constants for the standard and differentiated sources on
every point of a closed segment, including both endpoints. -/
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

open Set TwoLoop.Return.FinitePart

theorem segment_uniform (B : ℝ) :
    ∃ C : ℝ, B ≤ C ∧ ∀ {i : Cutoff} {E : Set Ω} {δ : ℝ} {y : Contact Ω δ} {γ ℓ t : ℝ},
    1 ≤ i.length → 16416 ≤ Real.exp i.length →
    i.ε * (2*(max φ.radius ψ.radius+3)) < 1 →
    0 < γ → γ*Real.sqrt i.length ≤ 16 → y.S ≤ 1 → y.S/i.ε^2 ≤ ℓ → Regular y B →
    0 < t → i.ε^2/y.S ≤ 4/t^2 →
    (∀ {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1),
      Source P E y (freeNoise (segment φ ψ u hu) W i γ) C γ ℓ γ) ∧
    Source P E y (shapeSource φ ψ W i γ) C γ ℓ (γ/t^2) := by
  obtain ⟨U,hU,hu⟩ := standard_limit φ W B
  obtain ⟨V,hV,hv⟩ := standard_limit ψ W B
  let D := max U V
  let C := max D (max (2*D) (128*heatCap^2*shapeCost φ ψ))
  have hD : D ≤ C := le_max_left _ _
  refine ⟨C,hU.trans ((le_max_left U V).trans hD),?_⟩
  intro i E δ y γ ℓ t hl he hi hg hg' hy hh hr ht hs
  have h := i.positive
  have h' := y.positive
  have hm : i.ε*(2*(φ.radius+3)) < 1 := lt_of_le_of_lt (by gcongr; exact le_max_left _ _) hi
  have hn : i.ε*(2*(ψ.radius+3)) < 1 := lt_of_le_of_lt (by gcongr; exact le_max_right _ _) hi
  refine ⟨fun {_} h₀ => segment_source φ ψ W i h₀ ?_ ?_,?_⟩
  · exact hu ((le_max_left _ _).trans hD) hl he hm hg hg' hy hh hr
  · exact hv ((le_max_right _ _).trans hD) hl he hn hg hg' hy hh hr
  exact signed_source φ ψ W i hg hy (le_trans (by positivity) hh) ht hs
    (hv (le_max_right _ _) hl he hn hg hg' hy hh hr)
    (hu (le_max_left _ _) hl he hm hg hg' hy hh hr)
    ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))

end Critical.Trajectory.FirstContact.Outer.Start
end