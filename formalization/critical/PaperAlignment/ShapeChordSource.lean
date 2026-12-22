import PaperAlignment.ShapeChordSlots
import Critical.TangentStartBatch

/-! No change in cutoff. The signed difference has the improved
paired heat cost of a zero-mass source. -/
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

theorem signed_source (hg : 0 < γ) (hy : y.S ≤ 1) (hl : 0 ≤ ℓ)
    (ht : 0 < t) (he : i.ε^2/y.S ≤ 4/t^2)
    (h₁ : Source P E y (freeNoise ψ W i γ) B γ ℓ γ)
    (h₂ : Source P E y (freeNoise φ W i γ) B γ ℓ γ)
    (h₃ : 2*B ≤ C) (h₄ : 128*heatCap^2*shapeCost φ ψ ≤ C) :
    Source P E y (shapeSource φ ψ W i γ) C γ ℓ (γ/t^2) := by
  have hs := y.positive
  constructor
  · intro x
    refine ((h₁.action x).add (h₂.action x)).mono ?_ (.of_forall fun z => ?_)
    · exact le_trans (le_of_eq (by ring))
        (mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ γ*ℓ))
    rw [shapeSource,ContinuousLinearMap.sub_apply]
    exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hs.le).trans_eq (mul_add _ _ _)
  · refine (h₁.operator.add h₂.operator).mono ?_ (.of_forall fun z => ?_)
    · exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h₃ hl)
    rw [shapeSource]
    exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hs.le).trans_eq (mul_add _ _ _)
  · intro x x'
    have hm (f : H) : Measurable fun z => shapeSource φ ψ W i γ z f :=
      (free_meas ψ W i γ f).sub (free_meas φ W i γ f)
    refine (Slots.valid W (shape_slots φ ψ W i hg hs) hy hm x x').less ?_
    have hn := shapeCost_nn φ ψ
    calc
      _ ≤ 32*heatCap^2 * (shapeCost φ ψ * γ * (4/t^2)) := by gcongr
      _ = 128*heatCap^2*shapeCost φ ψ * (γ/t^2) := by ring
      _ ≤ _ := by gcongr
  · intro z f g
    simp only [shapeSource,ContinuousLinearMap.sub_apply,
      inner_sub_left,inner_sub_right,h₁.symm,h₂.symm]

theorem shape_source_limit (B : ℝ) :
    ∃ C : ℝ, B ≤ C ∧ ∀ {i : Cutoff} {E : Set Ω} {δ : ℝ} {y : Contact Ω δ} {γ ℓ t : ℝ},
    1 ≤ i.length → 16416 ≤ Real.exp i.length →
    i.ε * (2*(max φ.radius ψ.radius+3)) < 1 →
    0 < γ → γ*Real.sqrt i.length ≤ 16 → y.S ≤ 1 → y.S/i.ε^2 ≤ ℓ → Regular y B →
    0 < t → i.ε^2/y.S ≤ 4/t^2 →
    Source P E y (shapeSource φ ψ W i γ) C γ ℓ (γ/t^2) := by
  obtain ⟨U,hU,hu⟩ := standard_limit φ W B
  obtain ⟨V,hV,hv⟩ := standard_limit ψ W B
  let D := max U V
  let C := max B (max (2*D) (128*heatCap^2*shapeCost φ ψ))
  refine ⟨C,le_max_left _ _,?_⟩
  intro i E δ y γ ℓ t hl he hi hg hg' hy hh hr ht hs
  have h := i.positive
  have h' := y.positive
  refine signed_source φ ψ W i hg hy (le_trans (by positivity) hh) ht hs
    (hv (le_max_right _ _) hl he ?_ hg hg' hy hh hr)
    (hu (le_max_left _ _) hl he ?_ hg hg' hy hh hr)
    ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))
  · exact lt_of_le_of_lt (by gcongr; exact le_max_right _ _) hi
  · exact lt_of_le_of_lt (by gcongr; exact le_max_left _ _) hi

end Critical.Trajectory.FirstContact.Outer.Start
end