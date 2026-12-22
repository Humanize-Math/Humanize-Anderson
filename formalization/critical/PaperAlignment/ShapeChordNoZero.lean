import PaperAlignment.ShapeChordSlots
import Critical.TangentStartLimit
import Critical.TangentStartGaussian

/-! Zero Fourier coefficient of the signed profile vanishes exactly. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Start
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance chordNoZeroFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance chordNoZeroSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 600000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
open TwoLoop.Return
open Ward Shield.RollingNoise.Six


variable (φ ψ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
  {B C γ ℓ t s : ℝ} {E : Set Ω} {δ : ℝ} {y : Contact Ω δ}

theorem signed_slot_zero (γ : ℝ) :
    ∀ᵐ z ∂(P:Measure Ω),
      ⟪torusOperatorMode 1 (0:Grid 4),freeNoise ψ W i γ z (torusOperatorMode 1 0)⟫_ℂ =
      ⟪torusOperatorMode 1 (0:Grid 4),freeNoise φ W i γ z (torusOperatorMode 1 0)⟫_ℂ := by
  have he (η : UnitTorusMollifier) : transform η (i.ε • periodicFrequency 1 ((0:Grid 4)-0)) = 1 := by
    apply sub_eq_zero.mp
    apply norm_le_zero_iff.mp
    refine (transform_small η i.ε ((0:Grid 4)-0)).trans ?_
    norm_num [frequency,squareSum,periodicFrequency,gridPoint]
  simp only [sub_self] at he
  have ht := (standard_entry ψ W i γ 0 0).add
      ((standard_entry φ W i γ 0 0).mul (-(1:ℂ)))
  simp only [he,neg_one_smul,neg_one_mul,← sub_eq_add_neg,sub_self] at ht
  have ha := ht.power
  rw [norm_zero,mul_zero,ENNReal.ofReal_zero] at ha
  have h₀ := (eLpNorm_eq_zero_iff ht.meas (by norm_num : (128:ℝ≥0∞) ≠ 0)).mp
    (le_zero_iff.mp ha)
  filter_upwards [h₀] with z hz
  exact sub_eq_zero.mp hz

end Critical.Trajectory.FirstContact.Outer.Start
end