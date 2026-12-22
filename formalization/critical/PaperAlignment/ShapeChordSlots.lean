import Critical.TangentStartSources

/-! The derivative of the positive bare noise term at fixed scale. Its
two Fourier coefficients are evaluated against the same white noise. -/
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


variable (φ ψ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
  {B C γ ℓ t s : ℝ} {E : Set Ω} {δ : ℝ} {y : Contact Ω δ}

def shapeSource (γ : ℝ) (z : Ω) : Op :=
  freeNoise ψ W i γ z - freeNoise φ W i γ z

def shapeCost := 4*(ψ.radius^2+φ.radius^2)

theorem shapeCost_nn : 0 ≤ shapeCost φ ψ := by unfold shapeCost; positivity

theorem shape_slots (hg : 0 < γ) (hs : 0 < s) :
    Slots W (shapeSource φ ψ W i γ) s (shapeCost φ ψ * γ*(i.ε^2/s)) := by
  have hL := shapeCost_nn φ ψ
  refine ⟨by positivity,fun j k => ?_⟩
  let z := i.ε • periodicFrequency 1 (j-k)
  refine ⟨(γ:ℂ) * (transform ψ z-transform φ z),?_,?_⟩
  · have hh : ‖transform ψ z-transform φ z‖ ≤
        2*(ψ.radius^2+φ.radius^2)*i.ε^2*frequency (j-k) := by
      refine (norm_sub_le_norm_sub_add_norm_sub _ 1 _).trans ?_
      rw [norm_sub_rev (1:ℂ)]
      exact (add_le_add (transform_small ψ i.ε (j-k))
        (transform_small φ i.ε (j-k))).trans_eq (by ring)
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hg.le]
    refine (mul_le_mul_of_nonneg_left hh hg.le).trans ?_
    have hw := mul_le_mul_of_nonneg_left (weight_diff hs j k)
      (by positivity : 0 ≤ γ*(2*(ψ.radius^2+φ.radius^2))*i.ε^2/s)
    unfold shapeCost
    convert hw using 1 <;> field_simp <;> ring
  · have ht := (standard_entry ψ W i γ j k).add
      ((standard_entry φ W i γ j k).mul (-(1:ℂ)))
    simp only [neg_one_smul,neg_one_mul,← sub_eq_add_neg,← sub_smul,← mul_sub] at ht
    simp only [shapeSource,ContinuousLinearMap.sub_apply,inner_sub_right]
    exact ht

end Critical.Trajectory.FirstContact.Outer.Start
end