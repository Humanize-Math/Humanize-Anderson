import PaperAlignment.AnchorReadings
import Critical.TangentFlowSpaceCompensated

/-! A transport annihilates linear tests and centered quadratic tests of
the same functional. This includes all frequencies, with no truncation. -/
noncomputable section
namespace Critical.Tangent.Anchored
open PAM4D FixedMass MeasureTheory Function
open scoped FixedMass BigOperators InnerProductSpace
local instance anchTestsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option Elab.async false
set_option maxHeartbeats 420000

open Shield.Method.Vary.Gauge.Shot Shield.Method.Vary.Gauge.Shot.MotionData
open Trajectory.FirstContact
local notation "Op" => UnitTorusOperator
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B A : ℝ} {q : Seed.Plan β}
  {m : Shield.Method q.setup} {s : Shield.Method.Vary.Gauge W φ m B A}
  {v U : (ℕ → Ω) → Op} {d : MotionData s U}
local notation "μ" => (Seed.product P : Measure (ℕ → Ω))

def test (f g : UnitTorusL2) : Op →L[ℝ] ℂ :=
  ((innerSL ℂ f).comp (ContinuousLinearMap.apply ℂ UnitTorusL2 g)).restrictScalars ℝ

theorem test_apply (f g : UnitTorusL2) (R : Op) :
    test f g R = ⟪f,R g⟫_ℂ := rfl

theorem conserved {K : ℝ} (hv : ∀ z, ‖v z‖ ≤ K) (h : d.Transports v)
    (L : Op →L[ℝ] ℂ) (b : ℂ) :
    let Q z := L (MotionData.sandwich (v z) (U z))
    let J z := (L (v z) + b) * Q z
    (Integrable Q μ ∧ ∫ z, Q z ∂μ = 0) ∧ (Integrable J μ ∧ ∫ z, J z ∂μ = 0) := by
  intro Q J
  let f := Factor.linear L b hv
  refine ⟨f.vanishes h,?_⟩
  have hh := (f.mul f).vanishes h
  have he : (fun z => ((L (v z) + b) • L + (L (v z) + b) • L)
      (MotionData.sandwich (v z) (U z))) = fun z => (2:ℂ)*J z := by
    funext z
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,two_mul]
    rfl
  rw [he,integral_const_mul] at hh
  have hi := hh.1.const_mul ((2:ℂ)⁻¹)
  simp only [← mul_assoc,inv_mul_cancel₀ (by norm_num : (2:ℂ) ≠ 0),one_mul] at hi
  exact ⟨hi,(mul_eq_zero.mp hh.2).resolve_left (by norm_num)⟩

theorem mean_of_centered_change {Z V : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {ν : Measure Z} {f g : Z → V} (hi : Integrable (f-g) ν) (hz : ∫ z, (f-g) z ∂ν = 0) :
    ∫ z, f z ∂ν = ∫ z, g z ∂ν := by
  by_cases hg : Integrable g ν
  · have hf := hi.add hg
    rw [sub_add_cancel] at hf
    rw [integral_sub' hf hg] at hz
    exact sub_eq_zero.mp hz
  have hf : ¬ Integrable f ν := fun h => hg (by simpa using h.sub hi)
  rw [integral_undef hf,integral_undef hg]

end Critical.Tangent.Anchored
end
