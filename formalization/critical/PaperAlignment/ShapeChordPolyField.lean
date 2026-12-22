import PaperAlignment.ShapeChordPolyValue
import PaperAlignment.ShapeChordSample
import PaperAlignment.ShapeBubbleEstimate
import PaperAlignment.ShapeChordTailCost

/-! The covariance polynomial is realized by the coupled random
field on the given space, with the original diagonal normalization. -/
noncomputable section
namespace Critical.Shield.Method.Vary.ShapeGauges.Six
open Filter MeasureTheory Set PAM4D FixedMass Modes
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 600000

open scoped FixedMass InnerProductSpace
local instance chordPolyFieldOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
open TwoLoop.Return TwoLoop.Return.FinitePart.Mixing Trajectory.FirstContact.Outer
open Critical.Shape (sample_segment shapeNoise)
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ ψ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {Q : KineticMatrix} (hQ : matrixCube Q (1/8)) (τ g c a : ℝ)
local notation "μ" => (P : Measure Ω)
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
local notation "K" => Alarm.Mass.green (matrixHeat Q hQ) τ

def series (z : Ω) : Fin 4 → ℂ :=
  let A : UnitTorusOperator := torusMultiplication (φ.sample W i.ε z)
  let B : UnitTorusOperator := torusMultiplication (ψ.sample W i.ε z - φ.sample W i.ε z)
  coefficients A B (e₀) (e₀) ((K) (A (e₀))) ((K) (B (e₀))) g c a (greenAt Q τ 0)

def full (t : ℝ) :=
  diagValue (along φ ψ t) W i hQ τ g (g^2) (c+t*a) 0

theorem coupled {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    full φ ψ W i hQ τ g c a t =ᵐ[μ] fun z => eval (series φ ψ W i hQ τ g c a z) t := by
  filter_upwards [sample_segment φ ψ i.positive ht W] with z hz
  let A : UnitTorusOperator := torusMultiplication (φ.sample W i.ε z)
  let B : UnitTorusOperator := torusMultiplication (ψ.sample W i.ε z - φ.sample W i.ε z)
  have he : (torusMultiplication ((along φ ψ t).sample W i.ε z) : UnitTorusOperator) =
      A + (t:ℂ) • B := by
    rw [along_eq φ ψ ht,hz,shapeNoise,← torusMultiplicationCLM_apply,← Complex.coe_smul,map_add,map_smul]
    rfl
  simp only [full,diagValue,returnValue,return₂,return₃,ξ,Trajectory.FirstContact.Outer.response,he,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,map_add,map_smul]
  have hr := cubic_expansion A B (e₀) (e₀) ((K) (A (e₀))) ((K) (B (e₀))) g c a (greenAt Q τ 0) t
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,map_add,map_smul] at hr
  exact hr

end Critical.Shield.Method.Vary.ShapeGauges.Six
end