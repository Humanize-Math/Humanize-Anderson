import PaperAlignment.ShapeOnly
import PaperAlignment.VaryOriginJoint
import PaperAlignment.VaryOriginComplete

/-! The centered theorem at any admissible varying kinetic matrix.
The two inputs of the mass centering argument are proved from
the common measurement construction. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology VaryEndpoint Modes
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ ψ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {u m : ℝ} {x : ℕ → Frame} {c : ℕ → ℝ}


open Shield.Method.Vary


theorem standard_marks {Ξ : Type} [MeasurableSpace Ξ] [StandardBorelSpace Ξ]
    [Nonempty Ξ] {Q : ProbabilityMeasure Ξ}
    (φ : UnitTorusMollifier)
    (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Ξ)) (u : ℝ) :
    Marks φ V u := by
  intro x c d s t hw hν hν'
  have hp := family_positive (family φ V u)
  obtain ⟨α,f,q,m,B,hα,h⟩ :=
    Trajectory.Chart.duo_complete (x := x) (c := c) (c' := d) hw hν (hp s) hν' (hp t)
  exact h.marks hw hν hν' hα

theorem marks (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u : ℝ) :
    Marks φ W u := by
  obtain ⟨Q,⟨V⟩⟩ := countable_white_noise W
  intro x c d s t hw hν hν'
  simp_rw [Frame.law_eq_of_whiteNoiseLaw φ W V,
    (family φ W u).independent (family φ V u)] at hν hν'
  exact standard_marks φ V u x c d s t hw hν hν'

theorem matrix_limit (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u : ℝ) :
    Limit φ W u (laws φ W u) :=
  limit_of_marks (marks φ W u)

end Critical.Shape
