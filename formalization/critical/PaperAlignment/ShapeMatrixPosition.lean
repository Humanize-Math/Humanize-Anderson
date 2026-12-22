import PaperAlignment.ShapeMatrix
import PaperAlignment.VaryMatrixEndpoint

/-! Recognition of the physical coordinate and escape for any admissible matrix. -/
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



theorem matrix_position
    (hw : Window atTop u (fun n => (x n).i) (fun n => (x n).G)) :
    Tendsto (fun n => (x n).law φ W (c n)) atTop (𝓝 (laws φ W u m)) ↔
    Tendsto (fun n => (c n - (x n).referenceMass φ W) / (x n).i.width) atTop (𝓝 m) := by
  refine ⟨fun h => ?_,fun h => (matrix_limit φ W u).moving hw h⟩
  let d := fun n => (x n).referenceMass φ W
  have hd : Tendsto (fun n => (x n).law φ W (d n)) atTop (𝓝 (laws φ W u 0)) := by
    refine (matrix_limit φ W u).moving (p := x) (c := d) hw ?_
    simp [d]
  simpa only [sub_zero] using marks φ W u x d c 0 m hw hd h

theorem matrix_escape
    (hw : Window atTop u (fun n => (x n).i) (fun n => (x n).G))
    (hc : Tendsto (fun n => |(c n - (x n).referenceMass φ W) / (x n).i.width|) atTop atTop)
    {δ : ℝ} (hd : 0 < δ) :
    Tendsto (fun n => (P : Measure Ω).real
      {ω | δ ≤ ‖to94 (kernel16 ((x n).value φ W (c n) ω))‖}) atTop (𝓝 0) :=
  (matrix_limit φ W u).escape_probability hw hc hd

end Critical.Shape
