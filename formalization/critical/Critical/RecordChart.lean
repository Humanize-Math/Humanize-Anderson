import Critical.RecordMotion
import Critical.RecordBox
import Critical.Trajectory

/-! Compact dyadic records. The physical clock uses the actual
determinant, and the ten centered entries retain both off-diagonal
and diagonal information. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology Modes
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

namespace Record.Box

def coordinates (z : Box) : Lifts.MatrixData :=
  fun i => (z.2.2.2 ((Fintype.equivFinOfCardEq
    (by decide : Fintype.card Upper = 10)).symm i) : ℝ)

theorem coordinates_cont : Continuous coordinates := by
  apply continuous_pi
  intro i
  unfold coordinates
  fun_prop

theorem matrix_cont : Continuous (fun z : Box => z.matrix) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro k
  exact continuous_G 0 1 zero_le_one i k

def clock (j : ℕ) (z : Box) := (z.cutoff j).y * Real.sqrt z.matrix.det

theorem clock_cont (j : ℕ) : Continuous (clock j) := by
  have hc : Continuous (fun z : Box => (z.cutoff j).y) := by
    simp only [Cutoff.y,length]
    exact continuous_const.div (show Continuous (fun z : Box => (z.2.2.1:ℝ)^2) by fun_prop)
      (fun z => (sq_pos_of_pos (z.cutoff j).coupling_pos).ne')
  exact hc.mul (matrix_cont.matrix_det.sqrt)

theorem clock_formula (z : Box) (j : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    clock j z = 2*Real.pi^2 * Real.sqrt z.matrix.det * ((z.point j L hL).g⁻¹)^2 := by
  rw [clock,(z.cutoff j).reciprocal]
  change 2*Real.pi^2 * ((z.point j L hL).g⁻¹)^2 * _ = _
  ring

def records : Scheme.Records Box where
  y := clock
  G _ := coordinates
  yc := clock_cont
  gc _ := coordinates_cont

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

theorem law_continuous (j : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    Continuous (fun z : Box => (z.point j L hL).law φ W) := by
  apply SeqContinuous.continuous
  intro v z hv
  exact Point.law_tendsto (fun n => (v n).point j L hL) (z.point j L hL) φ W
    (fun _ => rfl) (((continuous_c j L hL).tendsto z).comp hv)
    (((continuous_g j L hL).tendsto z).comp hv)
    (fun k l => ((continuous_G j L hL k l).tendsto z).comp hv)

end Record.Box

namespace Trajectory

structure Chart where
  L : ℝ
  hL : 0 ≤ L
  M : ℕ → ℝ
  plan : Cutoff → Plan
  record : Cutoff → ℝ → ℕ → Record.Box
  valid : Cutoff → ℝ → ℕ → Prop
  rate : ℝ
  massRate : ℝ
  η : ℝ

namespace Chart
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

def point (j : ℕ) (z : Record.Box) := z.point j q.L q.hL

def model : Model Record.Box where
  plan := q.plan
  record := q.record
  law j x := (q.point j x).law φ W
  mass j x := x.reading (q.M j)
  valid := q.valid
  rate := q.rate
  massRate := q.massRate
  η := q.η

theorem continuous (j : ℕ) : Continuous ((q.model φ W).law j) :=
  Record.Box.law_continuous φ W j q.L q.hL

theorem coordinate (j : ℕ) : Continuous ((q.model φ W).mass j) :=
  Record.Box.continuous_reading (q.M j)

end Chart
end Trajectory
end Critical
