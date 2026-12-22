import PaperAlignment.AmplitudeSolve

/-! A finite criterion for all terminal scalar trials. It refers only
to the four uncorrected columns, before solving for any velocity. -/
noncomputable section
namespace Critical.Amplitude
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 760000

open TwoLoop.Return.Difference TwoLoop.Physical Tangent.Match Lifts
open Tangent
variable {p : Tangent.Budget} {M n : ℝ} (T : MatrixTrial MatrixData p M)

variable {f g : Grid 4 → ℝ} {a b c : ℝ}

theorem AxisSymmetry.add (hf : AxisSymmetry f) (hg : AxisSymmetry g) :
    AxisSymmetry (f + g) :=
  ⟨fun i => congrArg₂ (·+·) (hf.axes i) (hg.axes i),
   fun i j h => congrArg₂ (·+·) (hf.signs i j h) (hg.signs i j h)⟩

theorem AxisSymmetry.smul (hf : AxisSymmetry f) (a : ℝ) :
    AxisSymmetry (a • f) :=
  ⟨fun i => congrArg (a * ·) (hf.axes i),fun i j h => congrArg (a * ·) (hf.signs i j h)⟩

abbrev Columns := Tangent.Match.Velocity MatrixData →ₗ[ℝ] (Grid 4 → ℝ)

structure FourChecks (F : Columns) : Prop where
  length : AxisSymmetry (F (1,0,0,0))
  mass : AxisSymmetry (F (0,1,0,0))
  variance : AxisSymmetry (F (0,0,1,0))
  amplitude : AxisSymmetry (F (0,0,0,scalarLine))

theorem FourChecks.all {F : Columns} (h : FourChecks F) (l m v u : ℝ) :
    AxisSymmetry (F (l,m,v,u • scalarLine)) := by
  have he : (l,m,v,u • scalarLine) = l • ((1,0,0,0) : Tangent.Match.Velocity MatrixData) +
      m • ((0,1,0,0) : Tangent.Match.Velocity MatrixData) + v • ((0,0,1,0) : Tangent.Match.Velocity MatrixData) +
      u • ((0,0,0,scalarLine) : Tangent.Match.Velocity MatrixData) := by
    simp [Prod.smul_mk,Prod.mk_add_mk]
  rw [he,map_add,map_add,map_add,map_smul,map_smul,map_smul,map_smul]
  exact (((h.length.smul l).add (h.mass.smul m)).add (h.variance.smul v)).add
    (h.amplitude.smul u)

end Critical.Amplitude
