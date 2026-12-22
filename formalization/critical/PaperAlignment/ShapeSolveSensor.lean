import Critical.AnnulusPointRoute
import PaperAlignment.ShapeSolveMotion

/-! The Fourier rows and the point norm at the same sequence of block faces.
The first component of a velocity now moves the shape, not the cutoff. -/
noncomputable section
namespace Critical.Tangent.Match.ShapeSolve
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open Radii TwoLoop.Return.Difference
open Lifts (MatrixData)
open scoped ENNReal FixedMass
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {N A C θ g H a b : ℝ} {j : ℕ}
local notation "Bloc" => Velocity MatrixData
local notation "PT" => UnitTorus × UnitTorus
local notation "rad" => Tangent.Radii.radius N A θ
local notation "last" => Tangent.Radii.count N A θ

structure Sensor (μ : Measure Ω) (N A θ : ℝ) where
  fit : Fit N A θ
  symbol : ℕ → Bloc →ₗ[ℝ] (Grid 4 → ℝ)
  G : KineticMatrix
  cube : matrixCube G (1/8)
  short : ∀ i ≤ Tangent.Radii.count N A θ, Tangent.Radii.radius N A θ i ^ 2 ≤ 1
  expected : ℕ → Bloc → UnitTorusOperator
  release : ∀ i ≤ Tangent.Radii.count N A θ, ∀ v, symbol i v = Reading.released G (Tangent.Radii.radius N A θ i ^ 2) (expected i v)
  slots : ℕ → Bloc → Cubic.Channels Ω
  noise : ℕ → Row MatrixData
  variance : ∀ i v, noise i v = (Cubic.variance μ (slots i v)).re
  law : ℕ → Measure Ω
  le : ∀ i, law i ≤ μ
  sample : ℕ → Bloc → PT → Ω → ℂ

namespace Sensor
variable (d : Sensor μ N A θ) {v : Bloc}

def depth (i : ℕ) (v : Bloc) : ℝ≥0∞ :=
  ⨆ t, eLpNorm (d.sample i v t) 128 (d.law i)

def rows : Readings MatrixData where
  m i := (rad i ^ 2) • ((LinearMap.proj 0).comp (d.symbol i))
  b := d.noise
  z i := project.comp (d.symbol i)
  D i v := (d.depth i v).toReal
  U i v := Cubic.charge (rad i ^ 2) (Cubic.third μ (d.slots i v))
  F i v := Fourth.Thermal.limit (Fourth.Thermal.cut i (rad i ^ 2)) (rad i ^ 2) (d.symbol i v)


def meanBill (i : ℕ) (v : Bloc) := |d.rows.m i v|+‖d.rows.z i v‖+d.rows.F i v

theorem nonnegative (v : Bloc) (i : ℕ) (hi : i ≤ last) :
    0 ≤ d.rows.D i v ∧ 0 ≤ d.rows.U i v ∧ 0 ≤ d.rows.F i v :=
  ⟨ENNReal.toReal_nonneg,Cubic.charge_nonnegative (sq_pos_of_pos (d.fit.pos hi)) _,
    Fourth.Thermal.limit_nonnegative _ (sq_nonneg _) _⟩

theorem bill_nn (i : ℕ) (hi : i ≤ last) (v : Bloc) : 0 ≤ d.meanBill i v :=
  add_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _)) (d.nonnegative v i hi).2.2

theorem valid (i : ℕ) (hi : i ≤ last) (v : Bloc) :
    Fourth.Thermal.Estimate (Fourth.Thermal.cut i (rad i ^ 2)) (d.symbol i v) (rad i ^ 2*d.rows.F i v) := by
  have ht := sq_pos_of_pos (d.fit.pos hi)
  have he := Reading.released_estimate d.cube ht (d.short i hi) (d.expected i v)
  rw [←d.release i hi v] at he
  simp only [rows,Fourth.Thermal.limit,mul_div_cancel₀ _ ht.ne']
  exact (Fourth.Thermal.Estimate.heat he (Fourth.Thermal.cut_bounds i ht.le).1).sharp

def center (i : ℕ) (hi : i ≤ last) (v : Bloc) (x : PT) :=
  Reading.report (sq_pos_of_pos (d.fit.pos hi)) (Reading.projected (d.expected i v)) x

theorem diagonal (i : ℕ) (hi : i ≤ last) (v : Bloc) (x : PT) :
    ‖d.center i hi v x‖ ≤ Reading.charge * d.meanBill i v := by
  have hb := Fourth.Thermal.cut_bounds i (sq_nonneg (rad i))
  exact Reading.projected_thermal d.cube (sq_pos_of_pos (d.fit.pos hi)) (d.short i hi)
    hb.1 hb.2 (d.release i hi v) x

end Sensor
end Critical.Tangent.Match.ShapeSolve
