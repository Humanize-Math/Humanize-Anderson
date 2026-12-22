import Critical.TangentThirdIteration

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open TwoLoop.Return.Difference
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {N A C θ g H J a b : ℝ} {j : ℕ}
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "rad" => Tangent.Radii.radius N A θ

structure PhiTable (μ : Measure Ω) (N A θ : ℝ) where
  fit : Fit N A θ
  table : ℕ → Cubic.System Ω Bloc
  good : ∀ i, (table i).Good μ
  point : ℕ → Bloc → ℝ
  positive : ∀ i X, 0 ≤ point i X

namespace PhiTable
variable (d : PhiTable μ N A θ) {X : Bloc}

def spectrum (i : ℕ) : Bloc →ₗ[ℝ] (Grid 4 → ℝ) :=
  LinearMap.pi fun k => Complex.reCLM.toLinearMap.comp
    (Cubic.meanLin ((d.table i).change k k) ((d.good i).responses k k))

def meanField (i : ℕ) := Fourth.even.comp (d.spectrum i)

def covariance (i : ℕ) : Bloc →ₗ[ℝ] ℝ :=
  let Y := (d.table i).sample 0 0
  let T := (d.table i).change 0 0
  let h := (d.good i).responses 0 0
  let f := Cubic.meanLin T h
  let k := Cubic.meanLin (Cubic.nextLin T Y) (μ:=μ)
    (fun X => ((d.good i).values 0 0).right (h X))
  Complex.reCLM.toLinearMap.comp ((k - Cubic.avg μ Y • f)+(k - Cubic.avg μ Y • f))

def physicalReadings : Readings MatrixData where
  m i := rad i ^ 2 • (LinearMap.proj (0:Grid 4)).comp (d.meanField i)
  b := d.covariance
  z i := Tangent.Match.project.comp (d.meanField i)
  U i := (d.table i).cost μ (rad i ^ 2)
  F i X := Fourth.Thermal.limit (Fourth.Thermal.cut i (rad i ^ 2)) (rad i ^ 2) (d.meanField i X)
  D := d.point

def slots (X : Bloc) (i : ℕ) := (d.table i).channels X

theorem measure_b (j : ℕ) (X : Bloc) :
    d.physicalReadings.b j X = (Cubic.variance μ (d.slots X j)).re := by
  let Y := (d.table j).sample 0 0
  let D := (d.table j).change 0 0 X
  change ((Cubic.avg μ (D*Y)-Cubic.avg μ Y * Cubic.avg μ D)+
    (Cubic.avg μ (D*Y)-Cubic.avg μ Y * Cubic.avg μ D)).re =
    (Cubic.pair μ D Y + Cubic.pair μ Y D).re
  rw [Cubic.pair_swap μ Y D,Cubic.pair,mul_comm (Cubic.avg μ Y)]

theorem reading_fourth (i : ℕ) (X : Bloc) :
    d.physicalReadings.F i X = Fourth.Thermal.limit (Fourth.Thermal.cut i (rad i ^ 2))
      (rad i ^ 2) (d.meanField i X) := rfl

theorem reading_cumulant (i : ℕ) (X : Bloc) :
    d.physicalReadings.U i X = (d.table i).cost μ (rad i ^ 2) X := rfl

theorem reading_mass (i : ℕ) (_hi : i ≤ endIndex) (X : Bloc) :
    d.physicalReadings.m i X = rad i ^ 2 * d.meanField i X 0 := rfl

theorem reading_matrix (i : ℕ) (_hi : i ≤ endIndex) (X : Bloc) :
    d.physicalReadings.z i X = Tangent.Match.project (d.meanField i X) := rfl

theorem reading_nonnegative (X : Bloc) (i : ℕ) (hi : i ≤ endIndex) :
    0 ≤ d.physicalReadings.D i X ∧ 0 ≤ d.physicalReadings.U i X ∧ 0 ≤ d.physicalReadings.F i X :=
  ⟨d.positive i X,Cubic.charge_nonnegative (sq_pos_of_pos (d.fit.pos hi)) _,
    Fourth.Thermal.limit_nonnegative _ (sq_nonneg _) _⟩

end PhiTable
end Critical.Shield.Prescribed
