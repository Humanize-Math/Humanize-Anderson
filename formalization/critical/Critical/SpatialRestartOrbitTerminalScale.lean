import Critical.SpatialRestartOrbitTerminalRegistered
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitTerminalScaleInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1080000
set_option maxRecDepth 3500
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap

open Tangent.Cylindrical

open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal

open Shot TwoLoop.Return.Difference Tangent.Match
variable {i : ℕ} {X : Column} {g H : ℝ}


open Cubic.Feed (duoScale)
local notation "Atom" => UnitTorus × UnitTorus

open Shot.Backheat Shot.Thermal Room Even Board
local notation "Op" => UnitTorusOperator
variable {c κ : ℝ}


open FreeSum
local notation "last" => s.grid.firstFace (-β*A)
local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
local notation "pairs₀" => FlatTape.pairSet b.grid b.ready h


open Lens.Annular LinearFlow.Meter Even.Pieces
open scoped Classical


local notation "L₁" => annulus A θ

omit [Nonempty Ω] [StandardBorelSpace Ω] in
theorem spin_palette (hθ : 0 < θ) (hc : 0 < C) :
    ∀ᶠ A in atTop, ∀ {n L : ℕ}, A^(θ/2)/3 ≤ (L:ℝ) → 4*L ≤ n →
      FreeSum.colours (FreeSum.depth A C)^2 ≤ FreeSum.allowance A θ := by
  filter_upwards [FreeSum.eventual_clearance (half_pos hθ) hc,
    eventually_ge_atTop (1:ℝ)] with A hu hA
  intro n L hl hn
  have hp := hu ((div_le_div_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hA (by linarith only [hθ] : θ/2/2 ≤ θ/2))
    (by norm_num : (0:ℝ) ≤ 3)).trans hl) hn
  refine (pow_le_pow_left₀ (FreeSum.colours_nn _) hp.palette 2).trans_eq ?_
  unfold FreeSum.allowance
  rw [← Real.rpow_mul_natCast (zero_le_one.trans hA)]
  congr 1
  norm_num
  ring

omit [Nonempty Ω] [StandardBorelSpace Ω] in
theorem spin_margin :
    ∀ᶠ N in atTop, ∀ {A D σ : ℝ}, N ≤ A → 0 ≤ σ → D ≤ N^(1/50:ℝ)*σ →
      σ ≤ duoScale N σ/9 ∧ D + Board.reserve A (duoScale N σ)/2 ≤ 2*(duoScale N σ/9) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/25)).eventually (eventually_ge_atTop 10)]
    with N hn hl
  intro A D σ ha hs hd
  have hp := zero_lt_one.trans_le hn
  have hn' := hn.trans ha
  have ha' := zero_lt_one.trans_le hn'
  have hu : A^(1/5000:ℝ)*A^(-1/8:ℝ) ≤ 1 := by
    rw [←Real.rpow_add ha']
    exact Real.rpow_le_one_of_one_le_of_nonpos hn' (by norm_num)
  have he : 10*N^(1/50:ℝ) ≤ N^(1/10:ℝ) := by
    refine (mul_le_mul_of_nonneg_right hl (Real.rpow_pos_of_pos hp (1/50)).le).trans_eq ?_
    rw [←Real.rpow_add hp]
    congr 1
    norm_num
  have hr : 1 ≤ N^(1/50:ℝ) := Real.one_le_rpow hn (by norm_num)
  unfold Board.reserve duoScale Tangent.Origin.root
  rw [←Real.rpow_mul_natCast hp.le,show (1/100:ℝ)*(10:ℕ) = 1/10 by norm_num]
  have he' := mul_le_mul_of_nonneg_right he hs
  constructor
  · linarith only [he',mul_le_mul_of_nonneg_right hr hs,hs]
  · linarith only [he',hd,mul_le_mul_of_nonneg_right hu
      (show 0 ≤ N^(1/10:ℝ)*σ by positivity),show 0 ≤ N^(1/10:ℝ)*σ by positivity]

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
