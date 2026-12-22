import PaperAlignment.CrudeNeighbour
import Critical.OriginMatrixPrice
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pcPrefixFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000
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

open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


open Shot Even.Pieces
local notation "rad" => Tangent.Radii.radius N A θ

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem prefix_all_grid (d : Board s w N θ M) (h : Regime C N θ)
    (hk : k ≤ endIndex) (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j)
    (hf : Room.startFactor B ≤ Real.sqrt N)
    (hp : ∀ i < k, rad i ≤ Real.exp t) :
    rad k ≤ Real.sqrt N * Real.exp t := by
  have hn := d.fit.positive
  have hN := zero_lt_one.trans hn
  cases k with
  | zero =>
    have hu := (s.grid.onArc hj ht).before
    change s.grid.t j ≤ RealAxis.HeatSymbol.time (-t) at hu
    rw [RealAxis.HeatSymbol.time,neg_neg] at hu
    have hu' : s.startTime ≤ (Real.exp t)^2 :=
      s.grid.start.ge.trans ((s.grid.increasing (Nat.zero_le _) hj).trans hu)
    have hh := Room.first_quotient s d.fit
    have hc : Tangent.Origin.root N^2 ≤ Real.sqrt N := by
      rw [Tangent.Origin.root,← Real.rpow_mul_natCast hN.le,Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hn.le (by norm_num)
    have hb : (rad 0)^2 ≤ Real.sqrt N^2 * s.startTime :=
      (div_le_iff₀ s.startTime_pos).mp (hh.trans (by
        rw [sq (Real.sqrt N)]
        exact mul_le_mul hf hc (sq_nonneg _) (Real.sqrt_nonneg _)))
    apply le_of_sq_le_sq
    · rw [mul_pow]
      exact hb.trans (mul_le_mul_of_nonneg_left hu' (sq_nonneg _))
    positivity
  | succ k =>
    have hu := (div_le_iff₀ (d.fit.pos (Nat.le_of_succ_le hk))).mp (h.bounds d.fit hk).2.2
    refine hu.trans (mul_le_mul ?_ (hp k (Nat.lt_succ_self _))
      (d.fit.pos (Nat.le_of_succ_le hk)).le (Real.sqrt_nonneg _))
    rw [←Real.rpow_mul_natCast hN.le,Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hn.le (by norm_num; linarith only [h.short])
end Board
end Gauge
end Critical.Shield.Method.Vary
end
