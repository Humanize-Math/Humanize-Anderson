import Critical.AnnulusEvenCell

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularPointRowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 120000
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


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)


theorem row_128 (hk : k ≤ endIndex) (X : TangentV) (hj : j < k) {D : ℝ}
    (he : Even.Capped ν₀ 128 (d.current (hj.le.trans hk) (hj.le.trans hk) X) D)
    (u : UnitTorus) :
    Even.Bound ν₀ 128 ((d.walk X k j).read u)
      (Shot.readingCost (M*Real.log N) * (d.site (hj.le.trans hk)).S *
        (D+D) / scaling w A (r₀) X) := by
  let c := scaling w A (r₀) X
  have hc : 0 < c := Shot.factor_pos A (r₀) w.2.1.2.1 X
  let i := hj.le.trans hk
  let p := s.scheduled d.fit d.small i
  let T := d.current i i X
  let ℓ := M*Real.log N
  let a := d.site i
  have hu : a.S ≤ 1 := under ((d.radius_upper i).trans (by linarith only [s.pos]))
  have hn := a.positive
  have hd := Shot.readingCost_pos ℓ
  have hh : ∀ᵐ z ∂ν₀, ‖(d.walk X k j).read u z‖ ≤
      (Shot.readingCost ℓ*a.S/c) * ‖T z - ∫ b, T b ∂ν₀‖ := by
    filter_upwards [d.row_formula hk X hj] with z hz
    rw [hz u,Real.norm_eq_abs]
    by_cases h : z ∈ d.good
    · rw [indicator_of_mem h]
      refine (Shot.trim_self _ _).trans ?_
      rw [abs_div,abs_of_pos (Shot.factor_pos _ _ _ _),div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (p.cube_cost (h₀) hu (d.fit.pos i) ℓ (T z - ∫ b, T b ∂ν₀) u) hc.le
    rw [indicator_of_not_mem h,abs_zero]
    positivity
  have hme : Measurable ((d.walk X k j).read u) :=
    (d.walk X k j).measured.comp (measurable_const.prodMk measurable_id)
  refine (((he.center (by decide)).weighted (by positivity) hh).bound
      hme.aestronglyMeasurable).mono ?_
  exact le_of_eq (div_mul_eq_mul_div _ _ _)

end Board
end Gauge
end Critical.Shield.Method.Vary
