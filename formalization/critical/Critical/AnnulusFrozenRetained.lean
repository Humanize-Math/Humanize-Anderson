import Critical.AnnulusFrozenRetention

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenRetainedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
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



open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level s N θ k))
local notation "entryOrder" => Board.order (window) (raise)




private theorem leak {a t r z p y : ℝ} (ht : 1 ≤ t) (ha : 0 ≤ a)
    (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hc : p ≤ Real.exp (-(r+54)*t))
    (hf : a ≤ Real.exp (13*t)*y) (hg : z ≤ Real.exp (13*t)*y) :
    p * (Real.exp ((r+11)*t)*a + Real.exp ((r+39)*t)*z) ≤ Real.exp (-t)*y := by
  have hh : 0 ≤ t := zero_le_one.trans ht
  have hm : Real.exp ((r+11)*t) ≤ Real.exp ((r+39)*t) :=
    Real.exp_le_exp.mpr (by linarith only [hh])
  refine (mul_le_mul hc (add_le_add (mul_le_mul hm hf ha (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_left hg (Real.exp_pos _).le)) (by positivity) (Real.exp_pos _).le).trans ?_
  rw [←two_mul,←mul_assoc (Real.exp ((r+39)*t)),←Real.exp_add]
  have h₂ : 2 ≤ Real.exp t := by linarith only [ht,Real.add_one_le_exp t]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂
    (by positivity)) (Real.exp_pos _).le).trans_eq ?_
  rw [←mul_assoc, ←mul_assoc, ←Real.exp_add, ←Real.exp_add]
  ring_nf

theorem retained_row (hr : d.Retention) (hs : d.SafeCost) (hk : k ≤ endIndex) (hj : j < k)
    (hh : 0 ≤ H) (hv : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hc : (σ₀) ≤ Real.exp (13*A)*H) (t : UnitTorus) :
    Bound ν₀ 128 ((d.walk X k j).read t)
      ((2*(|M*Real.log N|+1))^4 * (2*(load₀).D j X + Real.exp (-A)*H) / (σ₀)) := by
  let i := hj.le.trans hk
  let v := forward (r₀) w.2.1.2.1 X
  have ha : 1 ≤ A := by linarith only [s.large]
  have hc' : 0 ≤ (σ₀) := (Shot.factor_pos _ _ _ _).le
  have hu := hr.motion X i _ (s.scheduled d.fit d.small i).bound
  refine (d.cube_row hk X hj (hr.jet X) hu t).mono
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl ?_) (by positivity)) hc')
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right hr.first (norm_nonneg v)) le_rfl) (d.penalty_nn j)).trans ?_
  exact leak ha (norm_nonneg _) hh hc' (d.penalty_bound _ hr.report (hs _ i)) hv hc

end Board
end Gauge
end Critical.Shield.Method.Vary
