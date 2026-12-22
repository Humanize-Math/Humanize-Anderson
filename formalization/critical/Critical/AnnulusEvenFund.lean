import Critical.AnnulusEvenSection

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularEvenFundFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



def penalty (d : Board s w N θ M) (j : ℕ) :=
  Real.sqrt ((ν₀).real ((d.room.self_of_nhds).safe (level s N θ j))ᶜ) *
    (Reading.report_bound.choose * (4/β^2))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem penalty_nn (j : ℕ) : 0 ≤ d.penalty j := by
  have hh := Reading.report_bound.choose_spec.1
  unfold penalty
  positivity

theorem row_local (hk : k ≤ endIndex) (X : TangentV) (hj : j < k)
    (ht : d.JetCap X K) {E : ℝ}
    (hu : Even.Capped ν₀ 128 (d.U (hj.le.trans hk) X (level s N θ j)) E)
    (u : UnitTorus) :
    Even.Bound ν₀ 128 ((d.walk X k j).read u)
      (((rad j)^8)⁻¹ * (2*(load₀).D j X +
        d.penalty j * (initialBill s (forward (r₀) w.2.1.2.1 X) K + E)) / scaling w A (r₀) X) := by
  let i := hj.le.trans hk
  let p := s.scheduled d.fit d.small i
  have ha := d.current_128 i i X (ht _ p.bound) hu
  have hb := (d.average_charge i X ha u).indicator ((h₀).safe_meas p.bound)
  let c := scaling w A (r₀) X
  have hc : 0 < c := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hme : Measurable ((d.walk X k j).read u) :=
    (d.walk X k j).measured.comp (measurable_const.prodMk measurable_id)
  refine (hb.weighted (by positivity : 0 ≤ c⁻¹) hme.aestronglyMeasurable ?_).mono (le_of_eq ?_)
  · filter_upwards [d.row_formula hk X hj] with z hz
    rw [hz u,Real.norm_eq_abs]
    by_cases h : z ∈ d.good
    · rw [indicator_of_mem h,indicator_of_mem (show z ∈ (h₀).safe (level s N θ j) from d.safe j (hj.trans_le hk) h)]
      refine (Shot.trim_self _ _).trans ?_
      rw [abs_div,abs_of_pos (Shot.factor_pos _ _ _ _),inv_mul_eq_div,Real.norm_eq_abs]
      exact le_rfl
    rw [indicator_of_not_mem h,abs_zero]
    positivity
  rw [inv_mul_eq_div]
  have hp := (d.site (hj.le.trans hk)).positive
  unfold penalty initialBill
  congr 3
  field_simp [hp.ne',q.beta.ne']
  ring

end Board
end Gauge
end Critical.Shield.Method.Vary

