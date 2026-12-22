import Critical.AnnulusPointPass

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularPointDiscountFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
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



def PointRoom (N : ℝ) : Prop := 24*Reading.charge ≤ N^(1/10:ℝ)

theorem eventually_room : ∀ᶠ N in atTop, PointRoom N :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/10)).eventually
    (eventually_ge_atTop (24*Reading.charge))

theorem PointRoom.discount (h : PointRoom N) (hr : Regime C N θ)
    (hg : 0 < g) (hq : g^2*N ≤ 64) :
    3*Reading.charge*(N^θ)^4*g ≤ N^(-1/8:ℝ)/8 := by
  have hn := zero_lt_one.trans_le hr.ready.large
  have hc := Reading.charge_nn
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 8)]
  rw [show 3*Reading.charge*(N^θ)^4*g*8 = 24*Reading.charge*(N^θ)^4*g by ring]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (N^θ)^4))
    (hr.weak hg hq) hg.le (by positivity)).trans ?_
  rw [← Real.rpow_mul_natCast hn.le,← Real.rpow_add hn,← Real.rpow_add hn]
  exact Real.rpow_le_rpow_of_exponent_le hr.ready.large
    (by norm_num; linarith only [hr.short])

theorem PointRoom.small (h : PointRoom N) (hr : Regime C N θ)
    (hg : 0 < g) (hq : g^2*N ≤ 64) :
    Reading.charge*g ≤ N^(-1/8:ℝ)/2 := by
  have hn := zero_lt_one.trans_le hr.ready.large
  have he := one_le_pow₀ (n := 4) hr.ready.ratio
  have hc := Reading.charge_nn
  refine le_trans (b := 3*Reading.charge*(N^θ)^4*g) ?_ ((h.discount hr hg hq).trans ?_)
  · exact mul_le_mul_of_nonneg_right ((by linarith only [hc] :
      Reading.charge ≤ 3*Reading.charge).trans (le_mul_of_one_le_right (by positivity) he)) hg.le
  exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)

end Board
end Gauge
end Critical.Shield.Method.Vary
