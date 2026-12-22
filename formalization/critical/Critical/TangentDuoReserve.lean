import Critical.TangentDuoFlat
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentDuoReserveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1100000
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
variable {g H : ℝ}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
local notation "Z" => ℕ → Ω

open Tangent.Even

open Shot.Thermal
local notation "H₀" => UnitTorusL2



local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
open Cubic.Warm

theorem flat_reserve (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ N in atTop, ∀ {A θ M C : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
    θ ≤ 1/5000000000 → ∀ (_ : Regime C N θ) (X : TangentV) {j : ℕ} (hj : j+1 < Tangent.Radii.count N A θ)
      {H : ℝ}, d.FlatScale X H → d.Allow X hj H := by
  obtain ⟨D,hD,h⟩ := stamp_price q.beta
  filter_upwards [reach_cost (K:=D),eventually_ge_atTop (800:ℝ)] with N hu hN
  intro A θ M C w s d hk hr X j hj H hf l hl t ht he y
  obtain ⟨hv,hy⟩ := d.double_step hr hj he
  have hz := d.narrow hN hj he.2
  have hi₀ := Nat.lt_of_succ_lt hj
  have hp : d.charge hi₀.le X ≤ (N^θ)^2*H := by
    rw [←d.reading_charge]
    exact (hf.readings _ hi₀.le).trans (le_mul_of_one_le_left hf.nonneg
      (one_le_pow₀ (Real.one_le_rpow d.fit.positive.le d.fit.power.le)))
  have hn := Alarm.Mass.pos t
  have hreq := hf.nonneg
  have hi := (d.site (Nat.le_of_lt (Nat.lt_of_succ_lt hj))).positive
  refine (h d _ X hl ht hz hv y).mono ?_
  rw [div_right_comm,mul_div_right_comm (Cubic.Warm.reach N) H (16:ℝ)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hh := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (div_nonneg hn.le hi.le) hy 5) hD) hp (d.charge_nn _ X) (by positivity)
  refine hh.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hu hk) hreq

end Board
end Gauge
end Critical.Shield.Method.Vary
