import Critical.AnnulusEvenPaid

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularEvenLocalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



open Shot.Backheat Room

theorem power_small : ∀ᶠ A : ℝ in atTop, Real.exp (-A) ≤ (A^32)⁻¹ := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(32:ℕ)) 1 (by norm_num)).eventually
      (ge_mem_nhds (show (0:ℝ) < 1 by norm_num))] with A ha he
  rw [←one_div,le_div_iff₀ (by positivity),mul_comm]
  simpa only [Real.rpow_natCast,neg_one_mul] using he

theorem sensor_limit (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hp : m.Profiles) :
    ∀ᶠ N in atTop, ∀ {A θ M C : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), Regime C N θ →
      ∀ {c H : ℝ} {X : TangentV} {j : ℕ},
        d.Higher X 256 H c → d.Sensors X j H c → d.LocalPaid X j H := by
  obtain ⟨b,K,hb,hp⟩ := hp
  obtain ⟨L,hL⟩ := eventually_atTop.1 <| (Method.meshes hp q.setup).and
    ((Gauge.account W φ m B).and ((Real.tendsto_exp_atTop.eventually
      (eventually_ge_atTop (sensorCost q K))).and power_small))
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop (credit m * (16 * coefficient β))]
    with N hn hn'
  intro A θ M C s w d hr c H X j hh hs
  obtain ⟨hm,ha,hk,hl⟩ := hL A (hn.trans d.fit.low)
  have he : RateProbes s K := by
    intro i hi y k
    refine le_trans (Method.weight_lower (Real.sqrt_pos.mpr (s.grid.pos _)) ?_ hb y _) (hm s.grid i hi y k)
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one,(s.grid.unit _ hi).trans_eq (one_pow _).symm⟩
  exact d.sensor_paid hr hh he hk (ha s) hl (hn'.trans d.fit.low) hs

end Board
end Gauge
end Critical.Shield.Method.Vary

