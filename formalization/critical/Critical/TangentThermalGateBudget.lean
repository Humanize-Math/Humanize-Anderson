import Critical.TangentThermalGateAggregate
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalGateBudgetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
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


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


theorem gate_poly (m : Method q.setup) (o : ℕ) {A : ℝ} (ha : 1 ≤ A) :
    sensorBudget m (gateWidth A o) ≤ sensorBudget m 2 * A^((o+2)*4) := by
  have hh : 2*(gateWidth A o + 2) ≤ 2*(2+2)*(A^(o+2)) := by
    unfold gateWidth
    linarith only [one_le_pow₀ ha (n:=o+2)]
  unfold sensorBudget
  rw [pow_mul,mul_assoc _ _ ((A^(o+2))^4),←mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold gateWidth; positivity) hh _)
    (mul_nonneg (responseGain_nonneg _) m.d.squareConstant_nonneg)

theorem gate_local_cost (m : Method q.setup) (o : ℕ) :
    ∀ᶠ A in atTop, ∀ {S H : ℝ}, 0 < S → 0 ≤ H →
      gatePrice q A S o * (q.setup.loss.K*A*
        (sensorBudget m (gateWidth A o)*(Real.exp (A/8000)*H))) ≤ Real.exp (A/4000)*H/S^3/4 := by
  let c : ℝ := ((heatPeak/β)*(heatPeak/β+1)*q.setup.M)*q.setup.loss.K*sensorBudget m 2
  let k := (o+1)+((o+2)*4)
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) (1/8000) (by norm_num)).const_mul c
  rw [mul_zero] at he
  filter_upwards [eventually_ge_atTop (1:ℝ),
    he.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4))]
    with A ha he S H hS hH
  rw [Real.rpow_natCast,neg_mul,Real.exp_neg,← mul_assoc,←div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)] at he
  have hk := q.setup.loss.pos
  have hp := gatePrice_nonneg q (by positivity : 0 ≤ A) hS.le o
  calc
    _ ≤ gatePrice q A S o * (q.setup.loss.K*A*
        ((sensorBudget m 2*A^((o+2)*4))*(Real.exp (A/8000)*H))) := by
      gcongr; exact gate_poly m o ha
    _ = c*A^k*Real.exp (A/8000)*H/S^3 := by
      unfold k
      rw [pow_add _ (o+1) ((o+2)*4),pow_succ _ o]
      unfold c gatePrice
      ring
    _ ≤ (1/4*Real.exp (1/8000*A))*Real.exp (A/8000)*H/S^3 := by gcongr
    _ = _ := by
      rw [mul_assoc (1/4:ℝ),← Real.exp_add,show 1/8000*A+A/8000 = A/4000 by ring]
      ring

theorem gate_costs (m : Method q.setup) (o : ℕ) {γ : ℝ} (hγ : 0 < γ) (c : ℝ) :
    ∀ᶠ A in atTop, Real.exp A^7*Real.exp (-(γ*A^2)) ≤ 1 ∧
      ∀ {S H : ℝ}, 0 < S → S ≤ 1 → 0 ≤ H →
        gatePrice q A S o * (q.setup.loss.K*A*
          (sensorBudget m (gateWidth A o)*(Real.exp (A/8000)*H))) +
        gateError A γ * (4*(Real.exp (c*A)*H)) ≤ Real.exp (A/4000)*H/S^3/2 := by
  filter_upwards [gate_local_cost m o,eventually_ge_atTop ((14+c)/γ),
    eventually_ge_atTop (7/γ),eventually_ge_atTop (64000:ℝ)]
    with A hl hk he ha
  have hn₀ : 0 ≤ A := by linarith
  constructor
  · rw [←Real.exp_nat_mul,←Real.exp_add, Real.exp_le_one_iff]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hγ).mp he) hn₀]
  intro S H hs hs' hh
  have h₁ : gateError A γ * Real.exp (c*A) ≤ 1 := by
    rw [gateError,←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add,Real.exp_le_one_iff]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hγ).mp hk) hn₀]
  have h₂ : gateError A γ * (4*(Real.exp (c*A)*H)) ≤ Real.exp (A/4000)*H/S^3/4 := by
    have hu : 16 ≤ Real.exp (A/4000) := by linarith only [Real.add_one_le_exp (A/4000),ha]
    have hv := (mul_le_mul_of_nonneg_right hu hh).trans (le_div_self
      (by positivity : 0 ≤ Real.exp (A/4000)*H) (by positivity) (pow_le_one₀ hs.le hs' (n:=3)))
    linarith only [hv,mul_le_mul_of_nonneg_right h₁ hh]
  linarith only [hl hs hh,h₂]

end Board
end Gauge
end Critical.Shield.Method.Vary
