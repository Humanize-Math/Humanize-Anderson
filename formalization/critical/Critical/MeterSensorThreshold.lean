import Critical.MeterSensorDistant
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sensorWidthFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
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


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance sensorWidthSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance sensorWidthBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

variable {γ t : ℝ} {d} {p : Ends}
local notation "w₀" => saved (s:=s) (i+1)
local notation "B₀" => 1024*(Real.exp A^39)^11*Real.sqrt (Room.leak A γ)

def ringFee (A γ : ℝ) := 1024*(Real.exp A^39)^11*Real.sqrt (Room.leak A γ)

theorem ringFee_pos (A γ : ℝ) : 0 ≤ ringFee A γ := by
  unfold ringFee
  positivity

theorem ringFee_price (hA : 1 ≤ A) (hu : 54000+2*c ≤ γ)
    (hh : 0 ≤ H) :
    ringFee A γ * (3*Real.exp (c*A)*H+3*Real.exp (c*A)*H) ≤ Real.exp (-320*A)*H/4 := by
  have hp := zero_le_one.trans hA
  have h₁ : 24576 ≤ Real.exp (25000*A) := by
    linarith only [Real.add_one_le_exp (25000*A),hA]
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
  have he : Real.sqrt (leak A γ) = Real.exp ((7*A-(γ*A))/2) := by
    rw [leak,←Real.exp_nat_mul,← Real.exp_add,Real.sqrt_eq_rpow,←Real.exp_mul]
    push_cast
    congr 1
    ring
  unfold ringFee
  rw [he]
  calc
    _ = 24576*((Real.exp A^39)^11*Real.exp ((7*A-(γ*A))/2)*Real.exp (c*A))*H := by ring
    _ ≤ Real.exp (25000*A)*((Real.exp A^39)^11*Real.exp ((7*A-(γ*A))/2)*Real.exp (c*A))*H :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (by positivity)) hh
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ hh
      rw [←pow_mul,←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
      push_cast
      linarith only [hA,mul_le_mul_of_nonneg_right hu hp]

theorem ring_threshold (hγ : 7 ≤ γ) :
    ∀ᶠ A : ℝ in atTop, 200000 ≤ A ∧ Rings.ringGain ≤ Real.exp A ∧
      4608*(A^2*Real.exp (-A/100)) ≤ 1 ∧ leak A γ ≤ 1  := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(2:ℕ):ℝ)
    (1/100) (by norm_num)).const_mul 4608
  rw [mul_zero] at ht
  filter_upwards [eventually_ge_atTop 200000,
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop Rings.ringGain),
    ht.eventually (ge_mem_nhds zero_lt_one)] with A ha hb hh
  refine ⟨ha,hb,?_,?_⟩
  · rw [show -A/100 = -(1/100)*A by ring, ← Real.rpow_natCast]
    exact hh
  · rw [leak,←Real.exp_nat_mul,←Real.exp_add,Real.exp_le_one_iff]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hγ (show 0 ≤ A by linarith only [ha])]

end Board
end Gauge
end Critical.Shield.Method.Vary
