import Critical.TangentSweepRange
import Critical.TangentSweepGlobal
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sweepPriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2800000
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

local instance sweepPriceSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance sweepPriceBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

open Shot
local notation "PT" => UnitTorus × UnitTorus
local notation "Dᵣ" => UnitTorusDomain
local notation "ℓ₀" => level s N θ k
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => Real.sqrt (s.grid.t (ℓ₀+1))
local notation "window₀" => A^4*(t₀)


set_option maxHeartbeats 650000

theorem sweep_rough_price (q : Plan β) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {S}, Real.exp (-A/88)^2 ≤ S →
      sweepRoughFee q B A S ≤ Real.exp (10*A) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    sweep_poly 2 Reading.pulseCost zero_lt_one,
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop ((4/β^2)*(8*(β+1)))),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (|Room.crudeReserve q B|+1))]
    with A ha hp hβ hc S hS
  have hn := zero_lt_one.trans_le ha
  have ht := (sq_pos_of_pos (Real.exp_pos _)).trans_le hS
  have hP := Reading.pulseCost_nn
  have hb := q.beta
  rw [one_mul] at hp
  have hd : Reading.pulseCost*(⌊A⌋₊:ℝ)^2/S ≤ Real.exp (2*A) := by
    refine (div_le_div₀ (Real.exp_pos _).le
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (Nat.floor_le hn.le) 2) hP).trans hp) (sq_pos_of_pos (Real.exp_pos _)) hS).trans ?_
    rw [sq,←Real.exp_add,←Real.exp_sub,Real.exp_le_exp]
    linarith only [hn]
  have hr : |Room.crudeReserve q B| *Real.exp (2*A)+1 ≤ Real.exp (3*A) := by
    refine le_trans (b:=(|Room.crudeReserve q B|+1)*Real.exp (2*A)) ?_ ?_
    · rw [add_mul,one_mul]
      exact add_le_add le_rfl (Real.one_le_exp_iff.mpr (by positivity))
    exact (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add,show A+2*A=3*A by ring])
  unfold sweepRoughFee
  refine (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) hd 2)
    hβ (by positivity) (by positivity)) hr (by positivity) (by positivity)).trans ?_
  rw [sq,← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [hn]

theorem sweep_rough_small (q : Plan β) (B C c : ℝ) :
    ∀ᶠ A in atTop, ∀ {S H}, Real.exp (-A/88)^2 ≤ S → 0 ≤ H →
      H ≤ 4*(1+C)*Real.exp (-6*A/25) →
      sweepRoughFee q B A S * (4*Real.exp (c*A)*H)*Real.exp (-((c+100)*A)) ≤
        Real.exp (-A/6)/8 := by
  filter_upwards [sweep_rough_price q B,eventually_ge_atTop (1:ℝ),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (32*(4*(1+C))))]
    with A hP ha he S H hS hH hD
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<8)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul (hP hS) (mul_le_mul_of_nonneg_left hD (by positivity))
      (by positivity) (Real.exp_pos _).le) (Real.exp_pos _).le) (by norm_num : (0:ℝ) ≤ 8)).trans ?_
  calc
    _ = (32*(4*(1+C))) *
      (Real.exp (10*A)*Real.exp (c*A)*Real.exp (-6*A/25)*Real.exp (-((c+100)*A))) := by ring
    _ ≤ Real.exp A * (Real.exp (10*A)*Real.exp (c*A)*Real.exp (-6*A/25)*Real.exp (-((c+100)*A))) :=
      mul_le_mul_of_nonneg_right he (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
      linarith only [ha]

end Board
end Gauge
end Critical.Shield.Method.Vary
