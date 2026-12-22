import Critical.TangentSweepPrice
import Critical.TangentSweepCollect
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sweepTariffFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance sweepTariffSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance sweepTariffBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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

theorem sweep_small (C : ℝ) (o : ℕ) :
    ∀ᶠ A in atTop, ∀ {S H} {k : ℕ}, (k:ℝ) ≤ A → Real.exp (-A/88)^2 ≤ S →
      0 ≤ H → H ≤ 4*(1+C)*Real.exp (-6*A/25) →
      ((k:ℝ)+1)*sweepPrice A S H o ≤ Real.exp (-A/6)/8 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),sweep_poly (9+oldPower o)
    (128*(1+C)) (by norm_num : (0:ℝ)<1/1000)]
    with A ha hp S H k hk hS hH hD
  have hn := zero_lt_one.trans_le ha
  have ht := (sq_pos_of_pos (Real.exp_pos _)).trans_le hS
  have hh : (k:ℝ)+1 ≤ 2*A := by linarith only [hk,ha]
  have hw : (⌊A⌋₊:ℝ)^8 ≤ A^8 := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hn.le) _
  have hx : strip 1 A = Real.exp (A/2048) := by
    unfold strip offsetGain
    congr 1
    norm_num
    ring
  have hg : A^(oldPower o)+strip 1 A ≤ 2*A^(oldPower o)*Real.exp (A/2048) := by
    rw [hx,mul_assoc,two_mul]
    exact add_le_add (le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp_iff.mpr (by positivity))) (le_mul_of_one_le_left
        (Real.exp_pos _).le (one_le_pow₀ ha))
  have hg' : 0 ≤ A^(oldPower o)+strip 1 A := by rw [hx]; positivity
  unfold sweepPrice
  rw [←add_div,←add_mul,le_div_iff₀ (by norm_num : (0:ℝ)<8)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hh (mul_le_mul hw
    (div_le_div₀ (by exact mul_nonneg (by positivity) (hH.trans hD))
      (mul_le_mul hg hD hH (by positivity)) (by positivity)
      (pow_le_pow_left₀ (sq_nonneg _) hS 3))
    (div_nonneg (mul_nonneg hg' hH) (by positivity)) (by positivity))
      (mul_nonneg (by positivity) (div_nonneg (mul_nonneg hg' hH) (by positivity)))
      (by positivity)) (by norm_num : (0:ℝ) ≤ 8)).trans ?_
  calc
    _ = (128*(1+C)*A^(9+oldPower o)) *
      (Real.exp (A/2048)*Real.exp (-6*A/25)/(Real.exp (-A/88)^2)^3) := by
        rw [pow_add]
        ring
    _ ≤ Real.exp (1/1000*A) *
      (Real.exp (A/2048)*Real.exp (-6*A/25)/(Real.exp (-A/88)^2)^3) :=
        mul_le_mul_of_nonneg_right hp (by positivity)
    _ ≤ _ := by
      rw [←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add,←Real.exp_sub,←Real.exp_add,Real.exp_le_exp]
      push_cast
      linarith only [ha]

end Board
end Gauge
end Critical.Shield.Method.Vary
