import Critical.SpatialRestartReadFinish
import Critical.TangentSlotNearMix
import Critical.TangentSlotReturn
import Critical.SpatialRestartRelaySpend
import Critical.SpatialRestartRelayApprox
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance relaySavingsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000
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
variable {i l : ℕ} {c : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))} [IsProbabilityMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance relaySavingsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance relaySavingsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)



local notation "size" => 15*(M*Real.log N)*rad j

open Shot

def relayWidth (a : PulseLensCharges q) := 1440000/a.κ

theorem relay_reduce (a : PulseLensCharges q) (c : ℝ) :
    ∀ᶠ A in atTop, ∀ {H S r R Y : ℝ}, 0 ≤ H → 0 < S → 0 < r → S ≤ r^2 →
      r ≤ 1 → S⁻¹ ≤ Real.exp A^6 → 0 ≤ Y → a.κ/6000*(R/r) ≤ A →
      4*(feeRate a.hκ*a.L^2)*(r^2/S)^5 ≤ Real.exp (a.κ/12000*(R/r)) →
      Y ≤ Real.exp (a.κ/12000*(R/r))*H →
      2*relayPrice a A c H S r Y R ≤ Real.exp (-(a.κ/6000*(R/r)))*H := by
  filter_upwards [relay_error a c] with A he H S r R Y hH hS hr ht hu hi hY hx hf hy
  have he' := (he hH hS ht (pow_le_one₀ hr.le hu) hi).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hx)) hH)
  have hl := relay_leg hr a.hκ hY rfl hf hy
  unfold relayPrice
  linarith only [he',hl]

theorem relay_wide (a : PulseLensCharges q) (hM : relayWidth a ≤ M) :
    ∀ᶠ N in atTop, ∀ {H S r A Y : ℝ}, 0 ≤ H → 0 < S → 0 < r →
      r^2/S ≤ A → A ≤ 2*N → Y ≤ N*H →
      let R := M*Real.log N*r
      4*(feeRate a.hκ*a.L^2)*(r^2/S)^5 ≤ Real.exp (a.κ/12000*(R/r)) ∧
      Y ≤ Real.exp (a.κ/12000*(R/r))*H ∧
      Real.exp (-(a.κ/6000*(R/r))) ≤ N^(-80:ℝ) := by
  let L := 4*(feeRate a.hκ*a.L^2)
  have hL : 0 ≤ L := mul_nonneg (by norm_num) (mul_nonneg (feeRate_nn _) (sq_nonneg _))
  have hm := (div_le_iff₀' a.hκ).mp hM
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (L*2^5)]
    with N hn hl H S r A Y hH hS hr hr' ha hy R
  have hN := zero_lt_one.trans_le hn
  have hx : R/r = M*Real.log N := mul_div_cancel_right₀ _ hr.ne'
  have hg := mul_le_mul_of_nonneg_right hm (Real.log_nonneg hn)
  have hb : N^6 ≤ Real.exp (a.κ/12000*(R/r)) := by
    rw [hx,←Real.log_le_iff_le_exp (by positivity),Real.log_pow]
    push_cast
    linarith only [hg,Real.log_nonneg hn]
  refine ⟨?_,hy.trans (mul_le_mul_of_nonneg_right
    ((le_self_pow₀ hn (by decide : (6:ℕ) ≠ 0)).trans hb) hH),?_⟩
  · refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (hr'.trans ha) 5) hL).trans ?_
    rw [mul_pow,←mul_assoc]
    exact (mul_le_mul_of_nonneg_right hl (pow_nonneg hN.le 5)).trans
      ((le_of_eq (pow_succ' N 5).symm).trans hb)
  rw [hx,Real.rpow_def_of_pos hN,Real.exp_le_exp]
  linarith only [hg,Real.log_nonneg hn]

end Board
end Gauge
end Critical.Shield.Method.Vary
