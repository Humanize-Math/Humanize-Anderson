import Critical.SpatialRestartReadFinish
import Critical.TangentSlotNearMix
import Critical.TangentSlotReturn
import Critical.TangentSlotPulseLens
import Critical.TangentSlotNearDecay
import Critical.TangentSlotNearSaving
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance relaySpendFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance relaySpendSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance relaySpendBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)



local notation "size" => 15*(M*Real.log N)*rad j

open Shot

theorem relay_error (a : PulseLensCharges q) (c : ℝ) :
    ∀ᶠ A in atTop, ∀ {H S t : ℝ}, 0 ≤ H → 0 < S → S ≤ t → t ≤ 1 →
      S⁻¹ ≤ Real.exp A^6 →
      4*liveError A c H (a.D+a.L) a.γ a.T a.ε S t ≤ Real.exp (-A)*H := by
  filter_upwards [eventually_ge_atTop (10:ℝ),shifted_cross_small a.hγ c (a.D+a.L),
    shifted_cross_small a.hε c a.T]
    with A ha h₁ h₂ H S t hh hs hu ht hv
  have hp : 1 ≤ A := by linarith only [ha]
  have he : a.T/t ≤ a.T*A/S^2 :=
    div_le_div₀ (by have := a.hT; positivity) (le_mul_of_one_le_right a.hT.le hp)
      (sq_pos_of_pos hs) ((show S^2 ≤ S by rw [sq]; exact mul_le_of_le_one_right hs.le (hu.trans ht)).trans hu)
  have hc : (a.T/t)^2*Real.exp (-(a.ε*A^2))*(4*Real.exp (c*A)*H) ≤
      crossFee A c a.T a.ε S * H := by
    have ha' := one_le_pow₀ (Real.one_le_exp_iff.mpr (zero_le_one.trans hp)) (n:=9)
    have hq : (a.T/t)^2*4 ≤ 72*Real.exp A^9*(a.T*A/S^2)^2*3 := by
      have hl' : 4 ≤ 72*Real.exp A^9*3 := by linarith only [ha']
      rw [mul_right_comm _ _ (3:ℝ),mul_comm]
      have := a.hT
      have := hs.trans_le hu
      exact mul_le_mul hl' (pow_le_pow_left₀ (by positivity) he 2) (sq_nonneg _) (by positivity)
    unfold crossFee
    exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right hq
      (show 0 ≤ Real.exp (-(a.ε*A^2))*Real.exp (c*A)*H by positivity)).trans_eq (by ring))
  have hk : 8*Real.exp (-330*A) ≤ Real.exp (-A) := by
    rw [show -A = 329*A + -330*A by ring,Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp (329*A),ha]) (Real.exp_pos _).le
  unfold liveError
  linarith only [hc,mul_le_mul_of_nonneg_right hk hh,
    mul_le_mul_of_nonneg_right (h₁ hs hv) hh,mul_le_mul_of_nonneg_right (h₂ hs hv) hh]

theorem relay_leg {α t r κ Y D : ℝ}
    (hr : 0 < r) (hκ : 0 < κ)
    (hY : 0 ≤ Y)
    (hx : α = κ/12000*(R/r))
    (hf : 4*(feeRate hκ*D^2)*(r^2/t)^5 ≤ Real.exp α)
    (hy : Y ≤ Real.exp α*H) :
    4*((r^2)^3 * legCost hκ D r t Y R) ≤ Real.exp (-(κ/6000*(R/r)))*H := by
  have hp : 0 < (r^2)^3 := by positivity
  have hn := quietRate_pos κ R r
  have he := mul_le_mul_of_nonneg_right
    (mul_le_mul hf hy hY (Real.exp_pos _).le) hn.le
  calc
    _ = (4*(feeRate hκ*D^2)*(r^2/t)^5*Y)*quietRate κ R r := by
      unfold Shot.Thermal.legCost
      rw [←mul_assoc _ _ (quietRate _ _ _),mul_div_cancel₀ _ hp.ne']
      ring
    _ ≤ _ := he
    _ = Real.exp (-(κ/6000*(R/r)))*H := by
      rw [←mul_assoc, mul_right_comm _ H]
      unfold quietRate
      rw [←Real.exp_add,←Real.exp_add]
      congr 2
      rw [hx]
      ring

end Board
end Gauge
end Critical.Shield.Method.Vary
