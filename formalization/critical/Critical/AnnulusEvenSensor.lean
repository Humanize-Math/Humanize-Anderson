import Critical.AnnulusEvenExcess

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularEvenSensorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



open Room
local notation "δ₀" => 10*q.setup.δ
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X

theorem state_scale (hk : k ≤ endIndex)  {l : ℕ} (hl : l ≤ s.grid.k) :
    ∀ᵐ z ∂(ν₀).restrict ((h₀).safe l), (σ₀)*‖d.state hk X z l‖ =
      ‖(h₀).tangentJet l z (forward (r₀) w.2.1.2.1 X) - d.U hk X l z‖ := by
  let v := (v₀)
  let c := (σ₀)
  have hc : 0 < c := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hv : (-c) • v = (forward (r₀) w.2.1.2.1 X) := by
    unfold v passing
    rw [smul_smul,neg_mul_neg,mul_inv_cancel₀ hc.ne',one_smul]
  filter_upwards [(h₀).tangentJet_eq d.room hl v] with z hz
  change c * ‖(h₀).jet v s.surface l z + (d.motion hk X).response l z‖ =
    ‖(h₀).tangentJet l z (forward (r₀) w.2.1.2.1 X) - c • (d.motion hk X).response l z‖
  rw [←hv,map_smul,hz]
  calc
    _ = ‖(-c) • ((h₀).jet v s.surface l z + (d.motion hk X).response l z)‖ := by
      rw [_root_.norm_smul (-c) ((h₀).jet v s.surface l z + (d.motion hk X).response l z),norm_neg,Real.norm_of_nonneg hc.le]
    _ = _ := by rw [smul_add,sub_eq_add_neg,neg_smul,neg_smul]

def sensor (hk : k ≤ endIndex)  (l : ℕ) (z : ℕ → Ω) (x : UnitTorus) :=
  (σ₀)*‖(h₀).vectorRate l z (v₀) (d.state hk X z l) x‖

def sensorCost (q : Plan β) (K : ℝ) :=
  2 * (K^2/(10*q.setup.δ)+1)*137/(10*q.setup.δ)

theorem sensorCost_nn (q : Plan β) (K : ℝ) : 0 ≤ sensorCost q K := by
  have hh := q.setup.pos
  unfold sensorCost
  positivity

theorem sensor_bound (hk : k ≤ endIndex)  {l : ℕ} (hl : l < s.grid.k)
    (hp : RateProbes s K) (z : ℕ → Ω) (x : UnitTorus) :
    d.sensor (X:=X) hk l z x ≤ sensorCost q K * (‖(forward (r₀) w.2.1.2.1 X)‖*s.reserve+(σ₀)*‖d.state hk X z l‖) := by
  let v := (v₀)
  let c := (σ₀)
  let D := d.state hk X z l
  let η := ‖v‖*s.reserve+‖D‖
  have hn := s.reserve_pos
  have hη : 0 ≤ η := by unfold η; positivity
  have hδ : 0 < (δ₀) := mul_pos (by norm_num) q.setup.pos
  have hc : 0 < c := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hv : c*‖v‖ = ‖(forward (r₀) w.2.1.2.1 X)‖ := by
    unfold v passing
    rw [_root_.norm_smul,norm_neg,Real.norm_of_nonneg (inv_nonneg.mpr hc.le),
      ←mul_assoc,mul_inv_cancel₀ hc.ne',one_mul]
  have hv' : ‖(h₀).vectorRate l z v D x‖ ≤ sensorCost q K*η := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (sensorCost_nn _ _) hη)]
    intro i
    rw [Real.norm_eq_abs]
    refine ((h₀).global_slope hl z v D _ _ (hp l hl x i)).trans ?_
    have he := price_velocity (s:=s) (v:=v) (D:=D) (η:=η) hl
      (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (by positivity))
    refine (mul_le_mul_of_nonneg_left
      (he.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (s.grid.unit _ hl) hδ.le) (by positivity))) (by positivity)).trans_eq ?_
    unfold sensorCost
    ring
  refine (mul_le_mul_of_nonneg_left hv' hc.le).trans_eq ?_
  unfold η
  rw [←hv]
  unfold D c
  ring

end Board
end Gauge
end Critical.Shield.Method.Vary

