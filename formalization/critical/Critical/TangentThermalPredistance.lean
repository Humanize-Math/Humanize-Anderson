import Critical.TangentThermalPrelimits
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalDistanceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)}


variable {d}

def crossFee (A c D γ r : ℝ) :=
  72*Real.exp A^9*(D*A/r^2)^2*Real.exp (-(γ*A^2))*(3*Real.exp (c*A))

theorem Scalable.cross_dist (h : d.Scalable X H c)
    (hi : i ≤ endIndex) (hr : ReadySwitch s) (hβ : 1/β ≤ Real.exp A)
    {D γ : ℝ} (hg : 0 < γ) (hμ : μ ≤ ν₀)
    {F G F' G' : (ℕ → Ω) → H₀}
    (hF : ∀ᵐ z ∂μ, ‖F' z‖ ≤ D*A/(d.site hi).S^2 ∧
      ‖F z-F' z‖ ≤ D*A/(d.site hi).S^2*Real.exp (-(γ*A^2)))
    (hG : ∀ᵐ z ∂μ, ‖G' z‖ ≤ D*A/(d.site hi).S^2 ∧
      ‖G z-G' z‖ ≤ D*A/(d.site hi).S^2*Real.exp (-(γ*A^2))) :
    Capped μ 128 (fun z => d.cross hi X F G z - d.cross hi X F' G' z)
      (crossFee A c D γ (d.site hi).S*H) := by
  let b := d.site hi
  let v := forward (r₀) w.2.1.2.1 X
  have hs := s.scheduled d.fit d.small hi
  have hp := hr.2.2 (h₀) hs.bound hs.arc
  have ht : b.S⁻¹ ≤ Real.exp A^6 := by
    change (RealAxis.HeatSymbol.time (-(rtime i)))⁻¹ ≤ _
    rw [RealAxis.HeatSymbol.time,neg_neg]
    exact hp.start
  obtain ⟨Y,hY,hy⟩ := h.old_charge hi
  rw [crossFee,mul_assoc _ (3*Real.exp (c*A))]
  refine (hY.capped.mono_measure hμ).weighted (by positivity) ?_
  filter_upwards [hF,hG,ae_mono hμ hy] with z hf hj hz
  have hu : ‖b.G z‖ ≤ Real.exp A :=
    (b.solve z).choose_spec.2.trans ((div_le_div_of_nonneg_right
      ((h₀).observation_time hs.bound hs.arc) q.beta.le).trans hβ)
  refine (Shot.patch_bridge b z v.2.1 (d.force hi hi X z) (d.current hi hi X z)
    (d.current_eq hi hi X z) hf.1 hj.1 hf.2 hj.2
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    (Real.one_le_exp_iff.mpr s.pos.le) hu (hp.bare z) ht hz).trans ?_
  rw [Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)

end Board
end Gauge
end Critical.Shield.Method.Vary
