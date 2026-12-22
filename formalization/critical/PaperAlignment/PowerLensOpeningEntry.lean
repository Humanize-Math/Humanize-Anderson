import PaperAlignment.PowerLensOpeningRate

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulImmediateOpeningEntryulMildReadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)



local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y

set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)

variable {i l k : ℕ}



open Shot Tangent.FreeSum Alarm.OffBall
variable {r D v g : ℕ} {a₁ H κ G N₁ Q : ℝ} {X : TangentV} {E S : Set (ℕ → Ω)}
local notation "σ₀" => scaling w A (r₀) X


open Shot Rings

theorem opening_entry {b : ℕ} (a : ShortPulseInitial q hσ) (hk : k ≤ endIndex)
    (hA : 2304 ≤ A) (ha : 1+|a.C|+q.setup.potential ≤ A)
    (hs : Alarm.Thermal.Slender y)
    (hS : Real.exp y^2 ≤ A^i*s.startTime)
    (hX : TrialBudget s w (r₀) X (A^6*H))
    (hT : Capped ((ν₀).restrict ((h₀).safe (obs))) 256 (d.supplied X hk (obs))
      (2*A^b*(A^6*H)/s.startTime)) (p : PT) :
    Bound ((ν₀).restrict ((h₀).safe (obs))) 256
      (d.shortRowEntry hσ hk X e.bound e.arc p)
      (A^(openingPower i b)*H) := by
  let L₀ := lensStartL a A i
  have ht := s.startTime_pos
  have hA' := s.pos
  have hp := q.setup.bound
  have hl : q.setup.potential*A^i ≤ L₀ := le_add_of_nonneg_left (by positivity)
  have hc : a.C ≤ L₀ := by
    unfold L₀ lensStartL
    linarith only [le_abs_self a.C, show 0 ≤ q.setup.potential*A^i by positivity]
  have hl' : 1 ≤ L₀ := by
    unfold L₀ lensStartL
    linarith only [abs_nonneg a.C, show 0 ≤ q.setup.potential*A^i by positivity]
  have hs₀ : s.startTime ≤ (obsA).S :=
    (s.grid.first _ e.bound).trans (s.grid.onArc e.bound e.arc).before
  have hh : 0 ≤ H := nonneg_of_mul_nonneg_right hX.nn (pow_pos hA' 6)
  have hv : ‖kinetic (forward (r₀) w.2.1.2.1 X).2.1‖ ≤
      (obsA).S*(2*A^b*(A^6*H)/s.startTime) := by
    refine hX.drift.trans ?_
    have h₁ : 1 ≤ 2*A^b := one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (by linarith only [hA]))
    refine (le_mul_of_one_le_left hX.nn h₁).trans ?_
    rw [←mul_div_assoc,le_div_iff₀ ht,mul_comm _ s.startTime]
    exact mul_le_mul_of_nonneg_right hs₀ (by positivity)
  rw [←d.point_time e] at hS
  have hleg := d.lens_start_leg e a hs hS hl hc hl' (u:=1+|a.C|)
    (by positivity) (by linarith only [le_abs_self a.C])
  exact (d.opening_bound e hσ hk X (by positivity) hv hT hleg p).mono
    (opening_rate hσ a i b hA ha ht (obsA).positive.le hS hh)


end Board
end Gauge
end Critical.Shield.Method.Vary
end
