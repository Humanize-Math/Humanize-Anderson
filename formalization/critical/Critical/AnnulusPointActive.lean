import Critical.AnnulusPointRitz

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularPointActiveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 185000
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


open Shot.Backheat

variable (hj : j < Tangent.Radii.count N A θ)

def spent (z : ℕ → Ω) (X : TangentV) :=
  ‖d.force (j:=j+1) (k:=j+1) hj hj X z - d.force (j:=j) (k:=j+1) hj.le hj X z‖

def activeBudget (X : TangentV) (z : ℕ → Ω) (x : UnitTorus) (M' : ℕ → ℝ) :=
  (h₀).ActiveMajor z (passing w A (r₀) X) (d.state (k:=j+1) hj X z) x
    (A^2*Real.sqrt (d.site (j:=j+1) hj).S) (level s N θ j) (level s N θ (j+1)) M'

def bill (X : TangentV) (z : ℕ → Ω) (E W₀ : ℝ) :=
  patchBill β (d.site (j:=j+1) hj).S (d.spent hj z X) E
    (scaling w A (r₀) X * W₀)

theorem jump_patch (hr : Regime C N θ)
    (ho : Room.WindowResponse (h₀) (d.motion hj X).response (d.motion hj X).off)
    (x : PT) :
    ∀ᵐ z ∂d.pointLaw (j+1), ∀ (M' : ℕ → ℝ) (E : ℝ),
      d.activeBudget hj X z x.2 M' →
      Edge (d.site (j:=j+1) hj) z x.2 (A^2*Real.sqrt (d.site (j:=j+1) hj).S) E →
      ‖d.transferJump hj X x z‖ ≤ d.bill hj X z E
        (Room.payment s (level s N θ j) (level s N θ (j+1)) M') := by
  let i := level s N θ j
  let k := level s N θ (j+1)
  have hi : i ≤ k := d.level_le hj (Nat.le_succ j) hr
  have ht : d.pointLaw (j+1) ≤ d.pointLaw j :=
    Measure.restrict_mono (Shot.later_safe (h₀) hi) le_rfl
  filter_upwards [d.follows hj hr ho,d.force_eq (j:=j+1) (k:=j+1) hj hj X,
    ae_mono ht (d.force_eq (k:=j+1) hj.le hj X)] with z hz h₁ h₂
  intro M' E hm hE
  let a := d.site (j:=j+1) hj
  have ha : a.S ≤ 1 := under ((d.radius_upper (show j+1 ≤ endIndex from hj)).trans
    (by linarith only [s.pos]))
  have h₃ := patch_jump a (h₀) z x (passing w A (r₀) X) (d.state (k:=j+1) hj X z)
    ha hi hm hE hz
  have hc : 0 ≤ scaling w A (r₀) X := (Shot.factor_pos A (r₀) w.2.1.2.1 X).le
  rw [transferJump,bill,spent,h₁,h₂,←smul_sub,Reading.jump_scale,norm_mul,
    Complex.norm_real,norm_smul,norm_neg,Real.norm_of_nonneg hc]
  refine (mul_le_mul_of_nonneg_left h₃ hc).trans_eq ?_
  unfold patchBill
  ring

end Board
end Gauge
end Critical.Shield.Method.Vary
