import PaperAlignment.EarlierFocusedRelative
import PaperAlignment.EarlierFocusedBudget

/-! The normalized charge in the tangent row has the units of the original probe price. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedPaymentsUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000
set_option Elab.async false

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

variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

open Alarm.OffBall Alarm.Selection Shot

variable {K₀ : ℝ}

variable {x : UnitTorus} {z z' : ℕ → Ω} {H I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))

variable {F c ξ U₀ : ℝ} {d}

variable {V : Input} {γ η Z E K' : ℝ} {e}


variable {hi : i ≤ endIndex} {X : TangentV} {r U : ℝ} {b : UnitTorus}
local notation "σ₀" => scaling w A (r₀) X

def focusFund (d : Board s w N θ M) (hi : i ≤ endIndex) (X : TangentV)
    (x : UnitTorus) (z : ℕ → Ω) (r : ℝ) (g : EarlierDrift) :=
  let T := d.current hi hi X z
  let a := d.site hi
  let p := pulsePrice (r^2) a.S (g.L*A^2) A g.κ
  let v := pulseLoss (r^2) a.S (g.L*A^2) A g.γ
  scaling w A (r₀) X*(p*(Real.exp (2*g.κ)*focusRms a.positive T (scaling w A (r₀) X) x (A^3*r) g.κ)) +
    Real.exp A * (v*(a.S*‖T‖))

def focusCorrection (d : Board s w N θ M) (hi : i ≤ endIndex) (X : TangentV)
    (b : UnitTorus) (z z' : ℕ → Ω) (r U E : ℝ) (g : EarlierDrift) :=
  let a := d.site hi
  let p := pulsePrice (r^2) a.S (g.L*A^2) A g.κ
  let V := focusRms a.positive (d.current hi hi X z - d.current hi hi X z')
    (scaling w A (r₀) X) b r g.κ
  scaling w A (r₀) X*(p*(Real.exp (2*g.κ*(U/480/r))*V/E))

theorem focus_absolute_funded {hi : i ≤ endIndex} {X : TangentV} (g : EarlierDrift) (hr : 0 < r) :
    (scaling w A (r₀) X)*r^2*d.focusAbsolute hi X x z r g.L g.κ g.γ ≤ d.focusFund hi X x z r g := by
  let a := d.site hi
  let v := pulseLoss (r^2) a.S (g.L*A^2) A g.γ
  have hb : 0 < a.S := a.positive
  have hs : 0 < (scaling w A (r₀) X) := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hv : 0 ≤ v := by unfold v pulseLoss;positivity
  have h₁ := le_mul_of_one_le_left
    (by positivity : 0 ≤ v*(a.S*‖d.current hi hi X z‖)) (Real.one_le_exp_iff.mpr s.pos.le)
  unfold focusAbsolute focusFund focusUnit
  dsimp only
  refine le_trans (le_of_eq ?_) (add_le_add le_rfl h₁)
  unfold v a
  field_simp
  ring

theorem focus_relative_funded {hi : i ≤ endIndex} {X : TangentV} (g : EarlierDrift) (hr : 0 < r) (he : Real.exp (-A) ≤ E) :
    (scaling w A (r₀) X)*r^2*d.focusRelative hi X x b z z' r U g.L g.κ g.γ E ≤
    3*(d.focusFund hi X x z r g + d.focusFund hi X x z' r g +
      d.focusCorrection hi X b z z' r U E g) := by
  let a := d.site hi
  let v := pulseLoss (r^2) a.S (g.L*A^2) A g.γ
  have hb : 0 < a.S := a.positive
  have hs : 0 < (scaling w A (r₀) X) := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hv : 0 ≤ v := by unfold v pulseLoss;positivity
  have he' := (Real.exp_pos _).trans_le he
  have h₁ : E⁻¹ ≤ Real.exp A := (inv_le_inv₀ he' (Real.exp_pos _)).mpr he |>.trans_eq
    (by rw [Real.exp_neg,inv_inv])
  have h₂ (T : Op) := mul_le_mul_of_nonneg_right h₁
    (by positivity : 0 ≤ v*(a.S*‖T‖))
  unfold focusRelative focusFund focusUnit focusCorrection
  dsimp only
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (add_le_add le_rfl (h₂ _)) (add_le_add le_rfl (h₂ _))) le_rfl) (by norm_num))
  unfold v a
  field_simp
  ring

#print axioms focus_absolute_funded
#print axioms focus_relative_funded
end Board
end Gauge
end Critical.Shield.Method.Vary