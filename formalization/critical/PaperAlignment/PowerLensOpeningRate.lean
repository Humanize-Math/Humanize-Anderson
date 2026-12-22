import PaperAlignment.PowerLensOpeningNormal

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulImmediateOpeningRateulMildReadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def openingPower (i b : ℕ) := 1 + (i+1)*4 + i + b + 6

theorem opening_rate (a : ShortPulseInitial q hσ) {S T : ℝ} (i b : ℕ)
    (hA : 2304 ≤ A) (ha : 1+|a.C|+q.setup.potential ≤ A)
    (ht : 0 < T) (hs : 0 ≤ S) (hst : S ≤ A^i*T) (hh : 0 ≤ H) :
    4*(12*(lensStartL a A i)^2)^2*S*(2*(2*A^b*(A^6*H)/T)) ≤
      A^(openingPower i b)*H := by
  have ha₁ : 1 ≤ A := by linarith only [hA]
  have ha₂ : 0 < A := by linarith only [hA]
  have hp := q.setup.bound
  have hk : 0 ≤ lensStartL a A i := by unfold lensStartL; positivity
  have hl : lensStartL a A i ≤ A^(i+1) := by
    unfold lensStartL
    rw [pow_succ']
    refine le_trans (add_le_add (le_mul_of_one_le_right
      (by positivity : 0 ≤ 1+|a.C|) (one_le_pow₀ (n:=i) ha₁)) le_rfl) ?_
    rw [←add_mul]
    exact mul_le_mul_of_nonneg_right ha (by positivity)
  have he : 4*(12*(lensStartL a A i)^2)^2*S*(2*(2*A^b*(A^6*H)/T)) ≤
      4*(12*(A^(i+1))^2)^2*(A^i*T)*(2*(2*A^b*(A^6*H)/T)) := by gcongr
  refine he.trans ?_
  unfold openingPower
  conv_rhs => rw [pow_add _ _ 6,pow_add _ _ b,pow_add _ _ i,pow_add _ 1, pow_one,pow_mul]
  calc
    _ = 2304 * (A^(i+1))^4 * A^i * A^b * A^6 * H := by field_simp; ring
    _ ≤ _ := by gcongr


end Board
end Gauge
end Critical.Shield.Method.Vary
end
