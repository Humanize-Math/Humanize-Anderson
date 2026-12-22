import PaperAlignment.PowerLensMildSums
import PaperAlignment.EarlierTrialStart
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildGainiEarlierTrialStart7Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
set_option Elab.async false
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
variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)
open Alarm.OffBall Alarm.Selection Shot
variable {K₀ : ℝ}
variable {x : UnitTorus} {z z' : ℕ → Ω} {H I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))
variable {F c ξ U₀ : ℝ} {d}
variable {V : Input} {γ η Z E K' : ℝ} {e}
variable {r U δ δ₀ : ℝ} {b : UnitTorus}
variable {a g : EarlierDrift} {hi : i ≤ endIndex} {X : TangentV} {Z₁ Z₂ Z₃ Z₄ Z₅ : ℝ}
variable {p : PT} {ν K₂ H₁ u : ℝ} {hk₀ : k < endIndex} {g₀ : TrueRule q}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "pairμ" => ((ℕ → Ω) × (ℕ → Ω))
variable {D₁ D₂ : Set (ℕ → Ω)}
open scoped ProbabilityTheory
variable {χ D₀ γ₀ ρ v Z₀ : ℝ} {a₁ a₂ : EarlierDrift}
variable {τ T S F₀ : ℝ} {a₀ : PulseInitial q} {g₁ g₂ : ℕ}


variable {σ : ℝ} (hσ : 0 < σ)

def mildFirstFactor (φ : UnitTorusMollifier) (m : Method q.setup) (N θ A κ η : ℝ) (f j : ℕ) :=
  max 2 (2*(jumpMotionFactor φ m N θ κ η f + (A^j*A^(f+2) + 1)) + 1)

theorem mild_first_polynomial (φ : UnitTorusMollifier) (m : Method q.setup)
    (θ κ η : ℝ) (f j : ℕ) :
    JumpPoly fun N A => mildFirstFactor φ m N θ A κ η f j := by
  unfold mildFirstFactor jumpMotionFactor motionPolynomial
  repeat' first | exact JumpPoly.const _ | apply JumpPoly.powA | apply JumpPoly.powN |
    apply JumpPoly.mul | apply JumpPoly.add | apply JumpPoly.norm | apply JumpPoly.sup

theorem mild_first_gain (hk : k < endIndex)
    (hH : 0 ≤ H₁)
    (hl : rad k ≤ Real.exp y) (hs : Real.exp y ≤ (n₀)^(f+2)*(r₀))
    (hQ : Real.exp (-A)*H₁ ≤ d.paperMajor X H₁ k)
    (hK : 2 ≤ K₀) (_hρ : 0 < ρ) (hr : ρ ≤ η) (hδ : ρ ≤ δ)
    (hu : 0 ≤ u) (hv : ρ*u ≤ A) (j : ℕ) :
    let Q := d.paperMajor X H₁ k
    let T := mildFirstFactor φ m N θ A κ η f j
    let Y := d.motionAmount X H₁ κ η (↑(2*(f+2):ℕ)) K₀ u k
    let P₀ := A^j*Real.exp (-(δ*u))*H₁+Real.exp (-K₀*A)*H₁
    Y+P₀+Real.exp (-2*A)*H₁ ≤ T*(Real.exp (-(ρ*u))*Q) ∧
    2*(Y+P₀)+Real.exp (-2*A)*H₁ ≤ T*(Real.exp (-(ρ*u))*Q) := by
  intro Q T Y P₀
  let Z := jumpMotionFactor φ m N θ κ η f
  let Y₀ := Real.exp (-(ρ*u))*Q
  have ha := s.pos
  have h₀' : 0 ≤ Q := (mul_nonneg (Real.exp_pos _).le hH).trans hQ
  have ht : 0 ≤ Y₀ := by unfold Y₀; positivity
  have hm := jump_motion_sum (κ:=κ) (f:=f) hk.le hH hQ hu hK hr hv
  obtain ⟨hf,he,_⟩ := jump_floors s.pos.le hH hK hQ hv
  have hd : P₀ ≤ (A^j*A^(f+2)+1)*Y₀ := by
    have hw := d.earlier_start_major hk hl hs hH X
    have hu' := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hδ hu))
    unfold P₀
    refine le_trans (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hu'
      (pow_nonneg ha.le j)) hw hH (by positivity)) he) (le_of_eq ?_)
    unfold Y₀ Q
    ring
  have hp : Y + P₀ ≤ (Z + (A^j*A^(f+2)+1))*Y₀ := by
    rw [add_mul]; exact add_le_add hm hd
  have hB : 2*(Z+(A^j*A^(f+2)+1))+1 ≤ T := le_max_right _ _
  have hx : 0 ≤ Z + (A^j*A^(f+2)+1) := by unfold Z jumpMotionFactor; positivity
  have h₁ : Z+(A^j*A^(f+2)+1)+1 ≤ T := le_trans
    (by linarith only [hx] : Z+(A^j*A^(f+2)+1)+1 ≤ 2*(Z+(A^j*A^(f+2)+1))+1) hB
  constructor
  · refine (add_le_add hp hf).trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h₁ ht))
    unfold Y₀ Q
    ring
  refine (add_le_add (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 2)) hf).trans
    (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hB ht))
  unfold Y₀ Q
  ring

end Board
end Gauge
end Critical.Shield.Method.Vary
end
