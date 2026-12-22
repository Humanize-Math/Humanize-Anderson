import PaperAlignment.EarlierFocusedSupport
import PaperAlignment.EarlierProbeAll

/-! Initial-window polynomial estimates for the row and its two-sample modulus. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedBaseUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3500000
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

def jumpBaseFactor (φ : UnitTorusMollifier) (m : Method q.setup) (a : PulseInitial q)
    (N θ A κ η S : ℝ) (f g : ℕ) :=
  let Z := jumpMotionFactor φ m N θ κ η f
  let i := (f+2)*2+4
  let P := ‖earlierStartCost a A i (i*g)‖ * Real.exp (a.γ/2*max 20000000 a.C) * A^(f+2)
  max 2 (max (Z+P+1) (‖S‖*(4*A^(f+2)) + 2*Z + 1))

theorem jump_base_poly (φ : UnitTorusMollifier) (m : Method q.setup) (a : PulseInitial q)
    (θ κ η τ D₀ J F : ℝ) (f g l : ℕ) :
    JumpPoly fun N A =>
      let i := (f+2)*2+4
      let S := earlierFirstTariff q A J F i (i*l)
      2 * jumpBaseFactor φ m a N θ A κ η S f g * Real.exp (τ*D₀) := by
  unfold jumpBaseFactor jumpMotionFactor motionPolynomial earlierStartCost earlierStartPrice
    bareCost earlierStartL earlierFirstTariff initialCost
  dsimp only
  simp only [div_eq_mul_inv,sq]
  repeat' first | exact JumpPoly.const _ | apply JumpPoly.powA | apply JumpPoly.powN |
    apply JumpPoly.mul | apply JumpPoly.add | apply JumpPoly.norm | apply JumpPoly.sup

theorem jump_base_estimates {hk : k < endIndex}
    (hX : ‖forward (r₀) w.2.1.2.1 X‖ ≤ H₁)
    (hl : rad k ≤ Real.exp y) (hs : Real.exp y ≤ (n₀)^(f+2)*(r₀))
    (hQ : Real.exp (-A)*H₁ ≤ d.paperMajor X H₁ k)
    (hK : 2 ≤ K₀) (_hρ : 0 < ρ) (hr : ρ ≤ η) (hδ : ρ ≤ a₀.γ/2)
    (hu : 0 ≤ u) (hv : ρ*u ≤ A) :
    let Q := d.paperMajor X H₁ k
    let T := jumpBaseFactor φ m a₀ N θ A κ η S f g₁
    let Y := d.motionAmount X H₁ κ η (↑(2*(f+2):ℕ)) K₀ u k
    let i := (f+2)*2+4
    let P₀ := earlierStartCost a₀ A i (i*g₁)*earlierStartFactor a₀ u*(A^(f+2)*Q)
    Y+P₀+Real.exp (-2*A)*H₁ ≤ T*(Real.exp (-(ρ*u))*Q) ∧
    ∀ R : ℝ, ρ*u ≤ δ*(R/Real.exp y) →
      S*shortSize s (forward (r₀) w.2.1.2.1 X)*earlierDecayFloor δ A (R/Real.exp y)
        + 2*Y+Real.exp (-2*A)*H₁ ≤ T*(Real.exp (-(ρ*u))*Q) := by
  intro Q T Y i P₀
  let Z := jumpMotionFactor φ m N θ κ η f
  let D := earlierStartCost a₀ A i (i*g₁)
  let G := Real.exp (a₀.γ/2*max 20000000 a₀.C)
  have hH := (norm_nonneg _).trans hX
  have ha := s.pos
  have h₀' : 0 ≤ Q := (mul_nonneg (Real.exp_pos _).le hH).trans hQ
  have hm := jump_motion_sum (κ:=κ) (f:=f) hk.le hH hQ hu hK hr hv
  have hf := (jump_floors s.pos.le hH hK hQ hv).1
  constructor
  · have hh : earlierStartFactor a₀ u ≤ G * Real.exp (-(ρ*u)) := by
      unfold G earlierStartFactor
      rw [←Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hδ hu])
    have hd : D ≤ ‖D‖ := (le_abs_self _).trans_eq (Real.norm_eq_abs _).symm
    have hg : Z+‖D‖*G*A^(f+2)+1 ≤ T := (le_max_left _ _).trans (le_max_right _ _)
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul hd hh (Real.exp_pos _).le
      (norm_nonneg _)) (by positivity : 0 ≤ A^(f+2)*Q)
    refine (add_le_add (add_le_add hm h₁) hf).trans
      (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hg
        (by positivity : 0 ≤ Real.exp (-(ρ*u))*Q)))
    unfold Q Z
    ring
  intro R hR
  let v₀ := forward (r₀) w.2.1.2.1 X
  have hh : shortSize s v₀ ≤ 4*(A^(f+2)*Q) :=
    (short_basic s v₀).trans (mul_le_mul_of_nonneg_left
      (hX.trans (d.earlier_start_major hk hl hs hH X)) (by norm_num))
  have hd : S ≤ ‖S‖ := (le_abs_self _).trans_eq (Real.norm_eq_abs _).symm
  have he : earlierDecayFloor δ A (R/Real.exp y) ≤ Real.exp (-(ρ*u)) :=
    Real.exp_le_exp.mpr (neg_le_neg (le_min hR hv))
  have h₁ := mul_le_mul (mul_le_mul hd hh (shortSize_nn s v₀) (norm_nonneg _))
    he (Real.exp_pos _).le (by positivity)
  have h₂ : ‖S‖*(4*A^(f+2)) + 2*Z + 1 ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  have h₃ := mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2)
  refine (add_le_add (add_le_add h₁ h₃) hf).trans
    (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h₂
      (by positivity : 0 ≤ Real.exp (-(ρ*u))*Q)))
  unfold Q Z
  ring

#print axioms jump_base_poly

end Board
end Gauge
end Critical.Shield.Method.Vary