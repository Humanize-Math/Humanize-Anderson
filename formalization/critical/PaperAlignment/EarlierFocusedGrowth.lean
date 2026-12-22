import PaperAlignment.EarlierFocusedSums

/-! Verify the finite collection of polynomial factors by closure under products and sums. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedGrowthUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def JumpPoly (F : ℝ → ℝ → ℝ) :=
  ∃ D : ℕ, ∀ᶠ N in atTop, ∀ A ≥ N, ‖F N A‖ ≤ A^D

namespace JumpPoly
variable {F₀ G₀ : ℝ → ℝ → ℝ}

theorem const (a : ℝ) : JumpPoly fun _ _ => a := by
  refine ⟨1,?_⟩
  filter_upwards [eventually_ge_atTop ‖a‖] with N hN A hA
  rw [pow_one]; exact hN.trans hA

theorem powA (n : ℕ) : JumpPoly fun _ A => A^n := by
  refine ⟨n,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with N hN A hA
  rw [Real.norm_of_nonneg (pow_nonneg (hN.trans hA) _)]

theorem powN (a : ℝ) : JumpPoly fun N _ => N^a := by
  refine ⟨⌈a⌉₊,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with N hN A hA
  have hn := zero_le_one.trans hN
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hn _)]
  exact (Real.rpow_le_rpow_of_exponent_le hN (Nat.le_ceil a)).trans
    ((Real.rpow_natCast _ _).le.trans (pow_le_pow_left₀ hn hA _))

theorem norm (h : JumpPoly F₀) : JumpPoly fun N A => ‖F₀ N A‖ := by
  obtain ⟨D,h⟩ := h
  refine ⟨D,?_⟩
  filter_upwards [h] with N h A hA
  rw [norm_norm]
  exact h A hA

theorem mul (h : JumpPoly F₀) (h' : JumpPoly G₀) :
    JumpPoly fun N A => F₀ N A * G₀ N A := by
  obtain ⟨D,h⟩ := h
  obtain ⟨D',h'⟩ := h'
  refine ⟨D+D',?_⟩
  filter_upwards [h,h'] with N h h' A hA
  rw [norm_mul,pow_add]
  exact mul_le_mul (h A hA) (h' A hA) (norm_nonneg _) ((norm_nonneg _).trans (h A hA))

theorem combine (h : JumpPoly F₀) (h' : JumpPoly G₀)
    {J : ℝ → ℝ → ℝ} (hj : ∀ a b, ‖J a b‖ ≤ ‖a‖+‖b‖) :
    JumpPoly fun N A => J (F₀ N A) (G₀ N A) := by
  obtain ⟨D,h⟩ := h
  obtain ⟨D',h'⟩ := h'
  refine ⟨max D D'+1,?_⟩
  filter_upwards [h,h',eventually_ge_atTop (2:ℝ)] with N h h' hn A hA
  have ha := hn.trans hA
  have ha' : 1 ≤ A := by linarith only [ha]
  refine (hj _ _).trans ((add_le_add
    ((h A hA).trans (pow_le_pow_right₀ ha' (le_max_left D D')))
    ((h' A hA).trans (pow_le_pow_right₀ ha' (le_max_right D D')))).trans ?_)
  rw [←two_mul,pow_succ']
  exact mul_le_mul_of_nonneg_right ha (pow_nonneg (zero_le_one.trans ha') _)

theorem add (h : JumpPoly F₀) (h' : JumpPoly G₀) :
    JumpPoly fun N A => F₀ N A + G₀ N A := h.combine (J:=(·+·)) h' norm_add_le

theorem sup (h : JumpPoly F₀) (h' : JumpPoly G₀) :
    JumpPoly fun N A => max (F₀ N A) (G₀ N A) := by
  refine h.combine (J:=max) h' ?_
  intro a b
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left (norm_nonneg _)
  rw [max_eq_left h]; exact le_add_of_nonneg_right (norm_nonneg _)
end JumpPoly

theorem jump_rows_polynomial (φ : UnitTorusMollifier) (m : Method q.setup) (g₀ : TrueRule q)
    (a c g : EarlierDrift) (θ κ η ρ τ V D L D₀ : ℝ) (n f : ℕ) :
    JumpPoly fun N A =>
      2 * jumpShortFactor φ m g₀ g N θ A κ η ρ (jumpFactor a c A n f V) D L n f * Real.exp (τ*D₀) := by
  unfold jumpShortFactor jumpMotionFactor motionPolynomial jumpPanelFactor jumpDriftFactor
    jumpFactor jumpAmount focusedPolynomial focusHeight focusVariation
  dsimp only
  repeat' first | exact JumpPoly.const _ | apply JumpPoly.powA | apply JumpPoly.powN |
    apply JumpPoly.mul | apply JumpPoly.add | apply JumpPoly.norm | apply JumpPoly.sup

#print axioms jump_rows_polynomial

end Board
end Gauge
end Critical.Shield.Method.Vary