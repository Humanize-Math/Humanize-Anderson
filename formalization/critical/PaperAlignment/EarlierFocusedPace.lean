import PaperAlignment.EarlierFocusedFar

/-! One positive rate for all pieces. Absorb the finite-window cutoff and the exceptional-set errors with the floor in the current block majorant. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedPaceUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

structure JumpPace (g₀ : TrueRule q) (g : EarlierDrift) (n : ℕ) (η χ γ E ρ : ℝ) : Prop where
  pos : 0 < ρ
  window : ρ*E ≤ 1
  panel : ρ ≤ g₀.κ/6
  height : ρ ≤ g.α/2
  diff : ρ ≤ g.κ/12
  compact : ρ ≤ earlierDecay q/10
  input : ρ ≤ jumpDelta q n χ γ
  motion : ρ ≤ η

theorem jump_pace (g₀ : TrueRule q) (g : EarlierDrift) (n : ℕ)
    (hη : 0 < η) (hχ : 0 < χ) (hγ : 0 < γ) (hE : 0 < E) :
    ∃ ρ : ℝ, JumpPace g₀ g n η χ γ E ρ := by
  let ρ := min (min (min (1/E) (g₀.κ/6)) (min (g.α/2) (g.κ/12)))
    (min (min (earlierDecay q/10) (jumpDelta q n χ γ)) η)
  have he : 0 < earlierDecay q := (Room.compact_pulse q).choose_spec.choose_spec.2.1
  have hd := jump_delta_pos q n hχ hγ
  have h₁ := g.hα
  have h₂ := g.hκ
  have h₃ := g₀.hκ
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hr : ρ ≤ min (min (min (1/E) (g₀.κ/6)) (min (g.α/2) (g.κ/12)))
      (min (min (earlierDecay q/10) (jumpDelta q n χ γ)) η) := le_rfl
  simp only [le_min_iff] at hr
  exact ⟨ρ,hρ,(le_div_iff₀ hE).mp hr.1.1.1,hr.1.1.2,hr.1.2.1,hr.1.2.2,hr.2.1.1,hr.2.1.2,hr.2.2⟩

theorem jump_floors {Q : ℝ} (hA : 0 ≤ A) (hH : 0 ≤ H₁) (hK : 2 ≤ K₀)
    (hQ : Real.exp (-A)*H₁ ≤ Q) (h : ρ*u ≤ A) :
    let T := Real.exp (-(ρ*u))*Q
    Real.exp (-2*A)*H₁ ≤ T ∧ Real.exp (-K₀*A)*H₁ ≤ T ∧ H₁*Real.exp (-K₀*A) ≤ T := by
  intro T
  have he : Real.exp (-2*A)*H₁ ≤ T := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hQ (Real.exp_pos _).le)
    rw [←mul_assoc,←Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [h])) hH
  have hf : Real.exp (-K₀*A)*H₁ ≤ T := le_trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (by linarith only [mul_le_mul_of_nonneg_right hK hA])) hH) he
  exact ⟨he,hf,(mul_comm _ _).le.trans hf⟩

theorem jump_gain {Q : ℝ} (hQ : 0 ≤ Q) (he : 0 ≤ u) (hv : u ≤ v) (hd : ρ ≤ δ) (hρ : 0 < ρ)
    (ht : ρ*u ≤ A) :
    earlierDecayFloor δ A v * Q ≤ Real.exp (-(ρ*u))*Q := by
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg (le_min
    (mul_le_mul hd hv he (hρ.le.trans hd)) ht))) hQ

theorem jump_charge {Q : ℝ} (hQ : 0 ≤ Q) (hP : 0 ≤ Z₀)
    (hu : 0 ≤ u) (hρ : 0 < ρ) (hd : ρ ≤ earlierDecay q/10) (h : ρ*u ≤ A) :
    ‖jumpSpacePrice (earlierC q) u (earlierDecayFloor (earlierDecay q/10) A u)‖ * (Z₀*Q) ≤
      (9*(earlierC q)^2 + 3*(earlierC q)^2*Real.exp ρ)*Z₀*(Real.exp (-(ρ*u))*Q) := by
  unfold jumpSpacePrice
  split
  · have hh : 0 ≤ earlierDecayFloor (earlierDecay q/10) A u := (Real.exp_pos _).le
    rw [Real.norm_of_nonneg (by positivity)]
    calc
      _ = 9*(earlierC q)^2*Z₀*(earlierDecayFloor (earlierDecay q/10) A u * Q) := by ring
      _ ≤ 9*(earlierC q)^2*Z₀*(Real.exp (-(ρ*u))*Q) :=
        mul_le_mul_of_nonneg_left (jump_gain hQ hu le_rfl hd hρ h) (by positivity)
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  next hu' =>
    rw [Real.norm_of_nonneg (by positivity)]
    have he : 1 ≤ Real.exp ρ*Real.exp (-(ρ*u)) := by
      rw [←Real.exp_add]
      exact Real.one_le_exp_iff.mpr (by linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge hu') hρ.le])
    calc
      _ ≤ (Real.exp ρ*Real.exp (-(ρ*u))) * (3*(earlierC q)^2*(Z₀*Q)) :=
        le_mul_of_one_le_left (by positivity) he
      _ = 3*(earlierC q)^2*Real.exp ρ*Z₀*(Real.exp (-(ρ*u))*Q) := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)

def jumpFactor (a c : EarlierDrift) (A : ℝ) (n f : ℕ) (V : ℝ) :=
  jumpAmount n V (focusedPolynomial a c A n f) 1

theorem jump_factor_nn (a c : EarlierDrift) (V : ℝ) (n f : ℕ) (hA : 0 ≤ A) :
    0 ≤ jumpFactor a c A n f V := by
  have h₁ := radialCost_nn a.hκ
  have h₂ := radialCost_nn c.hκ
  have h₃ := radialCost_nn (half_pos c.hκ)
  unfold jumpFactor jumpAmount focusedPolynomial focusHeight focusVariation
  positivity

theorem jump_factor_mul (a c : EarlierDrift) (V : ℝ) (n f : ℕ) (Q : ℝ) :
    jumpAmount n V (focusedPolynomial a c A n f * Q) Q = jumpFactor a c A n f V * Q := by
  unfold jumpFactor jumpAmount
  ring

end Board
end Gauge
end Critical.Shield.Method.Vary