import PaperAlignment.EarlierFocusedPace

/-! Stepwise polynomial costs after all terms share a common exponential. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedSumsUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def jumpMotionFactor (φ : UnitTorusMollifier) (m : Method q.setup) (N θ κ η : ℝ) (f : ℕ) :=
  2*(Real.exp (η*motionBoundary φ m)*(1+‖motionPolynomial N θ (↑(2*(f+2):ℕ)) κ‖) + 6)

def jumpPanelFactor (g₀ : TrueRule q) (A : ℝ) (n f : ℕ) :=
  ((↑(2*(2*n)+1:ℕ)):ℝ)*(radialCost (half_pos g₀.hκ)*A^(f*2*5+127+f)*Real.exp (g₀.κ/6)) + 1

def jumpDriftFactor (g : EarlierDrift) (A : ℝ) (n f : ℕ) :=
  ((↑(2*(2*n)+1:ℕ)):ℝ)*(2*(radialCost g.hκ*A^(f*2*5+127+f) + 1)
    + (radialCost (half_pos g.hκ)*A^(f*2*5+127+f)*2 + (1+1)))

theorem jump_motion_sum (hk : k ≤ endIndex) (hH : 0 ≤ H₁) (hQ : Real.exp (-A)*H₁ ≤ d.paperMajor X H₁ k)
    (hu : 0 ≤ u) (hK : 2 ≤ K₀) (hη : ρ ≤ η) (h : ρ*u ≤ A) :
    d.motionAmount X H₁ κ η (↑(2*(f+2):ℕ)) K₀ u k ≤
      jumpMotionFactor φ m N θ κ η f*(Real.exp (-(ρ*u))*d.paperMajor X H₁ k) := by
  let Q := d.paperMajor X H₁ k
  have h₀' : 0 ≤ Q := (d.charge_nn hk X).trans (d.charge_le_paperMajor hk X hH)
  have he := (jump_floors s.pos.le hH hK hQ h).2.1
  have hh : Real.exp (-(η*(u-motionBoundary φ m))) ≤
      Real.exp (η*motionBoundary φ m)*Real.exp (-(ρ*u)) := by
    rw [←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hη hu])
  let D := motionPolynomial N θ (↑(2*(f+2):ℕ)) κ
  have hd : (1+D)*Q ≤ (1+‖D‖)*Q := mul_le_mul_of_nonneg_right
    (add_le_add le_rfl ((le_abs_self D).trans_eq (Real.norm_eq_abs _).symm)) h₀'
  have hj := (mul_le_mul_of_nonneg_left hd (Real.exp_pos (-(η*(u-motionBoundary φ m)))).le).trans
    (mul_le_mul_of_nonneg_right hh (by positivity))
  exact (mul_le_mul_of_nonneg_left (add_le_add hj (mul_le_mul_of_nonneg_left he
    (by norm_num : (0:ℝ) ≤ 6))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by
      unfold jumpMotionFactor D Q
      ring)

theorem jump_panel_sum {Q ε : ℝ} (hA : 0 ≤ A) (hQ : 0 ≤ Q)
    (hu : 0 ≤ u) (h₁ : ρ ≤ g₀.κ/6) (he : ε ≤ Real.exp (-(ρ*u))*Q) :
    earlierPanelAmount g₀ A n f u Q ε ≤ jumpPanelFactor g₀ A n f*(Real.exp (-(ρ*u))*Q) := by
  have h₀' := radialCost_nn (half_pos g₀.hκ)
  have hh : Real.exp (-(g₀.κ/6*(u-1))) ≤ Real.exp (g₀.κ/6)*Real.exp (-(ρ*u)) := by
    rw [←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right h₁ hu])
  have hj := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh (by positivity :
      0 ≤ radialCost (half_pos g₀.hκ)*A^(f*2*5+127+f))) hQ)
    (by positivity : 0 ≤ ((↑(2*(2*n)+1:ℕ)):ℝ))
  exact (add_le_add hj he).trans_eq (by unfold jumpPanelFactor; ring)

theorem jump_drift_sum {Q ε : ℝ} (hA : 0 ≤ A) (hQ : 0 ≤ Q)
    (hu : 0 ≤ u) (hv : u/2 ≤ v) (h₁ : ρ ≤ g.α/2) (h₂ : ρ ≤ g.κ/12)
    (he : ε ≤ Real.exp (-(ρ*u))*Q) :
    driftAmount g A n f v Q ε ≤ jumpDriftFactor g A n f*(Real.exp (-(ρ*u))*Q) := by
  have hh := radialCost_nn g.hκ
  have hh' := radialCost_nn (half_pos g.hκ)
  have h₃ : Real.exp (-(g.α*v)) ≤ Real.exp (-(ρ*u)) := Real.exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_right h₁ hu,mul_le_mul_of_nonneg_left hv g.hα.le])
  have h₄ : Real.exp (-(g.κ/6*v)) ≤ Real.exp (-(ρ*u)) := Real.exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_right h₂ hu,mul_le_mul_of_nonneg_left hv g.hκ.le])
  have h₅ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃
    (by positivity : 0 ≤ radialCost g.hκ*A^(f*2*5+127+f))) hQ
  have h₆ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₄
    (by positivity : 0 ≤ radialCost (half_pos g.hκ)*A^(f*2*5+127+f))) (by positivity : 0 ≤ 2*Q)
  have h₇ := add_le_add (mul_le_mul_of_nonneg_left (add_le_add h₅ he)
    (by norm_num : (0:ℝ) ≤ 2)) (add_le_add h₆ (add_le_add he he))
  exact (mul_le_mul_of_nonneg_left h₇ (by positivity : 0 ≤ ((↑(2*(2*n)+1:ℕ)):ℝ))).trans_eq
    (by unfold jumpDriftFactor; ring)
def jumpShortFactor (φ : UnitTorusMollifier) (m : Method q.setup) (g₀ : TrueRule q)
    (g : EarlierDrift) (N θ A κ η ρ Z D L : ℝ) (n f : ℕ) :=
  let T := jumpMotionFactor φ m N θ κ η f
  let c := ((↑(2*(2*n)+1:ℕ)):ℝ)
  let G := (9*(earlierC q)^2 + 3*(earlierC q)^2*Real.exp ρ)*Z
  let J := ‖focusJumpChange (earlierC q) D L‖*Z
  max 2 (max (jumpPanelFactor g₀ A n f + G + c*T + 1)
    (jumpDriftFactor g A n f + J + c*(2*T) + 1))

theorem jump_short_amount (hk : k ≤ endIndex) (hH : 0 ≤ H₁)
    (hQ : Real.exp (-A)*H₁ ≤ d.paperMajor X H₁ k)
    (hK : 2 ≤ K₀) (hP : JumpPace g₀ g n η χ γ E ρ) (hZ : 0 ≤ Z₀)
    (hu : 0 ≤ u) (hv : u ≤ E*A) :
    let Q := d.paperMajor X H₁ k
    let T := jumpShortFactor φ m g₀ g N θ A κ η ρ Z₀ D L n f
    d.jumpSpaceAmount X k n f g₀ H₁ κ η K₀ K₀ u (Z₀*Q) ≤ T*(Real.exp (-(ρ*u))*Q) ∧
    ∀ r U : ℝ, 0 < r → u*r ≤ U →
      d.jumpLocalAmount X k n f g H₁ κ η K₀ K₀ u U r (Z₀*Q) D L χ γ ≤
        T*(Real.exp (-(ρ*u))*Q) := by
  intro Q T
  have h₀' : 0 ≤ Q := (d.charge_nn hk X).trans (d.charge_le_paperMajor hk X hH)
  have he : ρ*u ≤ A := (mul_le_mul_of_nonneg_left hv hP.pos.le).trans (by
    rw [←mul_assoc]
    exact mul_le_of_le_one_left s.pos.le hP.window)
  obtain ⟨hb,_,hf⟩ := jump_floors s.pos.le hH hK hQ he
  let c := ((↑(2*(2*n)+1:ℕ)):ℝ)
  let W₀ := jumpMotionFactor φ m N θ κ η f
  have hc : 0 ≤ c := by unfold c;positivity
  have hm := jump_motion_sum (κ:=κ) (f:=f) hk hH hQ hu hK hP.motion he
  have h₁ := jump_panel_sum (n:=n) (f:=f) s.pos.le h₀' hu hP.panel hf
  have h₂ := jump_charge h₀' hZ hu hP.pos hP.compact he
  constructor
  · have hs : jumpPanelFactor g₀ A n f + (9*(earlierC q)^2 + 3*(earlierC q)^2*Real.exp ρ)*Z₀
        + c*W₀ + 1 ≤ T := (le_max_left _ _).trans (le_max_right _ _)
    have h₃ := add_le_add (add_le_add (add_le_add h₁ h₂) (mul_le_mul_of_nonneg_left hm hc)) hb
    refine h₃.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hs
      (by positivity : 0 ≤ Real.exp (-(ρ*u))*Q)))
    unfold Q W₀
    ring
  intro r U hr hU
  have h₁' : u/2 ≤ U/2/r := (le_div_iff₀ hr).mpr (by linarith only [hU])
  have h₄ := jump_drift_sum (n:=n) (f:=f) s.pos.le h₀' hu h₁' hP.height hP.diff hf
  have h₅ := jump_gain h₀' hu ((le_div_iff₀ hr).mpr hU) hP.input hP.pos he
  let C₀ := focusJumpChange (earlierC q) D L
  let E₀ := earlierDecayFloor (jumpDelta q n χ γ) A (U/r)
  have he₀ : 0 ≤ E₀ := (Real.exp_pos _).le
  have hj : ‖C₀*E₀‖*(Z₀*Q) ≤ ‖C₀‖*Z₀*(Real.exp (-(ρ*u))*Q) := by
    rw [norm_mul,Real.norm_of_nonneg he₀]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₅
      (by positivity : 0 ≤ ‖C₀‖*Z₀))
    unfold E₀
    ring
  have hs : jumpDriftFactor g A n f + ‖C₀‖*Z₀ + c*(2*W₀) + 1 ≤ T :=
    (le_max_right _ _).trans (le_max_right _ _)
  have h₆ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm
    (by norm_num : (0:ℝ) ≤ 2)) hc
  have h₇ := add_le_add (add_le_add (add_le_add h₄ hj) h₆) hb
  refine h₇.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hs
    (by positivity : 0 ≤ Real.exp (-(ρ*u))*Q)))
  unfold Q W₀
  ring

end Board
end Gauge
end Critical.Shield.Method.Vary