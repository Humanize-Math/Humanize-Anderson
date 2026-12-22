import PaperAlignment.PowerLensMildRate
import PaperAlignment.EarlierFocusedGrowth
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildPaceearlierFocusedPaceUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {p : PT} {ν K₂ H₁ u : ℝ} {hk₀ : k < endIndex} 
variable {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100) {g₀ : BriefFullRule q hσ}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "pairμ" => ((ℕ → Ω) × (ℕ → Ω))
variable {D₁ D₂ : Set (ℕ → Ω)}

open scoped ProbabilityTheory
variable {χ D₀ γ₀ ρ v Z₀ : ℝ} {a₁ a₂ : EarlierDrift}

structure MildPace (g₀ : BriefFullRule q hσ) (g : EarlierDrift) (n : ℕ) (η χ γ E ρ : ℝ) : Prop where
  pos : 0 < ρ
  window : ρ*E ≤ 1
  panel : ρ ≤ g₀.κ/6
  height : ρ ≤ g.α/2
  diff : ρ ≤ g.κ/12
  compact : ρ ≤ lensDecay q hσ uσ/10
  input : ρ ≤ mildDelta q hσ uσ n χ γ
  motion : ρ ≤ η

theorem mild_pace (g₀ : BriefFullRule q hσ) (g : EarlierDrift) (n : ℕ)
    (hη : 0 < η) (hχ : 0 < χ) (hγ : 0 < γ) (hE : 0 < E) :
    ∃ ρ : ℝ, MildPace hσ uσ g₀ g n η χ γ E ρ := by
  let ρ := min (min (min (1/E) (g₀.κ/6)) (min (g.α/2) (g.κ/12)))
    (min (min (lensDecay q hσ uσ/10) (mildDelta q hσ uσ n χ γ)) η)
  have he : 0 < lensDecay q hσ uσ := (Room.lens_compact_pulse q hσ uσ).choose_spec.choose_spec.2.1
  have hd := mild_delta_pos q hσ uσ n hχ hγ
  have h₁ := g.hα
  have h₂ := g.hκ
  have h₃ := g₀.hκ
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hr : ρ ≤ min (min (min (1/E) (g₀.κ/6)) (min (g.α/2) (g.κ/12)))
      (min (min (lensDecay q hσ uσ/10) (mildDelta q hσ uσ n χ γ)) η) := le_rfl
  simp only [le_min_iff] at hr
  exact ⟨ρ,hρ,(le_div_iff₀ hE).mp hr.1.1.1,hr.1.1.2,hr.1.2.1,hr.1.2.2,hr.2.1.1,hr.2.1.2,hr.2.2⟩
theorem mild_charge {Q : ℝ} (hQ : 0 ≤ Q) (hP : 0 ≤ Z₀)
    (hu : 0 ≤ u) (hρ : 0 < ρ) (hd : ρ ≤ lensDecay q hσ uσ/10) (h : ρ*u ≤ A) :
    ‖jumpSpacePrice (lensRawC q hσ uσ) u (earlierDecayFloor (lensDecay q hσ uσ/10) A u)‖ * (Z₀*Q) ≤
      (9*(lensRawC q hσ uσ)^2 + 3*(lensRawC q hσ uσ)^2*Real.exp ρ)*Z₀*(Real.exp (-(ρ*u))*Q) := by
  unfold jumpSpacePrice
  split
  · have hh : 0 ≤ earlierDecayFloor (lensDecay q hσ uσ/10) A u := (Real.exp_pos _).le
    rw [Real.norm_of_nonneg (by positivity)]
    calc
      _ = 9*(lensRawC q hσ uσ)^2*Z₀*(earlierDecayFloor (lensDecay q hσ uσ/10) A u * Q) := by ring
      _ ≤ 9*(lensRawC q hσ uσ)^2*Z₀*(Real.exp (-(ρ*u))*Q) :=
        mul_le_mul_of_nonneg_left (jump_gain hQ hu le_rfl hd hρ h) (by positivity)
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  next hu' =>
    rw [Real.norm_of_nonneg (by positivity)]
    have he : 1 ≤ Real.exp ρ*Real.exp (-(ρ*u)) := by
      rw [←Real.exp_add]
      exact Real.one_le_exp_iff.mpr (by linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge hu') hρ.le])
    calc
      _ ≤ (Real.exp ρ*Real.exp (-(ρ*u))) * (3*(lensRawC q hσ uσ)^2*(Z₀*Q)) :=
        le_mul_of_one_le_left (by positivity) he
      _ = 3*(lensRawC q hσ uσ)^2*Real.exp ρ*Z₀*(Real.exp (-(ρ*u))*Q) := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)

end Board
end Gauge
end Critical.Shield.Method.Vary
end
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildSumsearlierFocusedSumsUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {p : PT} {ν K₂ H₁ u : ℝ} {hk₀ : k < endIndex} 
variable {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100) {g₀ : BriefFullRule q hσ}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "pairμ" => ((ℕ → Ω) × (ℕ → Ω))
variable {D₁ D₂ : Set (ℕ → Ω)}

open scoped ProbabilityTheory
variable {χ D₀ γ₀ ρ v Z₀ : ℝ} {a₁ a₂ : EarlierDrift}

def mildPanelFactor (g₀ : BriefFullRule q hσ) (A : ℝ) (n f : ℕ) :=
  ((↑(2*(2*n)+1:ℕ)):ℝ)*(radialCost (half_pos g₀.hκ)*A^(f*2*5+127+f)*Real.exp (g₀.κ/6)) + 1
theorem mild_panel_sum {Q ε : ℝ} (hA : 0 ≤ A) (hQ : 0 ≤ Q)
    (hu : 0 ≤ u) (h₁ : ρ ≤ g₀.κ/6) (he : ε ≤ Real.exp (-(ρ*u))*Q) :
    briefPanelAmount g₀ A n f u Q ε ≤ mildPanelFactor hσ g₀ A n f*(Real.exp (-(ρ*u))*Q) := by
  have h₀' := radialCost_nn (half_pos g₀.hκ)
  have hh : Real.exp (-(g₀.κ/6*(u-1))) ≤ Real.exp (g₀.κ/6)*Real.exp (-(ρ*u)) := by
    rw [←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right h₁ hu])
  have hj := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh (by positivity :
      0 ≤ radialCost (half_pos g₀.hκ)*A^(f*2*5+127+f))) hQ)
    (by positivity : 0 ≤ ((↑(2*(2*n)+1:ℕ)):ℝ))
  exact (add_le_add hj he).trans_eq (by unfold mildPanelFactor; ring)

def mildShortFactor (φ : UnitTorusMollifier) (m : Method q.setup) (g₀ : BriefFullRule q hσ)
    (g : EarlierDrift) (N θ A κ η ρ Z D L : ℝ) (n f : ℕ) :=
  let T := jumpMotionFactor φ m N θ κ η f
  let c := ((↑(2*(2*n)+1:ℕ)):ℝ)
  let G := (9*(lensRawC q hσ uσ)^2 + 3*(lensRawC q hσ uσ)^2*Real.exp ρ)*Z
  let J := ‖focusJumpChange (lensRawC q hσ uσ) D L‖*Z
  max 2 (max (mildPanelFactor hσ g₀ A n f + G + c*T + 1)
    (jumpDriftFactor g A n f + J + c*(2*T) + 1))

theorem mild_short_amount (hk : k ≤ endIndex) (hH : 0 ≤ H₁)
    (hQ : Real.exp (-A)*H₁ ≤ d.paperMajor X H₁ k)
    (hK : 2 ≤ K₀) (hP : MildPace hσ uσ g₀ g n η χ γ E ρ) (hZ : 0 ≤ Z₀)
    (hu : 0 ≤ u) (hv : u ≤ E*A) :
    let Q := d.paperMajor X H₁ k
    let T := mildShortFactor hσ uσ φ m g₀ g N θ A κ η ρ Z₀ D L n f
    d.mildSpaceAmount hσ uσ X k n f g₀ H₁ κ η K₀ K₀ u (Z₀*Q) ≤ T*(Real.exp (-(ρ*u))*Q) ∧
    ∀ r U : ℝ, 0 < r → u*r ≤ U →
      d.mildLocalAmount hσ uσ X k n f g H₁ κ η K₀ K₀ u U r (Z₀*Q) D L χ γ ≤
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
  have h₁ := mild_panel_sum hσ (n:=n) (f:=f) s.pos.le h₀' hu hP.panel hf
  have h₂  := mild_charge hσ uσ h₀' hZ hu hP.pos hP.compact he
  constructor
  · have hs : mildPanelFactor hσ g₀ A n f + (9*(lensRawC q hσ uσ)^2 + 3*(lensRawC q hσ uσ)^2*Real.exp ρ)*Z₀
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
  let C₀ := focusJumpChange (lensRawC q hσ uσ) D L
  let E₀ := earlierDecayFloor (mildDelta q hσ uσ n χ γ) A (U/r)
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
end
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildPolyearlierFocusedGrowthUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {p : PT} {ν K₂ H₁ u : ℝ} {hk₀ : k < endIndex} 
variable {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100) {g₀ : BriefFullRule q hσ}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "pairμ" => ((ℕ → Ω) × (ℕ → Ω))
variable {D₁ D₂ : Set (ℕ → Ω)}

open scoped ProbabilityTheory
variable {χ D₀ γ₀ ρ v Z₀ : ℝ} {a₁ a₂ : EarlierDrift}

theorem mild_rows_polynomial (φ : UnitTorusMollifier) (m : Method q.setup) (g₀ : BriefFullRule q hσ)
    (a c g : EarlierDrift) (θ κ η ρ τ V D L D₀ : ℝ) (n f : ℕ) :
    JumpPoly fun N A =>
      2 * mildShortFactor hσ uσ φ m g₀ g N θ A κ η ρ (jumpFactor a c A n f V) D L n f * Real.exp (τ*D₀) := by
  unfold mildShortFactor jumpMotionFactor motionPolynomial mildPanelFactor jumpDriftFactor
    jumpFactor jumpAmount focusedPolynomial focusHeight focusVariation
  dsimp only
  repeat' first | exact JumpPoly.const _ | apply JumpPoly.powA | apply JumpPoly.powN |
    apply JumpPoly.mul | apply JumpPoly.add | apply JumpPoly.norm | apply JumpPoly.sup


end Board
end Gauge
end Critical.Shield.Method.Vary
end

