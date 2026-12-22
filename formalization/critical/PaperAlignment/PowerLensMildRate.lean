import PaperAlignment.EarlierBriefPanel
import PaperAlignment.EarlierFocusedRows
import PaperAlignment.PowerLensMildBid
import PaperAlignment.EarlierFocusedRate

/-! A common positive exponent for all resampled jumps and no distance penalty for the point estimate. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body Shot Room
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance mildRateUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000

variable {γ η α δ κ r R U A T ξ t : ℝ}


variable {ε χ : ℝ} {n : ℕ}


variable {β : ℝ} {q : Plan β}

def mildDelta (q : Plan β) {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100) (n : ℕ) (χ γ : ℝ) :=
  min χ (min (lensDecay q hσ uσ/10/focusDivisor n) (γ/4))

theorem mild_delta_pos (q : Plan β) {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100) (n : ℕ) (hχ : 0 < χ) (hγ : 0 < γ) :
    0 < mildDelta q hσ uσ n χ γ := by
  have hd : 0 < lensDecay q hσ uσ := (Room.lens_compact_pulse q hσ uσ).choose_spec.choose_spec.2.1
  have := focus_divisor_pos n
  unfold mildDelta
  positivity

theorem mild_delta_local (q : Plan β) {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100) (n : ℕ) (hχ : 0 < χ) (hγ : 0 < γ)
    (hA : 0 ≤ A) (hr : 0 < r) (hU : 0 ≤ U) :
    let E := earlierDecayFloor (mildDelta q hσ uσ n χ γ) A (U/r)
    0 ≤ E ∧ E ≤ 1 ∧ earlierDecayFloor χ A (U/r) ≤ E ∧
      Real.exp (-(lensDecay q hσ uσ*(U/focusDivisor n/r/10))) ≤ E ∧
      Real.exp (-(γ/2*(U/2/r))) ≤ E := by
  intro E
  let c := mildDelta q hσ uσ n χ γ
  have hc : 0 < c := mild_delta_pos q hσ uσ n hχ hγ
  have h₀ := div_nonneg hU hr.le
  have hh : min (c*(U/r)) A ≤ c*(U/r) := min_le_left _ _
  have h₁ : c ≤ χ := min_le_left _ _
  have h₂ : c ≤ lensDecay q hσ uσ/10/focusDivisor n := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : c ≤ γ/4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (le_min (mul_nonneg hc.le h₀) hA)),Real.exp_le_exp.mpr (neg_le_neg
      (min_le_min (mul_le_mul_of_nonneg_right h₁ h₀) le_rfl)),?_,?_⟩
  · exact Real.exp_le_exp.mpr (neg_le_neg (hh.trans
      ((mul_le_mul_of_nonneg_right h₂ h₀).trans_eq (by ring))))
  exact Real.exp_le_exp.mpr (neg_le_neg (hh.trans ((mul_le_mul_of_nonneg_right h₃ h₀).trans_eq (by ring))))

theorem mild_delta_space (q : Plan β) {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100) (hA : 0 ≤ A) (hU : 0 ≤ U) :
    let E := earlierDecayFloor (lensDecay q hσ uσ/10) A U
    Real.exp (-A) ≤ E ∧ E ≤ 1 ∧ Real.exp (-(lensDecay q hσ uσ*(U/10))) ≤ E := by
  intro E
  have hd : 0 < lensDecay q hσ uσ := (Room.lens_compact_pulse q hσ uσ).choose_spec.choose_spec.2.1
  refine ⟨Real.exp_le_exp.mpr (neg_le_neg (min_le_right _ _)),
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_min (by positivity) hA)),?_⟩
  exact Real.exp_le_exp.mpr (neg_le_neg ((min_le_left _ _).trans_eq (by ring)))

end Critical.Shield.Method.Vary.Gauge.Board

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildLawRowsearlierFocusedRowsUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {χ D₀ : ℝ}

variable {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100)
def mildSpaceAmount (d : Board s w N θ M) (X : TangentV) (k n f : ℕ)
    (b : BriefFullRule q hσ) (H κ η K₀ K₂ u Z : ℝ) :=
  let L := d.motionAmount X H κ η (↑(2*(f+2):ℕ)) K₀ u k
  let P₀ := briefPanelAmount b A n f u (d.paperMajor X H k) (H*Real.exp (-K₂*A))
  let E := earlierDecayFloor (lensDecay q hσ uσ/10) A u
  P₀ + ‖jumpSpacePrice (lensRawC q hσ uσ) u E‖ * Z + ((↑(2*(2*n)+1:ℕ)):ℝ)*L + Real.exp (-2*A)*H

def mildLocalAmount (d : Board s w N θ M) (X : TangentV) (k n f : ℕ)
    (g : EarlierDrift) (H κ η K₀ K₂ u U r Z D K χ γ : ℝ) :=
  let L := d.motionAmount X H κ η (↑(2*(f+2):ℕ)) K₀ u k
  let P₀ := driftAmount g A n f (U/2/r) (d.paperMajor X H k) (H*Real.exp (-K₂*A))
  let E := earlierDecayFloor (mildDelta q hσ uσ n χ γ) A (U/r)
  P₀ + ‖focusJumpChange (lensRawC q hσ uσ) D K*E‖ * Z + ((↑(2*(2*n)+1:ℕ)):ℝ)*(2*L) + Real.exp (-2*A)*H

def MildJumpRows (d : Board s w N θ M) (e : s.Shot y) (X : TangentV) (k n f : ℕ)
    (b : BriefFullRule q hσ) (g : EarlierDrift) (H κ η K₀ K₂ Z D K χ γ D₀ : ℝ) :=
  ∀ {l : ℕ}, k ≤ l → l ≤ k+1 → ∀ (hl : l ≤ endIndex) (p : PT),
    let V := d.shortRowEntry hσ hl X e.bound e.arc p
    (∀ u : ℝ, 0 ≤ u → u ≤ A^2 → u*Real.exp y ≤ dist p.1 p.2 →
      Bound ν₀ 128 V (d.mildSpaceAmount hσ uσ X k n f b H κ η K₀ K₂ u Z)) ∧
    ∀ u U : ℝ, 0 ≤ u → u*Real.exp y ≤ U → D₀*Real.exp y ≤ U → U ≤ A^2*Real.exp y →
      dist p.1 p.2 ≤ U/960 →
      (motionBoundary φ m ≤ u → ∀ j < l, u/2*Real.exp y + motionWindow M N θ * rad j ≤ U) →
      Bound ν₀ 128 (fun z => V z - (ν₀)[V | (rawInfo W (testing U p.1)).space] z)
        (d.mildLocalAmount hσ uσ X k n f g H κ η K₀ K₂ u U (Real.exp y) Z D K χ γ)

end Board
end Gauge
end Critical.Shield.Method.Vary
end
