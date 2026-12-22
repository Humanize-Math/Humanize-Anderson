import PaperAlignment.EarlierUniErrors

/-! One paid error for either original or truncated representation in the physical trial norm. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniClipErrorsUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 5600000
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


open Shot
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)

local notation "EP" => Op × Input × (ℕ → Op)
local notation "CRow" => C(UnitTorus,ℝ)
local notation "obs" => s.grid.firstFace y
local notation "n₀" => (⌊A⌋₊:ℝ)
variable {v : ℕ → Ω} {X : TangentV} {O : EP}
variable {σ : ℝ} {a : EarlierDrift} {x : UnitTorus} {p : PT}
open SignedKernel

open Alarm.OffBall Alarm.Selection
variable {κ G Y m₀ D δ ξ F c Z γ S U J₀ : ℝ} {w₀ z z' : ℕ → Ω} {H : Finset ℕ}
variable {b : UnitTorus} {d} {e}
local notation "jt" => s.grid.t (j+1)

variable {ω T E α C' : ℝ} {O' : EP}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))
local notation "t₀" => s.grid.t (j+1)

variable {hσ : 0 < σ} {uσ : σ ≤ 1/100} {g : EarlierDrift}
variable {δ₀ C₀ K' : ℝ} {Y₁ Y₂ : EP → ℝ}

variable {b₀ : EarlierDrift} {B₀ : ℝ} {K₀ K₁ K₂ K₃ : PT → ℂ}

variable {D₀ D₁ D₂ D₃ D₄ J₁ C₁ γ₀ χ : ℝ} {E₀ E₁ E₂ E₃ Y₀ Y₃ Y₄ Y₅ : (ℕ → Ω) → ℝ}
local notation "dep" => largePower θ (chosenPower Z) (2*n)
local notation "ξ₀" => Room.focusedExponent m

variable {rule : BriefRule q hσ} {P₀ : ℝ} {Y₆ : (ℕ → Ω) → ℝ}
local notation "Duo" => (PT → ℂ) × (PT → ℂ)

variable {D₅ : ℝ} {Λ Λ' Λ'' : Set (ℕ → Ω)}

def uniClipErrorWeight (c G B : ℝ) :=
  (1 + 1 + (‖(2:ℝ)‖*(‖c‖*(‖G‖+1)) + ‖2*(c*G)‖)) +
    (‖(3:ℝ)‖ + ‖(4:ℝ)‖*(‖B‖*(1+1+1)) + 1) + 1

def uniClipErrors (c G B : ℝ) (E₁ E₂ E₃ Y₀ Y₁ Y₂ Y₃ Y₄ : (ℕ → Ω) → ℝ) (v : ℕ → Ω) :=
  ‖Y₂ v+Y₀ v+(2*(c*(G*E₁ v+E₂ v)) + 2*(c*G)*Y₁ v)‖ +
    ‖uniPairError B (E₁ v) (E₂ v) (E₃ v) (Y₃ v) + Y₄ v‖ + ‖Y₄ v‖

omit [Nonempty Ω] in
theorem uni_clip_errors_pay {ρ : ℕ} (hρ : ρ ≠ 0)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {A H K₂ : ℝ} {Y₁ Y₂ : (ℕ → Ω) → ℝ} (hA : 10 ≤ A) (he : uniClipErrorWeight c G B₀ ≤ A)
    (h₁ : Bound ν₀ ρ E₁ (Real.exp (-(K₂+2)*A)*H))
    (h₂ : Bound ν₀ ρ E₂ (Real.exp (-(K₂+2)*A)*H))
    (h₃ : Bound ν₀ ρ E₃ (Real.exp (-(K₂+2)*A)*H))
    (hy₀ : Bound ν₀ ρ Y₀ (Real.exp (-(K₂+2)*A)*H))
    (hy₁ : Bound ν₀ ρ Y₁ (Real.exp (-(K₂+2)*A)*H))
    (hy₂ : Bound ν₀ ρ Y₂ (Real.exp (-(K₂+2)*A)*H))
    (hy₃ : Bound ν₀ ρ Y₃ (Real.exp (-(K₂+2)*A)*H))
    (hy₄ : Bound ν₀ ρ Y₄ (Real.exp (-(K₂+2)*A)*H)) :
    let E := uniClipErrors c G B₀ E₁ E₂ E₃ Y₀ Y₁ Y₂ Y₃ Y₄
    Bound ν₀ ρ E (Real.exp (-K₂*A)*H) ∧
      ∀ (x : UnitTorus) (U : ℝ), Bound (twins W (testing U x)) ρ
        (fun z => E z.1 + E z.2) (Real.exp (-K₂*A)*H) := by
  intro E
  have hc := ((((h₁.scale G).add h₂ hρ).scale c).scale 2).add (hy₁.scale (2*(c*G))) hρ
  have hs := (hy₂.add hy₀ hρ).add hc hρ
  have hp := ((hy₃.scale 3).add ((((h₁.add h₃ hρ).add h₂ hρ).scale B₀).scale 4) hρ).add hy₄ hρ
  have ht := (hs.norm.add hp.norm hρ).add hy₄.norm hρ
  have hH := nonneg_of_mul_nonneg_right h₁.pos (Real.exp_pos _)
  have he' : Bound ν₀ ρ E (Real.exp (-(K₂+1)*A)*H) := by
    refine ht.mono (le_trans (le_of_eq ?_) (le_trans
      (mul_le_mul_of_nonneg_right (he.trans (by linarith only [Real.add_one_le_exp A] : A ≤ Real.exp A))
        h₁.pos) ?_))
    · unfold uniClipErrorWeight
      ring
    rw [←mul_assoc,←Real.exp_add,show A + -(K₂+2)*A = -(K₂+1)*A by ring]
  constructor
  · exact he'.mono (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hA])) hH)
  intro x U
  let hinfo := (OffBall.rawInfo W (testing U x)).le
  have hh := (he'.lift _ (Twin.first ν₀ hinfo)).add (he'.lift _ (Twin.second ν₀ hinfo)) hρ
  refine hh.mono ?_
  rw [←two_mul,←mul_assoc]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith only [hA,Real.add_one_le_exp A] : 2 ≤ Real.exp A) (Real.exp_pos _).le) hH).trans_eq ?_
  rw [←Real.exp_add,show A + -(K₂+1)*A = -K₂*A by ring]

theorem uni_clip_error {Y₁ Y₂ : (ℕ → Ω) → ℝ} (v : ℕ → Ω) :
    uniPairError B₀ (E₁ v) (E₂ v) (E₃ v) (Y₃ v) + Y₄ v + Y₄ v ≤
      uniClipErrors c G B₀ E₁ E₂ E₃ Y₀ Y₁ Y₂ Y₃ Y₄ v := by
  unfold uniClipErrors
  refine add_le_add (le_trans ?_ (le_add_of_nonneg_left (norm_nonneg _))) ?_
  · simpa only [Real.norm_eq_abs] using le_abs_self
      (uniPairError B₀ (E₁ v) (E₂ v) (E₃ v) (Y₃ v) + Y₄ v)
  exact (le_abs_self _).trans_eq (Real.norm_eq_abs _).symm

theorem uni_clip_single_error {Y₁ Y₂ : (ℕ → Ω) → ℝ} (v : ℕ → Ω) :
    Y₂ v+Y₀ v+(2*(c*(G*E₁ v+E₂ v))+2*(c*G)*Y₁ v) ≤
      uniClipErrors c G B₀ E₁ E₂ E₃ Y₀ Y₁ Y₂ Y₃ Y₄ v := by
  unfold uniClipErrors
  refine le_trans (le_trans ?_ (le_add_of_nonneg_right (norm_nonneg _)))
    (le_add_of_nonneg_right (norm_nonneg _))
  exact (le_abs_self _).trans_eq (Real.norm_eq_abs _).symm


end Board
end Gauge
end Critical.Shield.Method.Vary
end