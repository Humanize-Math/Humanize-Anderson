import PaperAlignment.EarlierUniClipMass

/-! An eventual deterministic threshold pays for both compact truncations at the same moment order. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniClipBudgetUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def UniClipData (m : Method q.setup) (b₀ a g : EarlierDrift) (B σ A : ℝ) (f : ℕ) :=
  let Z := (Room.focusedExponent m-21)*A
  Z ≤ b₀.κ/6*A^3 ∧ Z ≤ a.κ/6*A^3 ∧ Z ≤ g.κ/6*A^3 ∧
  Real.exp (-Z)*uniClipMass b₀ a g B A f*shortProbeConstant σ ≤ uniToll m A

theorem uni_clip_rate (m : Method q.setup) (t : EarlierDrift) :
    ∀ᶠ A in atTop, (Room.focusedExponent m-21)*A ≤ t.κ/6*A^3 := by
  filter_upwards [eventually_ge_atTop ((Room.focusedExponent m-21)/(t.κ/6)),
    eventually_ge_atTop (1:ℝ)] with A h ha
  have ht := t.hκ
  have hh := (div_le_iff₀' (by positivity : 0 < t.κ/6)).mp h
  refine (mul_le_mul_of_nonneg_right hh (zero_le_one.trans ha)).trans ?_
  rw [mul_assoc,←sq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (by decide)) (by positivity)

theorem uni_clip_budget (m : Method q.setup) (b₀ a g : EarlierDrift) (B₀ σ : ℝ) (f : ℕ) :
    ∀ᶠ A in atTop, Real.exp (-((Room.focusedExponent m-21)*A))*uniClipMass b₀ a g B₀ A f*
      shortProbeConstant σ ≤ uniToll m A := by
  let c := shortProbeConstant σ
  let X := 3*(stripPulse b₀.hκ*b₀.L)^2 *
    (radialCost (show 0 < b₀.κ/2/4 from div_pos (half_pos b₀.hκ) (by norm_num)))^2*c
  let Y := 8*B₀*(uniHalfMass a 1 f+uniHalfMass g 1 f)*c
  have ht : Tendsto (fun A : ℝ => X*(A^(f*2*7+6)*Real.exp (-A))+
      Y*(A^(f*2*9+42)*Real.exp (-A))) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (f*2*7+6)).const_mul X).add
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (f*2*9+42)).const_mul Y)
  filter_upwards [ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1))] with A hA
  have hu : uniClipMass b₀ a g B₀ A f*c ≤ Real.exp A := by
    rw [←div_le_one (Real.exp_pos A),div_eq_mul_inv,←Real.exp_neg]
    refine le_trans (le_of_eq ?_) hA
    unfold X Y uniClipMass uniHalfMass
    simp only [one_pow]
    ring
  refine (le_trans (le_of_eq (mul_assoc _ _ _))
    (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le)).trans_eq ?_
  unfold uniToll
  rw [←Real.exp_add]
  congr 1
  ring


theorem uni_clip_data (m : Method q.setup) (b₀ a g : EarlierDrift) (B₀ σ : ℝ) (f : ℕ) :
    ∀ᶠ A in atTop, UniClipData m b₀ a g B₀ σ A f := by
  filter_upwards [uni_clip_rate m b₀,uni_clip_rate m a,uni_clip_rate m g,
    uni_clip_budget m b₀ a g B₀ σ f] with A h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃,h₄⟩

theorem uni_clip_gap {hi : i ≤ endIndex} {H₀ : ℝ}
    (uσ : σ ≤ 1/100)
    (h₁ : Integrable K₀ ν₂) (h₂ : Integrable K₁ ν₂)
    (h₃ : Integrable (d.uniClipWeight hi y b₀ a g f B₀ p) ν₂)
    (h₄ : (∫ u, d.uniClipWeight hi y b₀ a g f B₀ p u ∂ν₂) ≤ uniClipMass b₀ a g B₀ A f)
    (h₅ : ∀ u, ‖K₀ u-K₁ u‖ ≤ Real.exp (-((Room.focusedExponent m-21)*A))*d.uniClipWeight hi y b₀ a g f B₀ p u)
    (h₆ : Real.exp (-((Room.focusedExponent m-21)*A))*uniClipMass b₀ a g B₀ A f*shortProbeConstant σ ≤ uniToll m A)
    (hg : uniToll m A*((d.site hi).S*‖d.current hi hi X v‖) ≤ H₀) :
    let F (u : PT) := d.briefWarmEntry hσ hi X u v
    ‖(∫ u, K₀ u*F u ∂ν₂)-(∫ u, K₁ u*F u ∂ν₂)‖ ≤ H₀ := by
  intro F
  let Z := (d.site hi).S*‖d.current hi hi X v‖
  let W := d.uniClipWeight hi y b₀ a g f B₀ p
  let c := Real.exp (-((Room.focusedExponent m-21)*A))
  have hb := d.fit.pos hi
  have hb' : rad i ≤ 1 := (Real.log_nonpos_iff hb.le).mp ((d.radius_upper hi).trans
    (by linarith only [s.pos]))
  have hS : (d.site hi).S ≤ 1 := by rw [d.site_time]; exact pow_le_one₀ hb.le hb'
  have he (u : PT) : F u = Reading.shortReport (d.site hi).positive hσ (d.current hi hi X v) u :=
    d.strip_row hi X v hσ u
  have hF : Continuous F := by
    rw [funext he]
    exact continuous_const.mul (continuous_physicalHeatSmoothedKernel
      (mul_pos hσ (d.site hi).positive) (d.current hi hi X v))
  have hf (u : PT) : ‖F u‖ ≤ shortProbeConstant σ * Z := by
    rw [he]; exact strip_short_report hσ (d.site hi).positive hS (uσ.trans (by norm_num)) _ _
  have hF₀ := (norm_nonneg _).trans (hf p)
  have hc : 0 ≤ c := (Real.exp_pos _).le
  have hz : 0 ≤ Z := mul_nonneg (d.site hi).positive.le (norm_nonneg _)
  have hi' {K : PT → ℂ} (h : Integrable K ν₂) :
      Integrable (fun u => K u*F u) ν₂ := by
    simpa only [mul_comm] using h.bdd_mul hF.aestronglyMeasurable ⟨_,hf⟩
  rw [←integral_sub (hi' h₁) (hi' h₂)]
  simp_rw [←sub_mul]
  have hu : Integrable (fun u => c*W u*(shortProbeConstant σ*Z)) ν₂ :=
    (h₃.const_mul c).mul_const _
  refine (norm_integral_le_of_norm_le hu ?_).trans ?_
  · filter_upwards with u
    rw [norm_mul]
    exact mul_le_mul (h₅ u) (hf u) (norm_nonneg _) ((norm_nonneg _).trans (h₅ u))
  rw [integral_mul_const,integral_const_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₄ hc) hF₀).trans ?_
  rw [←mul_assoc]
  exact (mul_le_mul_of_nonneg_right h₆ hz).trans hg


end Board
end Gauge
end Critical.Shield.Method.Vary
end