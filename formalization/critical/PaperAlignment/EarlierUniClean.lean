import PaperAlignment.EarlierUniDecay
import PaperAlignment.EarlierUniPairResult
import PaperAlignment.EarlierUniToll

/-! Once the comparison reaches the physical accuracy threshold the two samples may share a single kernel. This pays for the residual and removes the floor from the coefficient estimate. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniCleanUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def UniCleanResponse (d : Board s w N θ M) (hi : i ≤ endIndex) (e : s.Shot y)
    (v : ℕ → Ω) (hσ : 0 < σ) (uσ : σ ≤ 1/100) (p : PT) (b₀ a g : EarlierDrift)
    (B δ₀ δ : ℝ) (K : PT → ℂ) :=
  ∀ (X : TangentV), d.EarlierProbeState (y:=y) i hi X v →
    Hermitian (Reading.shortReport (d.site hi).positive hσ (d.current hi hi X v)) →
    ∀ E₁ E₂ E₃ Y₀ H₀, d.BriefWarmReserve hi X y a δ₀ (Room.focusedExponent m) v E₁ →
      d.mildMist hσ uσ y hi X v ≤ E₂ →
      d.BriefWarmReserve hi X y g (δ/2) (Room.focusedExponent m) v E₃ →
      d.uniOldLoss hi e b₀ X v ≤ Y₀ →
      uniToll m A*((d.site hi).S*‖d.current hi hi X v‖) ≤ H₀ →
      ‖d.shortPointOld e hσ hi X v p - d.shortJumpEdge e hσ hi X v p -
        ∫ u, K u * d.briefWarmEntry hσ hi X u v ∂ν₂‖ ≤ uniPairError B E₁ E₂ E₃ Y₀ + H₀

def UniCleanContrast (d : Board s w N θ M) (hi : i ≤ endIndex) (e : s.Shot y)
    (z z' : ℕ → Ω) (hσ : 0 < σ) (uσ : σ ≤ 1/100) (p : PT) (b₀ a g : EarlierDrift)
    (f : ℕ) (B δ₀ δ E : ℝ) (K K' : PT → ℂ) :=
  let W := d.uniPairWeight hi y b₀ a g f B p
  Integrable K ν₂ ∧ Integrable K' ν₂ ∧ Integrable W ν₂ ∧
  (∫ u, W u ∂ν₂) ≤ uniPairMass b₀ a g B A f ∧
  (∀ u, ‖K u‖ ≤ W u ∧ ‖K' u‖ ≤ W u ∧ ‖K u-K' u‖ ≤ E*W u) ∧
  d.UniCleanResponse hi e z hσ uσ p b₀ a g B δ₀ δ K ∧
  d.UniCleanResponse hi e z' hσ uσ p b₀ a g B δ₀ δ K'



theorem UniResponse.clean {hi : i ≤ endIndex} {e : s.Shot y}
    (h : d.UniResponse hi e v hσ uσ p b₀ a g B₀ δ₀ δ K₀) :
    d.UniCleanResponse hi e v hσ uσ p b₀ a g B₀ δ₀ δ K₀ := by
  intro X hx hh E₁ E₂ E₃ Y₀ H₀ hp hm hq hy hg
  have hb := (d.site hi).positive
  exact (h X hx hh E₁ E₂ E₃ Y₀ hp hm hq hy).trans (le_add_of_nonneg_right
    (le_trans (by unfold uniToll; positivity) hg))

theorem UniResponse.correct {hi : i ≤ endIndex} {e : s.Shot y}
    (h : d.UniResponse hi e v hσ uσ p b₀ a g B₀ δ₀ δ K₁)
    (h₁ : Integrable K₀ ν₂) (h₂ : Integrable K₁ ν₂)
    (h₃ : Integrable (d.uniPairWeight hi y b₀ a g f B₀ p) ν₂)
    (h₄ : (∫ u, d.uniPairWeight hi y b₀ a g f B₀ p u ∂ν₂) ≤ uniPairMass b₀ a g B₀ A f)
    (h₅ : ∀ u, ‖K₀ u-K₁ u‖ ≤ Real.exp (-((Room.focusedExponent m-21)*A))*d.uniPairWeight hi y b₀ a g f B₀ p u)
    (h₆ : Real.exp (-((Room.focusedExponent m-21)*A))*uniPairMass b₀ a g B₀ A f*shortProbeConstant σ ≤ uniToll m A) :
    d.UniCleanResponse hi e v hσ uσ p b₀ a g B₀ δ₀ δ K₀ := by
  intro X hx hh E₁ E₂ E₃ Y₀ H₀ hp hm hq hy hg
  let F (u : PT) := d.briefWarmEntry hσ hi X u v
  let Z := (d.site hi).S*‖d.current hi hi X v‖
  let W := d.uniPairWeight hi y b₀ a g f B₀ p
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
  have ht : ‖(∫ u, K₀ u*F u ∂ν₂)-(∫ u, K₁ u*F u ∂ν₂)‖ ≤ H₀ := by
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
  have hu := h X hx hh E₁ E₂ E₃ Y₀ hp hm hq hy
  rw [←dist_eq_norm]
  refine (dist_triangle _ (∫ u, K₁ u*F u ∂ν₂) _).trans ?_
  rw [dist_eq_norm,dist_comm (∫ u, K₁ u*F u ∂ν₂),dist_eq_norm]
  exact add_le_add hu ht

theorem uni_clean {hi : i ≤ endIndex} {e : s.Shot y} {χ : ℝ}
    (h : d.UniContrast hi e z z' hσ uσ p b₀ a g f B₀ δ₀ δ
      (earlierDecayFloor χ ((Room.focusedExponent m-21)*A) (U/Real.exp y)) K₀ K₁)
    (h₆ : Real.exp (-((Room.focusedExponent m-21)*A))*uniPairMass b₀ a g B₀ A f*shortProbeConstant σ ≤ uniToll m A) :
    ∃ K K' : PT → ℂ, d.UniCleanContrast hi e z z' hσ uσ p b₀ a g f B₀ δ₀ δ
      (Real.exp (-(χ*(U/Real.exp y)))) K K' := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h,h'⟩ := h
  rcases le_total (χ*(U/Real.exp y)) ((Room.focusedExponent m-21)*A) with hl|hl
  · unfold earlierDecayFloor at h₅
    rw [min_eq_left hl] at h₅
    exact ⟨K₀,K₁,h₁,h₂,h₃,h₄,h₅,h.clean,h'.clean⟩
  unfold earlierDecayFloor at h₅
  rw [min_eq_right hl] at h₅
  refine ⟨K₀,K₀,h₁,h₁,h₃,h₄,?_,h.clean,h'.correct h₁ h₂ h₃ h₄ (fun u => (h₅ u).2.2) h₆⟩
  intro u
  refine ⟨(h₅ u).1,(h₅ u).1,?_⟩
  rw [sub_self,norm_zero]
  exact mul_nonneg (Real.exp_pos _).le ((norm_nonneg _).trans (h₅ u).1)


end Board
end Gauge
end Critical.Shield.Method.Vary
end