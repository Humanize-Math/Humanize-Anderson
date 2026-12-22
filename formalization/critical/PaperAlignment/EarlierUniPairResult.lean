import PaperAlignment.EarlierUniPairMass

/-! Paired signed representations for the whole earlier term. Each kernel simultaneously tests all velocities admissible in its own sample. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniPairResultUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def uniOldLoss (d : Board s w N θ M) (hi : i ≤ endIndex) (e : s.Shot y) (b₀ : EarlierDrift)
    (X : TangentV) (v : ℕ → Ω) :=
  pulseLoss (d.point e).S (d.site hi).S (b₀.L*A^2) A b₀.γ*
    ((d.site hi).S*‖d.current hi hi X v‖)

def uniPairError (B E₁ E₂ E₃ Y₀ : ℝ) :=
  3*Y₀+4*(B*(E₁+E₃+E₂))

def UniResponse (d : Board s w N θ M) (hi : i ≤ endIndex) (e : s.Shot y)
    (v : ℕ → Ω) (hσ : 0 < σ) (uσ : σ ≤ 1/100) (p : PT) (b₀ a g : EarlierDrift)
    (B δ₀ δ : ℝ) (K : PT → ℂ) :=
  ∀ (X : TangentV), d.EarlierProbeState (y:=y) i hi X v →
    Hermitian (Reading.shortReport (d.site hi).positive hσ (d.current hi hi X v)) →
    ∀ E₁ E₂ E₃ Y₀, d.BriefWarmReserve hi X y a δ₀ (Room.focusedExponent m) v E₁ →
      d.mildMist hσ uσ y hi X v ≤ E₂ →
      d.BriefWarmReserve hi X y g (δ/2) (Room.focusedExponent m) v E₃ →
      d.uniOldLoss hi e b₀ X v ≤ Y₀ →
      ‖d.shortPointOld e hσ hi X v p - d.shortJumpEdge e hσ hi X v p -
        ∫ u, K u * d.briefWarmEntry hσ hi X u v ∂ν₂‖ ≤ uniPairError B E₁ E₂ E₃ Y₀

def UniContrast (d : Board s w N θ M) (hi : i ≤ endIndex) (e : s.Shot y)
    (z z' : ℕ → Ω) (hσ : 0 < σ) (uσ : σ ≤ 1/100) (p : PT) (b₀ a g : EarlierDrift)
    (f : ℕ) (B δ₀ δ E : ℝ) (K K' : PT → ℂ) :=
  let W := d.uniPairWeight hi y b₀ a g f B p
  Integrable K ν₂ ∧ Integrable K' ν₂ ∧ Integrable W ν₂ ∧
  (∫ u, W u ∂ν₂) ≤ uniPairMass b₀ a g B A f ∧
  (∀ u, ‖K u‖ ≤ W u ∧ ‖K' u‖ ≤ W u ∧ ‖K u-K' u‖ ≤ E*W u) ∧
  d.UniResponse hi e z hσ uσ p b₀ a g B δ₀ δ K ∧
  d.UniResponse hi e z' hσ uσ p b₀ a g B δ₀ δ K'

theorem uni_response {hi : i ≤ endIndex} {e : s.Shot y} (hB : 0 ≤ B₀)
    (hY : d.UniPairReserve hi e v hσ uσ a g δ₀ δ (Room.focusedExponent m) Y₁)
    (h₁ : Integrable K₀ ν₂) (h₂ : Integrable K₁ ν₂)
    (h₃ : ∀ X, ‖d.shortPointOld e hσ hi X v p -
        ∫ u, K₀ u * d.briefWarmEntry hσ hi X u v ∂ν₂‖ ≤ 3*d.uniOldLoss hi e b₀ X v)
    (h₄ : d.UniAct hi e v hσ p B₀ Y₁ K₁) :
    d.UniResponse hi e v hσ uσ p b₀ a g B₀ δ₀ δ (K₀-K₁) := by
  intro X hx hh E₁ E₂ E₃ Y₀ hp hm hq hy
  let F (u : PT) := d.briefWarmEntry hσ hi X u v
  have he (u : PT) : F u = Reading.shortReport (d.site hi).positive hσ (d.current hi hi X v) u :=
    d.strip_row hi X v hσ u
  have hF : Continuous F := by
    rw [funext he]
    exact continuous_const.mul (continuous_physicalHeatSmoothedKernel
      (mul_pos hσ (d.site hi).positive) (d.current hi hi X v))
  have hi' {K : PT → ℂ} (h : Integrable K ν₂) :
      Integrable (fun u => K u*F u) ν₂ := by
    obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
    simpa only [mul_comm] using h.bdd_mul hF.aestronglyMeasurable ⟨B,fun u => hB u (mem_univ _)⟩
  have hu := (h₃ X).trans (mul_le_mul_of_nonneg_left hy (by norm_num))
  have hv := h₄.physical hB hx (hY.pay hp hq hm) hh
  change ‖_ - _ - (∫ u, (K₀-K₁) u*F u ∂ν₂)‖ ≤ _
  simp only [Pi.sub_apply,sub_mul,integral_sub (hi' h₁) (hi' h₂)]
  rw [sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans (add_le_add hu hv)

theorem uni_contrast {hi : i ≤ endIndex} {e : s.Shot y} (hA : 10 ≤ A) (hB : 0 ≤ B₀)
    (hr : (Real.exp y)^2/(d.site hi).S ≤ A^(f*2))
    (hE : Real.exp (-(b₀.α*(R/Real.exp y))) ≤ E) (he : E ≤ 1)
    (hY : d.UniPairReserve hi e z hσ uσ a g δ₀ δ (Room.focusedExponent m) Y₁)
    (hY' : d.UniPairReserve hi e z' hσ uσ a g δ₀ δ (Room.focusedExponent m) Y₂)
    (h₁ : d.BriefCoupledAt hi e hσ b₀ (f*2) p R z z')
    (h₂ : d.UniPairReading hi e z z' hσ a g p E B₀ Y₁ Y₂) :
    ∃ K K' : PT → ℂ, d.UniContrast hi e z z' hσ uσ p b₀ a g f B₀ δ₀ δ E K K' := by
  obtain ⟨K₀,K₁,h₃,h₄,h₅,h₆,h₇⟩ := h₁
  obtain ⟨K₂,K₃,hK⟩ := uni_two_kernels hB ((Real.exp_pos _).le.trans hE) hY.cost hY'.cost h₂
  obtain ⟨hI,hM⟩ := uni_pair_mass (p:=p) (b₀:=b₀) (a:=a) (g:=g) hA hB hr
  refine ⟨K₀-K₂,K₁-K₃,h₃.1.sub hK.1,h₄.1.sub hK.2.1,hI,hM,
    uni_pair_weight (b₀:=b₀) (f:=f) h₃ h₄ h₅ hK (Real.exp_pos _).le hE he hB,
    uni_response hB hY h₃.1 hK.1 h₆ hK.2.2.2.1,uni_response hB hY' h₄.1 hK.2.1 ?_ hK.2.2.2.2⟩
  intro X
  have hh : 0 ≤ d.uniOldLoss hi e b₀ X z' := (norm_nonneg _).trans (h₇ X)
  exact (h₇ X).trans (le_mul_of_one_le_left hh (by norm_num))


end Board
end Gauge
end Critical.Shield.Method.Vary
end