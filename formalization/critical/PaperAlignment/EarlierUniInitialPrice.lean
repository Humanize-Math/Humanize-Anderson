import PaperAlignment.EarlierUniStart
import PaperAlignment.PowerLensPolynomial

/-! Polynomial bounds and a common uncapped spatial rate for the initial branch. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniInitialPriceUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Alarm.OffBall Alarm.Selection
variable {σ U γ η δ ξ K₂ : ℝ} {hσ : 0 < σ}

def uniFirstExponent (n : ℕ) (δ γ : ℝ) :=
  min δ (γ/240) / earlierDilation n

theorem uni_first_exponent_pos (n : ℕ) (hδ : 0 < δ) (hg : 0 < γ) :
    0 < uniFirstExponent n δ γ := by
  unfold uniFirstExponent earlierDilation
  positivity

theorem uni_first_prices (a : ShortPulseInitial q hσ) (uσ : σ ≤ 1/100)
    (J F : ℝ) (i j k : ℕ) :
    ∃ c : ℕ, ∀ᶠ N in atTop, ∀ A ≥ N, 4*A^6 * uniFirstTariff q hσ uσ A J F i j ≤ A^c ∧
      ∀ v : ℝ, 2*lensStartCost a A i k*lensStartFactor a v*A^6 ≤ A^c * Real.exp (-(a.γ/2*v)) := by
  have ht : JumpPoly fun _ A => 4*A^6*uniFirstTariff q hσ uσ A J F i j := by
    unfold uniFirstTariff initialCost
    simp only [div_eq_mul_inv,sq]
    repeat' first | exact JumpPoly.const _ | apply JumpPoly.powA | apply JumpPoly.mul |
      apply JumpPoly.add | apply JumpPoly.norm | apply JumpPoly.sup
  have hu : JumpPoly fun _ A =>
      2*A^6*(lensStartCost a A i k * Real.exp (a.γ/2*max 20000000 a.C)) :=
    JumpPoly.mul (JumpPoly.mul (JumpPoly.const _) (JumpPoly.powA _)) (lens_polynomial a i k)
  obtain ⟨c,hc⟩ := ht
  obtain ⟨c',hc'⟩ := hu
  refine ⟨max c c',?_⟩
  filter_upwards [hc,hc',eventually_ge_atTop (1:ℝ)] with N h h' hN A hA
  have h₁ := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (h A hA))
  have h₂ := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (h' A hA))
  refine ⟨h₁.trans (pow_le_pow_right₀ (hN.trans hA) (le_max_left _ _)),?_⟩
  intro v
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (h₂.trans (pow_le_pow_right₀ (hN.trans hA) (le_max_right _ _))) (Real.exp_pos _).le)
  rw [lensStartFactor,mul_assoc (2*A^6),mul_assoc (lensStartCost _ _ _ _),←Real.exp_add]
  ring_nf

theorem uni_first_radius (hU : 0 ≤ U) (ha : 1 ≤ A)
    (hδ : 0 < δ) (hg : 0 < γ) (hn : ξ/uniFirstExponent n δ γ ≤ A) :
    let R := uniFirstRadius A y U n
    let κ := uniFirstExponent n δ γ
    let E := earlierDecayFloor κ (ξ*A) (U/Real.exp y)
    0 ≤ R ∧ earlierDecayFloor δ (ξ*A) (R/Real.exp y) ≤ E ∧
      Real.exp (-(γ*(R/240/Real.exp y))) ≤ E := by
  intro R κ E
  let r := Real.exp y
  let D := earlierDilation n
  let M := min U (A^3*r)
  have hr : 0 < r := Real.exp_pos _
  have hD : 0 < D := by unfold D earlierDilation; positivity
  have hM : 0 ≤ M := by unfold M; positivity
  have hR : 0 ≤ R := div_nonneg hM hD.le
  have hκ : 0 < κ := uni_first_exponent_pos n hδ hg
  have h₁ : min (κ*(U/r)) (ξ*A) ≤ κ*(M/r) := by
    unfold M
    rcases le_total U (A^3*r) with h | h
    · rw [min_eq_left h]; exact min_le_left _ _
    rw [min_eq_right h,mul_div_cancel_right₀ _ hr.ne']
    have hv := (div_le_iff₀' hκ).mp hn
    refine (min_le_right _ _).trans ((mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ A)).trans ?_)
    rw [mul_assoc,←sq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (by decide)) hκ.le
  have h₂ : κ*(M/r) = min δ (γ/240)*(R/r) := by
    change min δ (γ/240)/D * (M/r) = min δ (γ/240)*(M/D/r)
    ring
  refine ⟨hR,Real.exp_le_exp.mpr (neg_le_neg (le_min ?_ (min_le_right _ _))),
    Real.exp_le_exp.mpr (neg_le_neg ?_)⟩
  · exact (h₁.trans_eq h₂).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (div_nonneg hR hr.le))
  exact ((h₁.trans_eq h₂).trans (mul_le_mul_of_nonneg_right (min_le_right _ _)
    (div_nonneg hR hr.le))).trans_eq (by unfold r;ring)

theorem uni_first_unfloor (m : Method q.setup) (hK : 2*K₂ ≤ historyExponent m) (c : ℕ) :
    ∀ᶠ N in atTop, ∀ A ≥ N, ∀ η v : ℝ,
      A^c*earlierDecayFloor η ((Room.focusedExponent m-21)*A) v ≤
        A^c*Real.exp (-(η*v))+Real.exp (-K₂*A) := by
  obtain ⟨T,ht⟩ := eventually_atTop.1 ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero c).eventually
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1)))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (0:ℝ)] with N hn hn' A hA
  have he := ht A (hn.trans hA)
  have ha := hn'.trans hA
  have hc : A^c ≤ Real.exp A := by
    rw [Real.exp_neg,←div_eq_mul_inv,div_le_one (Real.exp_pos _)] at he
    exact he
  intro η v
  unfold earlierDecayFloor
  rcases min_choice (η*v) ((Room.focusedExponent m-21)*A) with h | h
  · rw [h]; exact le_add_of_nonneg_right (Real.exp_pos _).le
  rw [h]
  refine (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans (le_trans ?_ (le_add_of_nonneg_left (by positivity)))
  rw [←Real.exp_add,Room.focusedExponent,Real.exp_le_exp]
  linarith only [ha,mul_le_mul_of_nonneg_right hK ha,mul_nonneg (historyExponent_nonneg m) ha]


end Board
end Gauge
end Critical.Shield.Method.Vary
end