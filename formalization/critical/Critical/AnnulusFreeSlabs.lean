import Critical.AnnulusFreeQuadMeasure
import FixedMass.ScreeningWeightedInverse

/-! Squared column norms and the two marginal bounds for the tail kernel. -/
noncomputable section
namespace Critical.Tangent.FreeSum.View
open MeasureTheory Metric FixedMass RealAxis Filter PAM4D
open scoped InnerProductSpace ENNReal FixedMass ComplexConjugate
local instance annularWreathFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance annularWreathVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {n : ℕ} {N θ : ℝ} (v : View n N θ)
local notation "α" => UnitTorus
local notation "σ" => (volume : Measure UnitTorus)
local notation "π₀" => Measure.prod (σ) (σ)
local notation "t₀" => 1/(n:ℝ)
local notation "S" => UnitTorus × UnitTorus
local notation "K" => UnitTorusOperator

def columnMass : ℝ := Weight.column_bound.choose ^ 2

theorem profile_square (y : α) :
    (∫ u : α, ‖Weight.profile v.positive v.active v.spans v.small v.a y u‖^2) ≤
      columnMass*v.w^4 := by
  let f := Weight.smooth v.positive (Weight.smooth v.positive
    (Weight.inbound v.positive v.active v.spans v.small v.a y))
  have hp : 0 < v.w^2/128 := by have := v.positive; positivity
  let g := torusFourierHeat (v.w^2/128) hp.le f
  have he : (∫ u : α, ‖Weight.profile v.positive v.active v.spans v.small v.a y u‖^2) =
      ‖g‖^2 := by
    rw [← complexL2_integral_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [physicalHeat_apply_eventuallyEq_inner hp f] with x hx
    exact congrArg (fun z : ℂ => ‖z‖^2) hx.symm
  have hf : ‖g‖ ≤ Weight.column_bound.choose*v.w^2 := by
    have hg : ‖g‖ ≤ ‖f‖ := ((torusFourierHeat _ hp.le).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (torusFourierMultiplier_norm_le _ _ _))
    exact hg.trans ((Weight.smooth_bound v.positive _).trans
      ((Weight.smooth_bound v.positive _).trans (Weight.column_bound.choose_spec.2
        v.positive v.active v.spans v.small v.a y)))
  rw [he]
  exact (pow_le_pow_left₀ (norm_nonneg _) hf 2).trans_eq (by unfold columnMass; ring)

variable {D : ℝ} {w : S → ℝ}

theorem under_window (y : S) (hc : Continuous w) (hn : ∀ t, 0 ≤ w t) (hd : 0 ≤ D)
    (hl : ∀ x : α, (∫ u : α, w (x,u)) ≤ D)
    (hr : ∀ x : α, (∫ u : α, w (u,x)) ≤ D) :
    (∫ t, ‖v.window y t‖ * w t ∂π₀) ≤ 2*(D*(columnMass*v.w^4)) := by
  let f := Weight.profile v.positive v.active v.spans v.small v.a y.1
  let g := Weight.profile v.positive v.active v.spans v.small v.a y.2
  have hf : Continuous f := Weight.profile_cont _ _ _ _ _ _
  have hg : Continuous g := Weight.profile_cont _ _ _ _ _ _
  have hi {p : S → ℝ} (hh : Continuous p) : Integrable p (π₀) :=
    hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc₁ : Integrable (fun t : S => w t * ‖f t.1‖^2) (π₀) := hi (hc.mul ((hf.comp continuous_fst).norm.pow 2))
  have hc₂ : Integrable (fun t : S => w t * ‖g t.2‖^2) (π₀) := hi (hc.mul ((hg.comp continuous_snd).norm.pow 2))
  have h₁ : (∫ t : S, w t * ‖f t.1‖^2 ∂π₀) ≤ D*(columnMass*v.w^4) := by
    rw [integral_prod _ hc₁]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (v.profile_square y.1) hd)
    rw [← integral_const_mul]
    refine integral_mono hc₁.integral_prod_left
      (((hf.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul D)
      (fun x => ?_)
    dsimp only
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hl x) (sq_nonneg _)
  have h₂ : (∫ t : S, w t * ‖g t.2‖^2 ∂π₀) ≤ D*(columnMass*v.w^4) := by
    rw [integral_prod_symm _ hc₂]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (v.profile_square y.2) hd)
    rw [← integral_const_mul]
    refine integral_mono hc₂.integral_prod_right
      (((hg.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul D)
      (fun x => ?_)
    dsimp only
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hr x) (sq_nonneg _)
  rw [two_mul]
  refine le_trans ?_ (add_le_add h₁ h₂)
  rw [← integral_add hc₁ hc₂]
  refine integral_mono (hi ((v.window_cont y).norm.mul hc)) (hc₁.add hc₂) fun t => ?_
  change ‖conj (f t.1)*g t.2‖ * w t ≤ w t * ‖f t.1‖^2 + w t * ‖g t.2‖^2
  rw [norm_mul,Complex.norm_conj,mul_comm _ (w t),← mul_add]
  exact mul_le_mul_of_nonneg_left
    (by nlinarith only [sq_nonneg (‖f t.1‖-‖g t.2‖),sq_nonneg ‖f t.1‖,sq_nonneg ‖g t.2‖])
    (hn t)

end Critical.Tangent.FreeSum.View
