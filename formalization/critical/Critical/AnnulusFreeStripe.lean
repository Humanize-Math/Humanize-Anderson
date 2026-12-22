import Critical.AnnulusFreeGlobal
import Critical.AnnulusFreeApertureRaw
import Critical.AnnulusFreeExponential

noncomputable section
namespace Critical.Tangent.FreeSum.View
open PAM4D MeasureTheory Metric FixedMass Set
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance whirlCellStripeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance whirlCellStripeVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
local notation "α" => UnitTorus
local notation "σ" => (volume : Measure UnitTorus)
local notation "π₀" => Measure.prod (σ) (σ)
local notation "K" => UnitTorusOperator
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

variable {n : ℕ} {N θ : ℝ} (v : View n N θ)


variable {κ t B : ℝ} {a : UnitTorus}
local notation "PT" => UnitTorus × UnitTorus

def stripe (t : ℝ) (a : UnitTorus) : Set (PT) :=
  ball a (t/2) ×ˢ Set.univ

theorem stripe_eq (t : ℝ) (a : UnitTorus) :
    stripe t a = (fun p : PT => p.1) ⁻¹' ball a (t/2) := by
  ext p
  simp [stripe]

theorem stripe_mass (hκ : 0 < κ) (ht : 0 < t) (hu : t ≤ 1) (a : UnitTorus) :
    (∫ p in stripe t a, Real.exp (-κ * (dist p.1 p.2/t)) ∂π₀) ≤
      decayVolume hκ*t^4*t^4 := by
  have hm : (σ).real (ball a (t/2)) = t^4 := by
    rw [Seed.ball_small _ (by positivity) (by linarith only [hu])]
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have he : Continuous (fun p : PT => Real.exp (-κ*(dist p.1 p.2/t))) := by fun_prop
  have hi := he.integrable_of_hasCompactSupport
    (μ:=π₀) (HasCompactSupport.of_compactSpace _)
  rw [stripe, setIntegral_prod _ hi.integrableOn]
  simp only [Measure.restrict_univ]
  refine (le_abs_self _).trans ?_
  rw [←Real.norm_eq_abs,show decayVolume hκ*t^4*t^4 = decayVolume hκ*t^4*(σ).real (ball a (t/2)) by rw [hm]]
  refine norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) ?_
  intro x _
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => Real.exp_nonneg _))]
  exact decayVolume_bound hκ ht x

theorem stripe_bound (hκ : 0 < κ) (ht : 0 < t) (hu : t ≤ 1) (hb : 0 ≤ B)
    {f : PT → ℝ} {S : Set (PT)} (hs : MeasurableSet S) (hS : S ⊆ stripe t a)
    (hf : ∀ p ∈ S, |f p| ≤ B/t^6 * Real.exp (-κ*(dist p.1 p.2/t))) :
    |(t^2)⁻¹ * ∫ p in S, f p ∂π₀| ≤ decayVolume hκ * B := by
  let G := fun p : PT => Real.exp (-κ*(dist p.1 p.2/t))
  have he : Continuous G := by unfold G; fun_prop
  have hi := he.integrable_of_hasCompactSupport
    (μ:=π₀) (HasCompactSupport.of_compactSpace _)
  have hc : 0 ≤ B / t^6 := by positivity
  have hd : (∫ p in S, G p ∂π₀) ≤ decayVolume hκ*t^4*t^4 :=
    (setIntegral_mono_set (s:=S) (t:=stripe t a) (f:=G) hi.integrableOn
      (.of_forall fun _ => Real.exp_nonneg _) (.of_forall hS)).trans (stripe_mass hκ ht hu a)
  have h₀ : ∀ᵐ p ∂(π₀).restrict S, ‖f p‖ ≤ B/t^6 * G p := by
    filter_upwards [ae_restrict_mem hs] with p hp
    rw [Real.norm_eq_abs]
    exact hf p hp
  have hp := norm_integral_le_of_norm_le ((hi.integrableOn (s:=S)).const_mul (B/t^6)) h₀
  rw [abs_mul,abs_of_pos (by positivity : 0 < (t^2)⁻¹),←Real.norm_eq_abs]
  rw [integral_const_mul] at hp
  refine (mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_left hd hc))
    (by positivity : 0 ≤ (t^2)⁻¹)).trans_eq ?_
  field_simp
  ring

end Critical.Tangent.FreeSum.View
