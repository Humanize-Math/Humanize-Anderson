import Critical.AnnulusFreeAperturePrice
import Mathlib.Probability.Kernel.Condexp

noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory ProbabilityTheory Set Filter
set_option maxHeartbeats 480000

variable {Ω E : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem local_norm_le (hm : m ≤ m₀)
    {F : Ω → E} (h : Integrable F μ) {A : Set Ω} (ha : MeasurableSet[m] A) :
    (∫ z in A, ‖μ[F|m] z‖ ∂μ) ≤ ∫ z in A, ‖F z‖ ∂μ := by
  rw [←setIntegral_condExp hm h.norm ha]
  refine integral_mono_ae integrable_condExp.norm.integrableOn integrable_condExp.integrableOn
    (ae_restrict_of_ae ?_)
  filter_upwards [condExp_ae_eq_integral_condExpKernel hm h,
    condExp_ae_eq_integral_condExpKernel hm h.norm] with z h₁ h₂
  rw [h₁,h₂]
  exact norm_integral_le_integral_norm _

/-- The probability of clipping a conditional gradient is controlled by
the unconditioned gradient integrated over the exceptional field. -/
theorem aperture_charge (hm : m ≤ m₀) {F : Ω → E} (h : Integrable F μ)
    {c : ℝ} {S : Set Ω} (hs : MeasurableSet S)
    (hg : ∀ᵐ z ∂μ, z ∉ S → ‖F z‖ ≤ c/2) (hc : 0 ≤ c) :
    c/2 * μ.real {z | c < ‖μ[F|m] z‖} ≤ ∫ z in S, ‖F z‖ ∂μ := by
  let A := {z | c < ‖μ[F|m] z‖}
  have ha : MeasurableSet[m] A :=
    measurableSet_lt measurable_const stronglyMeasurable_condExp.norm.measurable
  have hb : (∫ _ in A, c ∂μ) ≤ ∫ z in A, ‖F z‖ ∂μ := by
    refine le_trans (integral_mono_ae (integrable_const _) integrable_condExp.norm.integrableOn ?_)
      (local_norm_le hm h ha)
    filter_upwards [ae_restrict_mem (hm _ ha)] with z hz
    exact (show c < ‖μ[F|m] z‖ from hz).le
  have hi := h.norm.indicator hs
  have h₁ : (∫ z in A, ‖F z‖ ∂μ) ≤ ∫ z in A, c/2 + S.indicator (fun z => ‖F z‖) z ∂μ := by
    refine integral_mono_ae h.norm.integrableOn
      ((integrable_const _).add hi.integrableOn) (ae_restrict_of_ae ?_)
    filter_upwards [hg] with z hz
    by_cases hz' : z ∈ S
    · simp [hz']; positivity
    simpa [hz'] using hz hz'
  have h₂ : (∫ z in A, S.indicator (fun z => ‖F z‖) z ∂μ) ≤
      ∫ z in S, ‖F z‖ ∂μ := by
    rw [←integral_indicator hs]
    exact setIntegral_le_integral hi (.of_forall fun z =>
      indicator_nonneg (fun _ _ => norm_nonneg _) _)
  rw [integral_add (integrable_const _) hi.integrableOn,setIntegral_const,smul_eq_mul] at h₁
  rw [setIntegral_const,smul_eq_mul] at hb
  change c/2 * μ.real A ≤ _
  linarith only [hb,h₁,h₂]

end Critical.Tangent.FreeSum
