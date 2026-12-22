import Critical.TangentSlotAvg

noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory ProbabilityTheory Set Filter Even Even.Pieces
open scoped ENNReal ProbabilityTheory Classical
set_option maxHeartbeats 550000

variable {Ω : Type} {E : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Ω → E →L[ℝ] ℝ} {M c δ : ℝ} {S : Set Ω}

def flaw (S : Set Ω) : Ω → ℝ :=
  S.indicator (fun _ => 1)

omit m₀ [StandardBorelSpace Ω] in
theorem flaw_nn (S : Set Ω) (z : Ω) : 0 ≤ flaw S z := indicator_nonneg (fun _ _ => zero_le_one) z

/-- Only the coordinates selected by the local projection need matching. -/
theorem twin_average (hm : m ≤ m₀)
    (hi : Integrable F μ) (hS : MeasurableSet S)
    (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hf : ∀ z, ‖F z‖ ≤ M)
    (hg : ∀ᵐ z ∂μ, z ∉ S → ‖F z‖ ≤ c/2)
    (P : E →L[ℝ] E)
    (h : ∀ᵐ z ∂Twin.law μ hm, z.1 ∉ S → z.2 ∉ S → ∀ u,
      |F z.1 (P u) - F z.2 (P u)| ≤ δ * ‖P u‖) :
    ∀ᵐ z ∂μ, let ρ := μ[flaw S | m] z
             let D := μ[F | m] z
             0 ≤ ρ ∧ ‖D‖ ≤ c/2 + M*ρ ∧
             (z ∉ S → ∀ u, |F z (P u) - D (P u)| ≤
               δ*‖P u‖ + 2*M*ρ*‖P u‖) := by
  let k := Twin.kernel μ hm
  have hh : Integrable (flaw S) μ := (integrable_const _).indicator hS
  have hh' : Integrable (fun z : Ω × Ω => flaw S z.2) (μ ⊗ₘ k) :=
    ((Twin.second μ hm).integrable_comp hh.1).mpr hh
  have hi' : Integrable (fun z : Ω × Ω => F z.2) (μ ⊗ₘ k) :=
    ((Twin.second μ hm).integrable_comp hi.1).mpr hi
  have h₀ : ∀ᵐ z ∂μ ⊗ₘ k, z.2 ∉ S → ‖F z.2‖ ≤ c/2 := (Twin.second μ hm).quasiMeasurePreserving.ae hg
  filter_upwards [condExp_ae_eq_integral_condExpKernel hm hh,
    condExp_ae_eq_integral_condExpKernel hm hi, Measure.ae_ae_of_ae_compProd h,
    Measure.ae_ae_of_ae_compProd h₀, ((Measure.integrable_compProd_iff hi'.1).mp hi').1,
    ((Measure.integrable_compProd_iff hh'.1).mp hh').1] with z hρ hd ht hu hf' hρ'
  change Integrable F (k z) at hf'
  change Integrable (flaw S) (k z) at hρ'
  change _ = ∫ y, F y ∂k z at hd
  change _ = ∫ y, flaw S y ∂k z at hρ
  dsimp only
  rw [hρ, hd]
  refine ⟨integral_nonneg (flaw_nn S),?_,?_⟩
  · have hb : ∀ᵐ y ∂k z, ‖F y‖ ≤ c/2 + M*flaw S y := by
      filter_upwards [hu] with y hy
      by_cases he : y ∈ S
      · rw [flaw, indicator_of_mem he, mul_one]
        exact (hf _).trans (le_add_of_nonneg_left (by positivity))
      rw [flaw, indicator_of_not_mem he, mul_zero, add_zero]
      exact hy he
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono_ae hf'.norm ((integrable_const _).add (hρ'.const_mul M)) hb).trans_eq ?_)
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) (hρ'.const_mul M), integral_const_mul,
      integral_const,measureReal_univ_eq_one,one_smul]
  intro hz u
  have hl : Integrable (fun y => F y (P u)) (k z) :=
    ContinuousLinearMap.integrable_comp (𝕜:=ℝ)
      (ContinuousLinearMap.apply ℝ ℝ (P u)) hf'
  have hb : ∀ᵐ y ∂k z, ‖F z (P u) - F y (P u)‖ ≤
      δ*‖P u‖ + (2*M*‖P u‖)*flaw S y := by
    filter_upwards [ht] with y hy
    by_cases he : y ∈ S
    · rw [flaw,indicator_of_mem he,mul_one]
      refine (norm_sub_le _ _).trans ?_
      refine (add_le_add ((F z).le_of_opNorm_le (hf z) _) ((F y).le_of_opNorm_le (hf y) _)).trans ?_
      nlinarith only [mul_nonneg hδ (norm_nonneg (P u))]
    rw [flaw,indicator_of_not_mem he,mul_zero,add_zero,Real.norm_eq_abs]
    exact hy hz he u
  have ht' := (integral_mono_ae ((integrable_const _).sub hl).norm
    ((integrable_const _).add (hρ'.const_mul (2*M*‖P u‖))) hb)
  have he := (norm_integral_le_integral_norm _).trans ht'
  simp only [Pi.sub_apply,Pi.add_apply] at he
  rw [integral_sub (integrable_const _) hl, integral_add (integrable_const _)
    (hρ'.const_mul (2*M*‖P u‖)),integral_const_mul (2*M*‖P u‖),integral_const,integral_const,
    measureReal_univ_eq_one,one_smul,one_smul,Real.norm_eq_abs] at he
  rw [ContinuousLinearMap.integral_apply hf']
  exact he.trans_eq (by ring)

end Critical.Tangent.FreeSum
