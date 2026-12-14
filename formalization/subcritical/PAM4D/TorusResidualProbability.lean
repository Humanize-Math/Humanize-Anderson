import PAM4D.TorusResidualInversion
import PAM4D.Main

/-!
# Coercivity and probabilistic comparison for actual torus residuals
-/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace Topology

noncomputable section

namespace PAM4D

section Resolvent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {D : Submodule ℂ H}

/-- A nonnegative symmetric generator gives the sharp real-part-one
coercivity estimate on its actual domain. -/
theorem angularShiftedGenerator_norm_lower (A : D →ₗ[ℂ] H)
    (hreal : ∀ u : D, (⟪(u : H), A u⟫_ℂ).im = 0)
    (hpos : ∀ u : D, 0 ≤ (⟪(u : H), A u⟫_ℂ).re) (τ : ℝ) (u : D) :
    angularTimeBracket τ * ‖(u : H)‖ ≤ ‖A u + (1 + (τ : ℂ) * Complex.I) • (u : H)‖ := by
  let x : H := u
  let y : H := A u + (1 + (τ : ℂ) * Complex.I) • x
  change angularTimeBracket τ * ‖x‖ ≤ ‖y‖
  by_cases hx : x = 0
  · simp [hx]
  have hx₀ : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have he : ⟪x, y⟫_ℂ = ⟪x, A u⟫_ℂ + (1 + (τ : ℂ) * Complex.I) * (‖x‖ ^ 2 : ℝ) := by
    rw [show y = A u + (1 + (τ : ℂ) * Complex.I) • x from rfl, inner_add_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  have hr₁ : (1 + (τ : ℂ) * Complex.I).re = 1 := by simp [Complex.mul_re]
  have hi₁ : (1 + (τ : ℂ) * Complex.I).im = τ := by simp [Complex.mul_im]
  have hre : (⟪x, y⟫_ℂ).re = (⟪x, A u⟫_ℂ).re + ‖x‖ ^ 2 := by
    rw [he, Complex.add_re, Complex.mul_re, hr₁, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, one_mul]
  have him : (⟪x, y⟫_ℂ).im = τ * ‖x‖ ^ 2 := by
    rw [he, Complex.add_im, Complex.mul_im, hi₁, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      zero_add, show (⟪x, A u⟫_ℂ).im = 0 from hreal u, zero_add]
  have hnormsq : ‖⟪x, y⟫_ℂ‖ ^ 2 =
      ((⟪x, A u⟫_ℂ).re + ‖x‖ ^ 2) ^ 2 + (τ * ‖x‖ ^ 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    ring
  have hlo : (angularTimeBracket τ * ‖x‖ ^ 2) ^ 2 ≤ ‖⟪x, y⟫_ℂ‖ ^ 2 := by
    have hRe : ‖x‖ ^ 2 ≤ (⟪x, A u⟫_ℂ).re + ‖x‖ ^ 2 := by linarith [hpos u]
    have hsq := pow_le_pow_left₀ (sq_nonneg ‖x‖) hRe 2
    rw [hnormsq, mul_pow, angularTimeBracket, Real.sq_sqrt (by positivity)]
    nlinarith only [hsq]
  have hb : 0 ≤ angularTimeBracket τ := Real.sqrt_nonneg _
  have hprod : angularTimeBracket τ * ‖x‖ ^ 2 ≤ ‖x‖ * ‖y‖ :=
    ((pow_le_pow_iff_left₀ (mul_nonneg hb (sq_nonneg _)) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp
      hlo).trans (norm_inner_le_norm x y)
  apply le_of_mul_le_mul_right _ hx₀
  simpa only [mul_assoc, ← pow_two, mul_comm ‖y‖ ‖x‖] using hprod

/-- The pointwise genuinely inverted shift satisfies the operator norm
bound used on the parabolic Laplace line. The proof uses the domain
identity and the actual nonnegative quadratic form. -/
theorem angularShiftedGenerator_resolvent_norm_le (A : D →ₗ[ℂ] H)
    (hreal : ∀ u : D, (⟪(u : H), A u⟫_ℂ).im = 0)
    (hpos : ∀ u : D, 0 ≤ (⟪(u : H), A u⟫_ℂ).re) (τ : ℝ)
    (R : H →L[ℂ] H) (Rdomain : H →ₗ[ℂ] D)
    (hR : ∀ f, R f = (Rdomain f : H))
    (hInv : ∀ f, A (Rdomain f) + (1 + (τ : ℂ) * Complex.I) • (Rdomain f : H) = f) :
    ‖R‖ ≤ angularTimeInvBracket τ := by
  have hb : 0 < angularTimeBracket τ := by unfold angularTimeBracket; positivity
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hb.le)
  intro f
  change ‖R f‖ ≤ (angularTimeBracket τ)⁻¹ * ‖f‖
  rw [hR, ← div_eq_inv_mul, le_div_iff₀ hb, mul_comm]
  exact (angularShiftedGenerator_norm_lower A hreal hpos τ (Rdomain f)).trans_eq (congrArg norm (hInv f))

end Resolvent

private theorem angularTimeInvBracket_sq_eq (τ : ℝ) :
    angularTimeInvBracket τ ^ 2 = (1 + τ ^ 2)⁻¹ := by
  unfold angularTimeInvBracket angularTimeBracket
  rw [inv_pow, Real.sq_sqrt (by positivity)]

private theorem angularTimeInvBracket_sq_measurable :
    Measurable (fun τ ↦ angularTimeInvBracket τ ^ 2) := by
  simp_rw [angularTimeInvBracket_sq_eq]
  fun_prop

theorem angularTimeInvBracket_sq_integral :
    (∫ τ, angularTimeInvBracket τ ^ 2) = Real.pi := by
  simp_rw [angularTimeInvBracket_sq_eq]
  exact integral_univ_inv_one_add_sq

section WeightedResidual

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]

/-- The positive frequency integral of the residual norm. -/
def operatorResidualFrequencyMass (q : Ω × ℝ → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ τ, ENNReal.ofReal (angularTimeInvBracket τ ^ 2 * q (ω, τ))

theorem operatorResidualFrequencyMass_measurable
    {q : Ω × ℝ → ℝ} (hq : Measurable q) :
    Measurable (operatorResidualFrequencyMass q) :=
  (((angularTimeInvBracket_sq_measurable.comp measurable_snd).mul hq).ennreal_ofReal).lintegral_prod_right'

/-- The paper's supremum in frequency is outside the expectation:
Tonelli gives the integrated norm bound from separate expectation bounds
at individual frequencies. -/
theorem operatorResidualFrequencyMass_expected_le
    {q : Ω × ℝ → ℝ} (hq : Measurable q) (r : ℝ≥0∞)
    (hr : ∀ τ, (∫⁻ ω, ENNReal.ofReal (q (ω, τ)) ∂P) ≤ r) :
    (∫⁻ ω, operatorResidualFrequencyMass q ω ∂P) ≤ ENNReal.ofReal Real.pi * r := by
  have hm : Measurable (fun z : Ω × ℝ ↦
      ENNReal.ofReal (angularTimeInvBracket z.2 ^ 2 * q z)) :=
    ((angularTimeInvBracket_sq_measurable.comp measurable_snd).mul hq).ennreal_ofReal
  unfold operatorResidualFrequencyMass
  rw [lintegral_lintegral_swap (μ := P) (ν := (volume : Measure ℝ))
    (f := fun ω τ ↦ ENNReal.ofReal (angularTimeInvBracket τ ^ 2 * q (ω, τ))) hm.aemeasurable]
  calc
    _ ≤ ∫⁻ τ, ENNReal.ofReal (angularTimeInvBracket τ ^ 2) * r := by
      apply lintegral_mono
      intro τ
      simp_rw [ENNReal.ofReal_mul (sq_nonneg (angularTimeInvBracket τ))]
      have hqτ : Measurable (fun ω : Ω ↦ ENNReal.ofReal (q (ω, τ))) :=
        (hq.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
      rw [lintegral_const_mul _ hqτ]
      exact mul_le_mul' le_rfl (hr τ)
    _ = _ := by
      rw [lintegral_mul_const _ angularTimeInvBracket_sq_measurable.ennreal_ofReal]
      simp_rw [angularTimeInvBracket_sq_eq]
      rw [← ofReal_integral_eq_lintegral_ofReal integrable_inv_one_add_sq
        (Eventually.of_forall fun τ ↦ inv_nonneg.mpr (by positivity)),
        integral_univ_inv_one_add_sq]

theorem operatorResidualFrequencyMass_ae_integrable
    {q : Ω × ℝ → ℝ} (hq : Measurable q) (hq₀ : ∀ z, 0 ≤ q z) (r : ℝ≥0∞) (hr₀ : r < ∞)
    (hr : ∀ τ, (∫⁻ ω, ENNReal.ofReal (q (ω, τ)) ∂P) ≤ r) :
    ∀ᵐ ω ∂P, Integrable (fun τ ↦ angularTimeInvBracket τ ^ 2 * q (ω, τ)) := by
  have hfin := (operatorResidualFrequencyMass_expected_le hq r hr).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hr₀)
  filter_upwards [ae_lt_top (operatorResidualFrequencyMass_measurable hq) hfin.ne] with ω hω
  have hqω : Measurable (fun τ ↦ q (ω, τ)) := hq.comp (measurable_const.prodMk measurable_id)
  refine ⟨(angularTimeInvBracket_sq_measurable.mul hqω).aestronglyMeasurable, ?_⟩
  change (∫⁻ τ, ‖angularTimeInvBracket τ ^ 2 * q (ω, τ)‖ₑ) < ∞
  simpa only [Real.enorm_of_nonneg (mul_nonneg (sq_nonneg _) (hq₀ _))] using hω

omit [SFinite P] in
/-- The comparison event has exceptional probability at most (2r)
when the expected supremum along the coupling path is at most (r). -/
theorem operatorResidual_goodEvent_bound {Q : Ω → ℝ≥0∞} (hQ : Measurable Q) {r : ℝ≥0∞}
    (hr : (∫⁻ ω, Q ω ∂P) ≤ r) :
    P {ω | ¬ Q ω < (1 : ℝ≥0∞) / 2} ≤ 2 * r := by
  simp_rw [not_lt]
  calc
    _ ≤ (∫⁻ ω, Q ω ∂P) / (1 / 2) :=
      meas_ge_le_lintegral_div hQ.aemeasurable (by norm_num) (by norm_num)
    _ ≤ r / (1 / 2) := ENNReal.div_le_div_right hr _
    _ = _ := by rw [div_eq_mul_inv, one_div, inv_inv, mul_comm]

end WeightedResidual

section RandomKernel

variable {Ω : Type*} [MeasurableSpace Ω]
variable {L : ℝ} [Fact (0 < L)]
variable {a : ℝ → ℂ}

private theorem operatorKernelEval_continuous (kl : Grid 4 × Grid 4) :
    Continuous (fun f : TorusOperatorH5 ↦ f kl) := by
  have hl : LipschitzWith 1 (fun f : TorusOperatorH5 ↦ f kl) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro f g
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul, lp.coeFn_sub, Pi.sub_apply] using
      lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (f - g) kl
  exact hl.continuous

private theorem localizedAngularConvolution_joint_stronglyMeasurable
    (ha : StronglyMeasurable a) {F : Ω × ℝ → TorusOperatorH5} (hF : StronglyMeasurable F) :
    StronglyMeasurable (fun z : Ω × ℝ ↦
      localizedAngularConvolution a (fun τ ↦ F (z.1, τ)) z.2) := by
  have hsub : Measurable (fun z : (Ω × ℝ) × ℝ ↦ z.1.2 - z.2) :=
    (measurable_snd.comp measurable_fst).sub measurable_snd
  have hparam : Measurable (fun z : (Ω × ℝ) × ℝ ↦ (z.1.1, z.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hm : StronglyMeasurable (fun z : (Ω × ℝ) × ℝ ↦
      a (z.1.2 - z.2) • F (z.1.1, z.2)) :=
    (ha.comp_measurable hsub).smul (hF.comp_measurable hparam)
  exact (hm.integral_prod_right' (ν := (volume : Measure ℝ))).const_smul ((2 * Real.pi)⁻¹ : ℂ)

set_option maxHeartbeats 450000 in
theorem localizedRandomKernel_measurable (L : ℝ) (ha : StronglyMeasurable a)
    {F : Ω × ℝ → TorusOperatorH5} (hF : StronglyMeasurable F) :
    Measurable (fun z : Ω × TorusResidualFrequency ↦
      torusLocalizedResidualH7Coord L a (fun τ ↦ F (z.1, τ)) z.2) := by
  have hconv := localizedAngularConvolution_joint_stronglyMeasurable ha hF
  have hprod : Measurable (fun z : (Ω × ℝ) × (Grid 4 × Grid 4) ↦
      torusLocalizedResidualH7Coord L a (fun τ ↦ F (z.1.1, τ)) (z.1.2, z.2)) := by
    apply measurable_from_prod_countable
    intro kl
    let b := 1 + (∑ j : Fin 4, (gridPoint (2 * Real.pi / L) kl.1 j) ^ 2) +
      ∑ j : Fin 4, (gridPoint (2 * Real.pi / L) kl.2 j) ^ 2
    have hb : 0 ≤ b := by
      dsimp [b]
      exact add_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hw : Measurable (fun t : ℝ ↦
        (Real.sqrt ((b + t ^ 2) ^ (-7 : ℝ) / b ^ (-5 : ℝ)) : ℂ)) := by
      have he (t : ℝ) : (b + t ^ 2) ^ (-7 : ℝ) = ((b + t ^ 2) ^ (7 : ℕ))⁻¹ := by
        rw [Real.rpow_neg (by positivity)]
        norm_cast
      simp_rw [he]
      exact Complex.measurable_ofReal.comp
        ((((measurable_const.add (measurable_id.pow_const 2)).pow_const 7).inv.div_const _).sqrt)
    have hweight : Measurable (fun z : Ω × ℝ ↦
        (Real.sqrt ((b + z.2 ^ 2) ^ (-7 : ℝ) / b ^ (-5 : ℝ)) : ℂ)) := hw.comp measurable_snd
    change Measurable (fun z : Ω × ℝ ↦
      (Real.sqrt ((b + z.2 ^ 2) ^ (-7 : ℝ) / b ^ (-5 : ℝ)) : ℂ) *
        localizedAngularConvolution a (fun τ ↦ F (z.1, τ)) z.2 kl)
    apply Measurable.mul hweight
    change Measurable ((fun f : TorusOperatorH5 ↦ f kl) ∘
      (fun z : Ω × ℝ ↦ localizedAngularConvolution a (fun τ ↦ F (z.1, τ)) z.2))
    exact ((operatorKernelEval_continuous kl).comp_stronglyMeasurable hconv).measurable
  have hp : Measurable (fun z : Ω × TorusResidualFrequency ↦ ((z.1, z.2.1), z.2.2)) :=
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)
  change Measurable ((fun z : (Ω × ℝ) × (Grid 4 × Grid 4) ↦
    torusLocalizedResidualH7Coord L a (fun τ ↦ F (z.1.1, τ)) (z.1.2, z.2)) ∘
      (fun z : Ω × TorusResidualFrequency ↦ ((z.1, z.2.1), z.2.2)))
  exact hprod.comp hp

/-- Norm of the cutoff inversion-line operator family in the isotropic
negative Sobolev Fourier realization. -/
def torusLocalizedOperatorH7Norm (hL : 1 ≤ L) (a : ℝ → ℂ)
    (J : ℝ → (PhysicalTorusL2 L →L[ℂ] PhysicalTorusL2 L)) : ℝ :=
  Real.sqrt (∫⁻ z, ENNReal.ofReal
    (‖torusLocalizedResidualH7Coord L a (fun τ ↦ torusOperatorKernelH5 hL (J τ)) z‖ ^ 2)
    ∂torusResidualFrequencyMeasure).toReal

theorem torusLocalizedOperatorH7Norm_measurable (hL : 1 ≤ L) (ha : StronglyMeasurable a)
    {J : Ω × ℝ → (PhysicalTorusL2 L →L[ℂ] PhysicalTorusL2 L)} (hJ : StronglyMeasurable J) :
    Measurable (fun ω ↦ torusLocalizedOperatorH7Norm hL a (fun τ ↦ J (ω, τ))) := by
  haveI : SigmaFinite torusResidualFrequencyMeasure := by
    unfold torusResidualFrequencyMeasure
    infer_instance
  have hF : StronglyMeasurable (fun z : Ω × ℝ ↦ torusOperatorKernelH5 hL (J z)) :=
    (continuous_torusOperatorKernelH5 hL).comp_stronglyMeasurable hJ
  have h := localizedRandomKernel_measurable L ha hF
  exact (((h.norm.pow_const 2).ennreal_ofReal.lintegral_prod_right'
    (ν := torusResidualFrequencyMeasure)).ennreal_toReal).sqrt

end RandomKernel

/-- Norm form of the isotropic temporal comparison, with a universal
constant and the actual pointwise inversion-line residual. -/
theorem torusLocalizedOperatorH7Norm_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) [Fact (0 < L)] (hL : 1 ≤ L)
      (J R T : ℝ → (PhysicalTorusL2 L →L[ℂ] PhysicalTorusL2 L)) {a : ℝ → ℂ} {A : ℝ},
      StronglyMeasurable a → StronglyMeasurable J →
      0 ≤ A → (∀ τ, angularTimeBracket τ * ‖a τ‖ ≤ A) →
      (∀ τ, J τ = -((R τ).comp (T τ))) →
      (∀ τ, ‖R τ‖ ≤ angularTimeInvBracket τ) →
      Integrable (fun τ ↦ angularTimeInvBracket τ ^ 2 * ‖T τ‖) →
      torusLocalizedOperatorH7Norm hL a J ≤
        C * A * L ^ 2 * ∫ τ, angularTimeInvBracket τ ^ 2 * ‖T τ‖ := by
  obtain ⟨C, hC, h⟩ := torusOperatorLocalizedResidualH7_energy
  let C' := (2 * Real.pi)⁻¹ * 2 * C * Real.sqrt Real.pi
  have hC' : 0 ≤ C' := by dsimp [C']; positivity
  refine ⟨C', hC', ?_⟩
  intro L hL₀ hL J R T a A ha hJ hA₀ hA hres hR hTI
  let M := (2 * Real.pi)⁻¹ * (2 * A) * (C * L ^ 2) *
    (∫ τ, angularTimeInvBracket τ ^ 2 * ‖T τ‖)
  have hI₀ : 0 ≤ ∫ τ, angularTimeInvBracket τ ^ 2 * ‖T τ‖ :=
    integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (norm_nonneg _)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have he := h L hL J R T ha hJ hA₀ hA hres hR hTI
  rw [angularTimeInvBracket_sq_integral] at he
  have htoReal := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne he
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal Real.pi_pos.le] at htoReal
  unfold torusLocalizedOperatorH7Norm
  refine (Real.sqrt_le_sqrt htoReal).trans_eq ?_
  change Real.sqrt (M ^ 2 * Real.pi) = _
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hM]
  dsimp [C', M]
  ring

section ExpectedError

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]

/-- Quantitative comparison on the positivity event. No estimate on the
true resolvent is needed off the event. The residual hypothesis is a
uniform-in-frequency expectation, not the expectation of the supremum. -/
theorem torusLocalizedOperatorH7Norm_restricted_expectation :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) [Fact (0 < L)] (hL : 1 ≤ L)
      (J R T : Ω × ℝ → (PhysicalTorusL2 L →L[ℂ] PhysicalTorusL2 L))
      {a : ℝ → ℂ} {A : ℝ} {r : ℝ≥0∞} {good : Set Ω},
      MeasurableSet good →
      StronglyMeasurable a → StronglyMeasurable J → StronglyMeasurable T →
      0 ≤ A → (∀ τ, angularTimeBracket τ * ‖a τ‖ ≤ A) →
      (∀ ω ∈ good, ∀ τ, J (ω, τ) = -((R (ω, τ)).comp (T (ω, τ)))) →
      (∀ ω ∈ good, ∀ τ, ‖R (ω, τ)‖ ≤ angularTimeInvBracket τ) →
      r < ∞ → (∀ τ, (∫⁻ ω, ENNReal.ofReal ‖T (ω, τ)‖ ∂P) ≤ r) →
      (∫⁻ ω in good, ENNReal.ofReal (torusLocalizedOperatorH7Norm hL a (fun τ ↦ J (ω, τ))) ∂P) ≤
        ENNReal.ofReal (C * A * L ^ 2) * r := by
  obtain ⟨C₀, hC₀, hnorm⟩ := torusLocalizedOperatorH7Norm_le
  refine ⟨C₀ * Real.pi, by positivity, ?_⟩
  intro L hL₀ hL J R T a A r good hg ha hJ hT hA₀ hA hres hR hr₀ hr
  let q (z : Ω × ℝ) := ‖T z‖
  have hq : Measurable q := hT.norm.measurable
  have hqi := operatorResidualFrequencyMass_ae_integrable hq (fun _ ↦ norm_nonneg _) r hr₀ hr
  have hpoint : ∀ᵐ ω ∂P.restrict good,
      ENNReal.ofReal (torusLocalizedOperatorH7Norm hL a (fun τ ↦ J (ω, τ))) ≤
        ENNReal.ofReal (C₀ * A * L ^ 2) * operatorResidualFrequencyMass q ω := by
    filter_upwards [ae_restrict_of_ae hqi, ae_restrict_mem hg] with ω hi hω
    have hωm : Measurable (fun τ : ℝ ↦ (ω, τ)) := measurable_const.prodMk measurable_id
    have hjω := hJ.comp_measurable hωm
    have hb := hnorm L hL (fun τ ↦ J (ω, τ)) (fun τ ↦ R (ω, τ)) (fun τ ↦ T (ω, τ))
      ha hjω hA₀ hA (hres ω hω) (hR ω hω) hi
    unfold operatorResidualFrequencyMass
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (norm_nonneg _)),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hb
  calc
    _ ≤ ∫⁻ ω in good, ENNReal.ofReal (C₀ * A * L ^ 2) * operatorResidualFrequencyMass q ω ∂P :=
      lintegral_mono_ae hpoint
    _ ≤ ∫⁻ ω, ENNReal.ofReal (C₀ * A * L ^ 2) * operatorResidualFrequencyMass q ω ∂P :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ ≤ ENNReal.ofReal (C₀ * A * L ^ 2) * (ENNReal.ofReal Real.pi * r) := by
      rw [lintegral_const_mul _ (operatorResidualFrequencyMass_measurable hq)]
      exact mul_le_mul' le_rfl (operatorResidualFrequencyMass_expected_le hq r hr)
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      ring

end ExpectedError

/-- The two explicit uniform consequences of the manuscript's residual
envelope on periods `1 ≤ L ≤ ε⁻²`. -/
theorem torusResidual_articleEnvelope_rates {ε L g b r K : ℝ}
    (hε : 0 < ε) (hεle : ε ≤ 1) (hL : 1 ≤ L) (hPeriod : L ≤ ε⁻¹ ^ 2)
    (hg : g ≠ 0) (hb : 0 ≤ b) (hbsmall : b ≤ Real.exp (-20)) (hK : 0 ≤ K)
    (hr : r ≤ K * L ^ 3 * |g| * ε⁻¹ ^ 5 * b ^ ⌊|Real.log ε|⌋₊) :
    r ≤ K * Real.exp 20 * |g| * ε ^ 9 ∧
      L ^ 2 * r / |g| ≤ K * Real.exp 20 * ε ^ 5 := by
  have hg₀ : 0 < |g| := abs_pos.mpr hg
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  obtain ⟨h₁, h₂⟩ := uniform_residual_powers hε hL₀ hPeriod
    (coupling_cutoff_power hε hεle hb hbsmall)
  constructor
  · refine hr.trans ?_
    calc
      _ = (K * |g|) * (L ^ 3 * ε⁻¹ ^ 5 * b ^ ⌊|Real.log ε|⌋₊) := by ring
      _ ≤ (K * |g|) * (Real.exp 20 * ε ^ 9) :=
        mul_le_mul_of_nonneg_left h₁ (mul_nonneg hK hg₀.le)
      _ = _ := by ring
  · calc
      _ ≤ L ^ 2 * (K * L ^ 3 * |g| * ε⁻¹ ^ 5 * b ^ ⌊|Real.log ε|⌋₊) / |g| :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr (sq_nonneg _)) hg₀.le
      _ = K * (L ^ 5 * ε⁻¹ ^ 5 * b ^ ⌊|Real.log ε|⌋₊) := by
        field_simp [hg₀.ne']
        ring
      _ ≤ K * (Real.exp 20 * ε ^ 5) := mul_le_mul_of_nonneg_left h₂ hK
      _ = _ := by ring

/-- The manuscript's quantitative residual envelope implies convergence
in probability of the normalized, time-localized actual (H^{-7})
operator-kernel error, uniformly along increasing periods (Lle ε^{-2}). -/
theorem torusOperatorComparison_uniform_closeInMeasure
    {Ω ι : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω) {l : Filter ι}
    (ε L g r : ι → ℝ) [∀ i, Fact (0 < L i)]
    (J R T : ∀ i, Ω × ℝ → (PhysicalTorusL2 (L i) →L[ℂ] PhysicalTorusL2 (L i)))
    (Q : ι → Ω → ℝ≥0∞) {a : ℝ → ℂ} {A K M b : ℝ}
    (hε : ∀ i, 0 < ε i) (hεle : ∀ i, ε i ≤ 1) (hεlim : Tendsto ε l (𝓝 0))
    (hL : ∀ i, 1 ≤ L i) (hPeriod : ∀ i, L i ≤ (ε i)⁻¹ ^ 2)
    (hg : ∀ i, g i ≠ 0) (hM : ∀ i, |g i| ≤ M)
    (hK : 0 ≤ K) (hb : 0 ≤ b) (hbsmall : b ≤ Real.exp (-20))
    (hrates : ∀ i, r i ≤ K * (L i) ^ 3 * |g i| * (ε i)⁻¹ ^ 5 * b ^ ⌊|Real.log (ε i)|⌋₊)
    (ha : StronglyMeasurable a) (hA₀ : 0 ≤ A) (hA : ∀ τ, angularTimeBracket τ * ‖a τ‖ ≤ A)
    (hJ : ∀ i, StronglyMeasurable (J i)) (hT : ∀ i, StronglyMeasurable (T i))
    (hQ : ∀ i, Measurable (Q i))
    (hanchor : ∀ i, (∫⁻ ω, Q i ω ∂(P : Measure Ω)) ≤ ENNReal.ofReal (r i))
    (hfrequency : ∀ i τ, (∫⁻ ω, ENNReal.ofReal ‖T i (ω, τ)‖ ∂(P : Measure Ω)) ≤ ENNReal.ofReal (r i))
    (hres : ∀ i ω, Q i ω < (1 : ℝ≥0∞) / 2 → ∀ τ, J i (ω, τ) = -((R i (ω, τ)).comp (T i (ω, τ))))
    (hR : ∀ i ω, Q i ω < (1 : ℝ≥0∞) / 2 → ∀ τ, ‖R i (ω, τ)‖ ≤ angularTimeInvBracket τ) :
    CloseInMeasure P l
      (fun i ω ↦ torusLocalizedOperatorH7Norm (hL i) a (fun τ ↦ J i (ω, τ)) / |g i|)
      (fun _ _ ↦ (0 : ℝ)) := by
  let good (i : ι) : Set Ω := {ω | Q i ω < (1 : ℝ≥0∞) / 2}
  have hgood (i : ι) : MeasurableSet (good i) := measurableSet_lt (hQ i) measurable_const
  have hscale (i : ι) :=
    torusResidual_articleEnvelope_rates (hε i) (hεle i) (hL i) (hPeriod i) (hg i) hb hbsmall hK (hrates i)
  let badC := 2 * K * Real.exp 20 * M
  have hbad : Tendsto (fun i ↦ (P : Measure Ω) (good i)ᶜ) l (𝓝 0) := by
    have hlim : Tendsto (fun i ↦ ENNReal.ofReal (badC * (ε i) ^ 9)) l (𝓝 0) := by
      simpa only [zero_pow (by decide : (9 : ℕ) ≠ 0), mul_zero, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hεlim.pow 9).const_mul badC)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hlim (fun _ ↦ zero_le _) (fun i ↦ ?_)
    calc
      _ ≤ 2 * ENNReal.ofReal (r i) := operatorResidual_goodEvent_bound (hQ i) (hanchor i)
      _ = ENNReal.ofReal (2 * r i) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ 2 * (K * Real.exp 20 * |g i| * (ε i) ^ 9) :=
            mul_le_mul_of_nonneg_left (hscale i).1 (by norm_num)
          _ ≤ 2 * (K * Real.exp 20 * M * (ε i) ^ 9) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hM i) (mul_nonneg hK (Real.exp_pos _).le))
                (pow_nonneg (hε i).le _)) (by norm_num)
          _ = _ := by dsimp [badC]; ring
  obtain ⟨C, hC, hExpected⟩ :=
    torusLocalizedOperatorH7Norm_restricted_expectation (P := (P : Measure Ω))
  let errorC := C * A * K * Real.exp 20
  have hlim : Tendsto (fun i ↦ ENNReal.ofReal (errorC * (ε i) ^ 5)) l (𝓝 0) := by
    simpa only [zero_pow (by decide : (5 : ℕ) ≠ 0), mul_zero, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hεlim.pow 5).const_mul errorC)
  have hme (i : ι) :
      Measurable (fun ω ↦ torusLocalizedOperatorH7Norm (hL i) a (fun τ ↦ J i (ω, τ))) :=
    torusLocalizedOperatorH7Norm_measurable (hL i) ha (hJ i)
  refine closeInMeasure_of_restricted_expectation (P := P) (good := good)
    (bound := fun i ↦ ENNReal.ofReal (errorC * (ε i) ^ 5)) hgood
    (fun i ↦ (((hme i).div_const _).dist measurable_const).ennreal_ofReal) hlim hbad ?_
  refine Eventually.of_forall fun i ↦ ?_
  have hg₀ : 0 < |g i| := abs_pos.mpr (hg i)
  have he (ω : Ω) : ENNReal.ofReal
      (dist (torusLocalizedOperatorH7Norm (hL i) a (fun τ ↦ J i (ω, τ)) / |g i|) 0) =
        ENNReal.ofReal (|g i|⁻¹) *
          ENNReal.ofReal (torusLocalizedOperatorH7Norm (hL i) a (fun τ ↦ J i (ω, τ))) := by
    have hN : 0 ≤ torusLocalizedOperatorH7Norm (hL i) a (fun τ ↦ J i (ω, τ)) :=
      Real.sqrt_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hN hg₀.le), div_eq_inv_mul,
      ENNReal.ofReal_mul (inv_nonneg.mpr hg₀.le)]
  simp_rw [he]
  rw [lintegral_const_mul _ (hme i).ennreal_ofReal]
  have hi := hExpected (L i) (hL i) (J i) (R i) (T i) (hgood i) ha (hJ i) (hT i)
    hA₀ hA (hres i) (hR i) ENNReal.ofReal_lt_top (hfrequency i)
  calc
    _ ≤ ENNReal.ofReal (|g i|⁻¹) * (ENNReal.ofReal (C * A * (L i) ^ 2) * ENNReal.ofReal (r i)) :=
      mul_le_mul' le_rfl hi
    _ = ENNReal.ofReal (C * A * ((L i) ^ 2 * r i / |g i|)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (inv_nonneg.mpr hg₀.le)]
      congr 1
      ring
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      exact (mul_le_mul_of_nonneg_left (hscale i).2 (mul_nonneg hC hA₀)).trans_eq (by
        dsimp [errorC]
        ring)

end PAM4D
