import FixedMass.Parameters
import PAM4D.TorusFreeResolvent
import PAM4D.NoiseMultiplication
import PAM4D.NoiseContinuousVersion

/-!
# The fixed-mass operator on the unit four-torus

The free Green operator, the common Fourier domain, and multiplication by
a continuous periodic field are the corresponding constructions in PAM4D.
Here they are specialized to unit volume and to a fixed positive mass.
-/

open Filter MeasureTheory PAM4D
open scoped ContinuousMap ENNReal InnerProductSpace

noncomputable section

namespace FixedMass

local instance unitTorusPositive : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

abbrev UnitTorus := PAMTorus 1
abbrev UnitTorusL2 := PhysicalTorusL2 1
abbrev RealTorusL2 := Lp ℝ 2 (volume : Measure UnitTorus)
abbrev UnitTorusOperator := PhysicalTorusOperator 1
abbrev UnitTorusDomain := torusFreeDomain 1

private theorem complexMass_pos {m : ℝ} (hm : 0 < m) : 0 < (m : ℂ).re := by
  simpa only [Complex.ofReal_re] using hm

/-- \(G=(m-\Delta)^{-1}\) on \(L^2(\mathbb T^4)\). -/
def bareGreen (m : ℝ) (hm : 0 < m) : UnitTorusOperator :=
  torusFreeResolvent (m : ℂ) (complexMass_pos hm)

/-- \(D=m-\Delta\) on the common Fourier domain. The existing free generator
already includes a unit mass. -/
def bareDomainOperator (m : ℝ) : UnitTorusDomain →ₗ[ℂ] UnitTorusL2 :=
  torusFreeGenerator 1 + ((m : ℂ) - 1) • (torusFreeDomain 1).subtype

/-- \(A_\varepsilon=D+C_\varepsilon-gM_{\xi_\varepsilon}\) on the same
domain. A continuous mollified sample gives a bounded multiplication
operator on the ambient \(L^2\) space. -/
def fixedMassOperator (m strength ε counterterm : ℝ) (noise : C(UnitTorus, ℂ)) :
    UnitTorusDomain →ₗ[ℂ] UnitTorusL2 :=
  bareDomainOperator m + (counterterm : ℂ) • (torusFreeDomain 1).subtype -
    (torusScaledNoiseOperator (coupling strength ε : ℂ) noise).toLinearMap.comp
      (torusFreeDomain 1).subtype

theorem fixedMassOperator_apply (m strength ε counterterm : ℝ) (noise : C(UnitTorus, ℂ))
    (f : UnitTorusDomain) :
    fixedMassOperator m strength ε counterterm noise f =
      torusFreeGenerator 1 f + ((m : ℂ) - 1) • (f : UnitTorusL2) +
        (counterterm : ℂ) • (f : UnitTorusL2) -
        (coupling strength ε : ℂ) • torusMultiplication noise (f : UnitTorusL2) := rfl

/-- A bounded inverse of a map on the Fourier domain has image in that
domain and satisfies both inverse identities. -/
structure IsDomainInverse (A : UnitTorusDomain →ₗ[ℂ] UnitTorusL2)
    (R : UnitTorusOperator) : Prop where
  inDomain : ∀ f, R f ∈ torusFreeDomain 1
  apply_inverse : ∀ f, A ⟨R f, inDomain f⟩ = f
  inverse_apply : ∀ f : UnitTorusDomain, R (A f) = (f : UnitTorusL2)

theorem IsDomainInverse.unique {A : UnitTorusDomain →ₗ[ℂ] UnitTorusL2}
    {R S : UnitTorusOperator} (hR : IsDomainInverse A R) (hS : IsDomainInverse A S) :
    R = S := by
  ext f : 1
  have h := hR.inverse_apply ⟨S f, hS.inDomain f⟩
  rw [hS.apply_inverse f] at h
  exact h

theorem bareGreen_norm_le (m : ℝ) (hm : 0 < m) : ‖bareGreen m hm‖ ≤ m⁻¹ := by
  simpa only [bareGreen, Complex.ofReal_re] using
    torusFreeResolvent_norm_le (L := 1) (m : ℂ) (complexMass_pos hm)

theorem bareGreen_isDomainInverse (m : ℝ) (hm : 0 < m) :
    IsDomainInverse (bareDomainOperator m) (bareGreen m hm) := by
  refine ⟨torusFreeResolvent_in_domain (m : ℂ) (complexMass_pos hm), ?_, ?_⟩
  · intro f
    exact torusFreeGenerator_resolvent (m : ℂ) (complexMass_pos hm) f
  · intro f
    let e := (torusOperatorFourierBasis 1).repr
    apply e.injective
    ext j
    have hMass : (m : ℂ) + (squareSum (periodicFrequency 1 j) : ℂ) ≠ 0 := by
      intro hz
      have h := congrArg Complex.re hz
      simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at h
      have hs : 0 ≤ squareSum (periodicFrequency 1 j) :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    have hFourier : e (bareDomainOperator m f) j =
        ((m : ℂ) + (squareSum (periodicFrequency 1 j) : ℂ)) * e (f : UnitTorusL2) j := by
      change e (torusFreeGenerator 1 f + ((m : ℂ) - 1) • (f : UnitTorusL2)) j = _
      simp only [e, map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, torusFreeGenerator_repr]
      ring
    change e (torusFreeResolvent (m : ℂ) (complexMass_pos hm) (bareDomainOperator m f)) j =
      e (f : UnitTorusL2) j
    rw [show e = (torusOperatorFourierBasis 1).repr from rfl, torusFreeResolvent_repr,
      ← show e = (torusOperatorFourierBasis 1).repr from rfl, hFourier,
      torusFreeResolventSymbol, ← mul_assoc, inv_mul_cancel₀ hMass, one_mul]

/-- The kernel operator \((A_\varepsilon^{-1}-G)/g\) for the chosen version of
the microscopic inverse. -/
def normalizedKernel (m strength ε : ℝ) (hm : 0 < m) (R : UnitTorusOperator) :
    UnitTorusOperator :=
  (((coupling strength ε)⁻¹ : ℝ) : ℂ) • (R - bareGreen m hm)

theorem continuous_normalizedKernel (m strength ε : ℝ) (hm : 0 < m) :
    Continuous (normalizedKernel m strength ε hm) :=
  continuous_const.smul (continuous_id.sub continuous_const)

/-- Realization of each normalized microscopic kernel in the earlier
weighted Fourier \(H^{-5}\) space. -/
def normalizedFourierKernel (m strength ε : ℝ) (hm : 0 < m)
    (R : UnitTorusOperator) : TorusOperatorH5 :=
  torusOperatorKernelH5 le_rfl (normalizedKernel m strength ε hm R)

theorem continuous_normalizedFourierKernel (m strength ε : ℝ) (hm : 0 < m) :
    Continuous (normalizedFourierKernel m strength ε hm) :=
  (continuous_torusOperatorKernelH5 (L := 1) le_rfl).comp
    (continuous_normalizedKernel m strength ε hm)

/-- The normalized kernel paired against a tensor of real tests, represented
in complex \(L^2\). Taking the real part also defines the probe on all of
the ambient space. -/
def normalizedMatrix (m strength ε : ℝ) (hm : 0 < m)
    (R : UnitTorusOperator) (f k : UnitTorusL2) : ℝ :=
  (⟪f, normalizedKernel m strength ε hm R k⟫_ℂ).re

theorem continuous_normalizedMatrix (m strength ε : ℝ) (hm : 0 < m)
    (f k : UnitTorusL2) : Continuous (fun R => normalizedMatrix m strength ε hm R f k) :=
  Complex.continuous_re.comp (continuous_const.inner
    ((ContinuousLinearMap.apply ℂ UnitTorusL2 k).continuous.comp
      (continuous_normalizedKernel m strength ε hm)))

theorem normalizedMatrix_eq (m strength ε : ℝ) (hm : 0 < m)
    (R : UnitTorusOperator) (f k : UnitTorusL2) :
    normalizedMatrix m strength ε hm R f k =
      ((⟪f, R k⟫_ℂ).re - (⟪f, bareGreen m hm k⟫_ℂ).re) / coupling strength ε := by
  simp only [normalizedMatrix, normalizedKernel, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply, inner_smul_right, inner_sub_right,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re]
  ring

/-- For real smooth \(f,k\), the white-noise test of the limit kernel is
\((Gf)(Gk)\). The real parts agree with the real Green images, and the
square-integrability input packages the actual product in real \(L^2\). -/
def greenProductTest (m : ℝ) (hm : 0 < m) (f k : UnitTorusL2)
    (hprod : MemLp (fun x => (bareGreen m hm f x).re * (bareGreen m hm k x).re)
      2 (volume : Measure UnitTorus)) : RealTorusL2 :=
  hprod.toLp _

theorem greenProductTest_coe (m : ℝ) (hm : 0 < m) (f k : UnitTorusL2)
    (hprod : MemLp (fun x => (bareGreen m hm f x).re * (bareGreen m hm k x).re)
      2 (volume : Measure UnitTorus)) :
    ⇑(greenProductTest m hm f k hprod) =ᵐ[volume]
      (fun x => (bareGreen m hm f x).re * (bareGreen m hm k x).re) :=
  hprod.coeFn_toLp

/-- The translated, periodized dilation
\(\varphi_\varepsilon(x-\cdot)\) as a white-noise test on the unit torus. -/
def microscopicNoiseTest {ε R B : ℝ} {φ : Coordinates 4 → ℝ}
    (hε : 0 < ε) (hR : 0 ≤ R) (hφ : Measurable φ)
    (hSupport : ∀ z, R < ‖z‖ → φ z = 0) (hBound : ∀ z, |φ z| ≤ B)
    (x : UnitTorus) : RealTorusL2 :=
  let hr := mul_nonneg hε.le hR
  let hs := realMollifierDilation4_support hε hSupport
  mollifierNoiseTest (torusRealMollifier_measurable le_rfl hr
    (realMollifierDilation4_measurable ε hφ) hs)
    (torusRealMollifier_abs_le le_rfl hr hs (realMollifierDilation4_abs_bound hε hBound)) x

theorem microscopicNoiseTest_coe {ε R B : ℝ} {φ : Coordinates 4 → ℝ}
    (hε : 0 < ε) (hR : 0 ≤ R) (hφ : Measurable φ)
    (hSupport : ∀ z, R < ‖z‖ → φ z = 0) (hBound : ∀ z, |φ z| ≤ B)
    (x : UnitTorus) :
    ⇑(microscopicNoiseTest hε hR hφ hSupport hBound x) =ᵐ[volume]
      (fun y => torusRealMollifier 1 (realMollifierDilation4 ε φ) (x - y)) := by
  let hr := mul_nonneg hε.le hR
  let hs := realMollifierDilation4_support hε hSupport
  exact mollifierNoiseTest_coeFn (torusRealMollifier_measurable le_rfl hr
    (realMollifierDilation4_measurable ε hφ) hs)
    (torusRealMollifier_abs_le le_rfl hr hs (realMollifierDilation4_abs_bound hε hBound)) x

/-- The periodized mollification has continuous samples on the same
probability space as the original white noise. The sample takes real values,
viewed in the complex continuous-function space used by the operator. -/
theorem exists_microscopicNoise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {ε R B : ℝ} {φ : Coordinates 4 → ℝ}
    (hε : 0 < ε) (hR : 0 ≤ R) (hφ : ContDiff ℝ 1 φ)
    (hSupport : ∀ z, R < ‖z‖ → φ z = 0) (hBound : ∀ z, |φ z| ≤ B) :
    ∃ ξ : Ω → C(UnitTorus, ℂ), StronglyMeasurable ξ ∧
      (∀ ω x, (ξ ω x).im = 0) ∧
      ∀ x, (fun ω => ξ ω x) =ᵐ[P] (fun ω =>
        (W.evaluate (microscopicNoiseTest hε hR hφ.continuous.measurable hSupport hBound x) ω : ℂ)) := by
  have hDil : ContDiff ℝ 1 (realMollifierDilation4 ε φ) :=
    contDiff_const.mul (hφ.comp (contDiff_const.smul contDiff_id))
  have hDilSupport := realMollifierDilation4_support hε hSupport
  have hCompact : HasCompactSupport (realMollifierDilation4 ε φ) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Coordinates 4) (ε * R))
    intro z hz
    by_contra hn
    have hfar : ε * R < ‖z‖ := lt_of_not_ge (by simpa only [Metric.mem_closedBall, dist_zero_right] using hn)
    exact hz (hDilSupport z hfar)
  obtain ⟨ξ, hξm, hξ, hξc⟩ := exists_continuous_periodizedWhiteNoise le_rfl
    (mul_nonneg hε.le hR) W hDil hCompact hDilSupport (realMollifierDilation4_abs_bound hε hBound)
  refine ⟨torusNoiseSupSample ξ hξc, ?_, ?_, ?_⟩
  · have hPoint (x : UnitTorus) : Measurable (ξ x) :=
      hξm.comp (measurable_const.prodMk measurable_id)
    exact continuousSample_stronglyMeasurable _
      (fun x => Complex.continuous_ofReal.measurable.comp (hPoint x))
  · intro ω x
    exact Complex.ofReal_im (ξ x ω)
  · intro x
    filter_upwards [hξ x] with ω hω
    exact congrArg Complex.ofReal hω

end FixedMass
