import FixedMass.Invertibility
import FixedMass.Law

/-! The exact operator and limit-probe changes from a counterterm shift of
order `g`. Passing a limit through a Gaussian density tilt is a separate input. -/

noncomputable section

namespace FixedMass

open MeasureTheory PAM4D
open scoped ComplexConjugate ContinuousMap InnerProductSpace

local instance unitTorusPositiveMassShift : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Increasing the counterterm by `g*d` is precisely translation of the
constant noise coordinate by `-d`. The operator equality is on its domain. -/
theorem fixedMassOperator_shift_counterterm (m strength ε C d : ℝ)
    (noise : C(UnitTorus, ℂ)) :
    fixedMassOperator m strength ε (C + coupling strength ε * d) noise =
      fixedMassOperator m strength ε C (noise + ContinuousMap.const UnitTorus ((-d : ℝ) : ℂ)) := by
  rw [fixedMassOperator_add_constant_mode]
  have hCast : ((C + coupling strength ε * d : ℝ) : ℂ) =
      (C : ℂ) + ((coupling strength ε * d : ℝ) : ℂ) := Complex.ofReal_add _ _
  have hNeg : ((coupling strength ε * -d : ℝ) : ℂ) =
      -((coupling strength ε * d : ℝ) : ℂ) := by rw [mul_neg, Complex.ofReal_neg]
  unfold fixedMassOperator
  rw [hCast, hNeg, add_smul, neg_smul]
  abel

/-- The two corresponding bounded resolvents agree whenever the inverses
exist. This compares versions without selecting a value at a pole. -/
theorem domainInverse_shift_counterterm {m strength ε C d : ℝ} {noise : C(UnitTorus, ℂ)}
    {R S : UnitTorusOperator}
    (hR : IsDomainInverse (fixedMassOperator m strength ε (C + coupling strength ε * d) noise) R)
    (hS : IsDomainInverse (fixedMassOperator m strength ε C
      (noise + ContinuousMap.const UnitTorus ((-d : ℝ) : ℂ))) S) : R = S := by
  rw [fixedMassOperator_shift_counterterm] at hR
  exact hR.unique hS

theorem bareGreen_inner_symmetric (m : ℝ) (hm : 0 < m) (f k : UnitTorusL2) :
    ⟪bareGreen m hm f, k⟫_ℂ = ⟪f, bareGreen m hm k⟫_ℂ := by
  have hSymm (x y : UnitTorusDomain) :
      ⟪(x : UnitTorusL2), bareDomainOperator m y⟫_ℂ =
        ⟪bareDomainOperator m x, (y : UnitTorusL2)⟫_ℂ := by
    simp only [bareDomainOperator, LinearMap.add_apply, LinearMap.smul_apply, Submodule.subtype_apply,
      inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, torusFreeGenerator_symmetric,
      map_sub, map_one, Complex.conj_ofReal, RCLike.conj_to_real]
  let G := bareGreen m hm
  have hG := bareGreen_isDomainInverse m hm
  let x : UnitTorusDomain := ⟨G f, hG.inDomain f⟩
  let y : UnitTorusDomain := ⟨G k, hG.inDomain k⟩
  have h := hSymm x y
  change ⟪G f, bareDomainOperator m y⟫_ℂ = ⟪bareDomainOperator m x, G k⟫_ℂ at h
  rw [show bareDomainOperator m x = f from hG.apply_inverse f,
    show bareDomainOperator m y = k from hG.apply_inverse k] at h
  exact h

/-- The constant mode of four-dimensional white noise on unit volume. -/
def unitConstantMode : RealTorusL2 := (memLp_const (1 : ℝ)).toLp fun _ => 1

theorem unitConstantMode_coe : ⇑unitConstantMode =ᵐ[(volume : Measure UnitTorus)] fun _ => 1 :=
  (memLp_const (1 : ℝ)).coeFn_toLp

/-- A constant perturbation pairs with the product of the two Green tests
as the matrix element of `G²`. The tests' Green images are real. -/
theorem inner_unitConstant_greenProductTest (m : ℝ) (hm : 0 < m) (f k : UnitTorusL2)
    (hf : ∀ᵐ x ∂(volume : Measure UnitTorus), (bareGreen m hm f x).im = 0)
    (hk : ∀ᵐ x ∂(volume : Measure UnitTorus), (bareGreen m hm k x).im = 0)
    (hq : MemLp (fun x => (bareGreen m hm f x).re * (bareGreen m hm k x).re)
      2 (volume : Measure UnitTorus)) :
    ⟪unitConstantMode, greenProductTest m hm f k hq⟫_ℝ =
      (⟪f, bareGreen m hm (bareGreen m hm k)⟫_ℂ).re := by
  rw [← bareGreen_inner_symmetric m hm f (bareGreen m hm k)]
  let q := greenProductTest m hm f k hq
  have hInt : (∫ x, ⟪unitConstantMode x, q x⟫_ℝ ∂(volume : Measure UnitTorus)) =
      ∫ x, q x ∂(volume : Measure UnitTorus) := by
    apply integral_congr_ae
    filter_upwards [unitConstantMode_coe] with x hx
    rw [hx, RCLike.inner_apply', map_one, one_mul]
  have hComplex : (∫ x, ⟪bareGreen m hm f x, bareGreen m hm k x⟫_ℂ ∂(volume : Measure UnitTorus)) =
      ∫ x, (q x : ℂ) ∂(volume : Measure UnitTorus) := by
    apply integral_congr_ae
    filter_upwards [hf, hk, greenProductTest_coe m hm f k hq] with x hfx hkx hqx
    change q x = _ at hqx
    apply Complex.ext
    · rw [RCLike.inner_apply', Complex.mul_re]
      simpa only [Complex.conj_re, Complex.conj_im, Complex.ofReal_re, hfx, neg_zero, zero_mul,
        sub_zero] using hqx.symm
    · rw [RCLike.inner_apply', Complex.mul_im]
      simp only [Complex.conj_re, Complex.conj_im, Complex.ofReal_im, hfx, hkx, neg_zero,
        mul_zero, zero_mul, add_zero]
  rw [L2.inner_def, L2.inner_def, hInt, hComplex, integral_complex_ofReal, Complex.ofReal_re]

/-- Evaluate the first white noise after translation in its constant mode.
The independent noise is retained, and this probe uses no noise test from
the first component of the joint law. -/
def translatedKernelGaussianProbe {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (b d : ℝ) (q : RealTorusL2) (ω : Ω) : ℝ :=
  (W.evaluate (b⁻¹ • q) ω - d * ⟪unitConstantMode, b⁻¹ • q⟫_ℝ) +
    W'.evaluate (independentCoefficient b • q) ω

theorem translatedKernelGaussianProbe_greenProduct {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (strength d m : ℝ) (hm : 0 < m) (f k : UnitTorusL2)
    (hf : ∀ᵐ x ∂(volume : Measure UnitTorus), (bareGreen m hm f x).im = 0)
    (hk : ∀ᵐ x ∂(volume : Measure UnitTorus), (bareGreen m hm k x).im = 0)
    (hq : MemLp (fun x => (bareGreen m hm f x).re * (bareGreen m hm k x).re)
      2 (volume : Measure UnitTorus)) (ω : Ω) :
    translatedKernelGaussianProbe W W' (beta strength) d (greenProductTest m hm f k hq) ω =
      gaussianProbe W W' (beta strength) 0 (greenProductTest m hm f k hq) ω -
        d * (beta strength)⁻¹ * (⟪f, bareGreen m hm (bareGreen m hm k)⟫_ℂ).re := by
  rw [translatedKernelGaussianProbe, gaussianProbe, zero_add, real_inner_smul_right,
    inner_unitConstant_greenProductTest m hm f k hf hk hq]
  ring

end FixedMass
