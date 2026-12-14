import PAM4D.Torus
import PAM4D.Ultraviolet
import PAM4D.Mollifier
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

namespace PAM4D

/-- White noise on a measured space in its finite-dimensional Gaussian
form. A finite Gaussian law is specified by a linear image of independent
real standard normals. Its covariance is the real `L²` Gram matrix. -/
structure WhiteNoiseLaw {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (ν : Measure X) (P : Measure Ω) where
  evaluate : Lp ℝ 2 ν → Ω → ℝ
  measurable_evaluate : ∀ f, Measurable (evaluate f)
  finiteLaw : ∀ {I : Type} [Fintype I] (f : I → Lp ℝ 2 ν),
    ∃ (d : ℕ) (a : I → Fin d → ℝ),
      P.map (fun ω i => evaluate (f i) ω) =
        (uvGaussianArray (ι := Fin d)).map (fun x i => ∑ j : Fin d, a i j * x j) ∧
      ∀ i j, (∑ r : Fin d, a i r * a j r) = @inner ℝ _ _ (f i) (f j)

/-- Wick's formula for the finite evaluations of any white noise in the
Gaussian convention of the paper. The moment identity follows from the
linear Gaussian law and the proved finite-array integration by parts. -/
theorem WhiteNoiseLaw.integral_Wick {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {ν : Measure X} {P : Measure Ω} (W : WhiteNoiseLaw ν P)
    {I : Type} [Fintype I] [LinearOrder I] (f : I → Lp ℝ 2 ν) (s : Finset I) :
    (∫ ω, ∏ i ∈ s, W.evaluate (f i) ω ∂P) =
      uvRealWickSum (fun i j => @inner ℝ _ _ (f i) (f j)) s := by
  obtain ⟨d, a, hLaw, hCov⟩ := W.finiteLaw f
  have hm : Measurable (fun ω i => W.evaluate (f i) ω) :=
    measurable_pi_lambda _ fun i => W.measurable_evaluate (f i)
  have h := uvGaussianLinear_integral_Wick_of_law P (fun ω i => W.evaluate (f i) ω) hm a s hLaw
  have hfun : (fun i j => ∑ r : Fin d, a i r * a j r) = fun i j => @inner ℝ _ _ (f i) (f j) :=
    funext fun i => funext (hCov i)
  rwa [hfun] at h

private theorem bounded_torus_mollifier_memLp {L B : ℝ} [Fact (0 < L)]
    {φ : PAMTorus L → ℝ} (hφ : Measurable φ) (hB : ∀ u, |φ u| ≤ B) (x : PAMTorus L) :
    MemLp (fun y => φ (x - y)) 2 volume :=
  MemLp.of_bound (hφ.comp (measurable_const.sub measurable_id)).aestronglyMeasurable B
    (Filter.Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hB (x - y))

/-- Translating a bounded mollifier on the compact Haar torus gives an
actual square-integrable test for white noise. -/
def mollifierNoiseTest {L B : ℝ} [Fact (0 < L)] {φ : PAMTorus L → ℝ}
    (hφ : Measurable φ) (hB : ∀ u, |φ u| ≤ B) (x : PAMTorus L) : Lp ℝ 2 (volume : Measure (PAMTorus L)) :=
  (bounded_torus_mollifier_memLp hφ hB x).toLp _

theorem mollifierNoiseTest_coeFn {L B : ℝ} [Fact (0 < L)] {φ : PAMTorus L → ℝ}
    (hφ : Measurable φ) (hB : ∀ u, |φ u| ≤ B) (x : PAMTorus L) :
    ⇑(mollifierNoiseTest hφ hB x) =ᵐ[volume] fun y => φ (x - y) :=
  (bounded_torus_mollifier_memLp hφ hB x).coeFn_toLp

theorem mollifierNoiseTest_inner {L B : ℝ} [Fact (0 < L)] {φ : PAMTorus L → ℝ}
    (hφ : Measurable φ) (hB : ∀ u, |φ u| ≤ B) (x z : PAMTorus L) :
    @inner ℝ _ _ (mollifierNoiseTest hφ hB x) (mollifierNoiseTest hφ hB z) =
      ∫ y, φ (x - y) * φ (z - y) := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(bounded_torus_mollifier_memLp hφ hB x).coeFn_toLp,
    (bounded_torus_mollifier_memLp hφ hB z).coeFn_toLp] with y hyx hyz
  change @inner ℝ ℝ _ ((bounded_torus_mollifier_memLp hφ hB x).toLp _ y)
    ((bounded_torus_mollifier_memLp hφ hB z).toLp _ y) = _
  rw [hyx, hyz, real_inner_comm]
  rfl

/-- Wick moments for samples of the mollified microscopic field at any
finite list of points on the same physical torus. The pairing kernel is
the actual Haar convolution of the two translated mollifier tests. -/
theorem mollifiedNoise_Wick {L B : ℝ} [Fact (0 < L)] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
    {φ : PAMTorus L → ℝ} (hφ : Measurable φ) (hB : ∀ u, |φ u| ≤ B)
    {I : Type} [Fintype I] [LinearOrder I] (x : I → PAMTorus L) (s : Finset I) :
    (∫ ω, ∏ i ∈ s, W.evaluate (mollifierNoiseTest hφ hB (x i)) ω ∂P) =
      uvRealWickSum (fun i j => ∫ y, φ (x i - y) * φ (x j - y)) s := by
  have h := W.integral_Wick (fun i => mollifierNoiseTest hφ hB (x i)) s
  simp_rw [mollifierNoiseTest_inner] at h
  exact h

def torusPeriodizedMollifier (L : ℝ) [Fact (0 < L)] (φ : Coordinates 4 → ℂ) (x : PAMTorus L) : ℂ :=
  mollifierPeriodize L φ (torusRepresentative4 L x)

@[simp] theorem torusPeriodizedMollifier_projection (L : ℝ) [Fact (0 < L)]
    (φ : Coordinates 4 → ℂ) (x : Coordinates 4) :
    torusPeriodizedMollifier L φ (torusProjection4 L x) = mollifierPeriodize L φ x := by
  obtain ⟨k, hk⟩ := torusProjection4_eq_lift L (torusProjection4_representative L (torusProjection4 L x))
  rw [torusPeriodizedMollifier, hk, mollifierPeriodize_add_gridPoint]

theorem torusPeriodizedMollifier_measurable {L R : ℝ} [Fact (0 < L)] (hL : 1 ≤ L) (hR : 0 ≤ R)
    {φ : Coordinates 4 → ℂ} (hφ : Measurable φ) (hSupport : ∀ x, R < ‖x‖ → φ x = 0) :
    Measurable (torusPeriodizedMollifier L φ) :=
  (mollifierPeriodize_measurable hL hR φ hφ hSupport).comp (torusRepresentative4_measurable L)

def torusRealMollifier (L : ℝ) [Fact (0 < L)] (φ : Coordinates 4 → ℝ) (x : PAMTorus L) : ℝ :=
  (torusPeriodizedMollifier L (fun x => (φ x : ℂ)) x).re

theorem torusRealMollifier_cast {L : ℝ} [Fact (0 < L)] (φ : Coordinates 4 → ℝ) (x : PAMTorus L) :
    (torusRealMollifier L φ x : ℂ) = torusPeriodizedMollifier L (fun x => (φ x : ℂ)) x := by
  unfold torusRealMollifier torusPeriodizedMollifier mollifierPeriodize
  rw [← Complex.ofReal_tsum]
  simp

private theorem torusPeriodizedMollifier_reflect {L : ℝ} [Fact (0 < L)]
    (φ : Coordinates 4 → ℂ) (x : PAMTorus L) :
    torusPeriodizedMollifier L (fun y => φ (-y)) x = torusPeriodizedMollifier L φ (-x) := by
  obtain ⟨u, hu⟩ : ∃ u, torusProjection4 L u = x := ⟨_, torusProjection4_representative L x⟩
  rw [← hu, torusPeriodizedMollifier_projection, ← show torusProjection4 L (-u) = -torusProjection4 L u from rfl,
    torusPeriodizedMollifier_projection]
  unfold mollifierPeriodize
  rw [← (Equiv.neg (Grid 4)).tsum_eq (f := fun k : Grid 4 => φ ((-u) + gridPoint L k))]
  apply tsum_congr
  intro k
  have hg : gridPoint L (-k) = -(gridPoint L k) := by funext j; simp [gridPoint]
  change φ (-(u + gridPoint L k)) = φ (-u + gridPoint L (-k))
  rw [hg]
  congr 1
  abel

/-- The covariance of the actual periodized mollifier tests is the
periodization of the Euclidean autocorrelation. The Lebesgue Haar-volume
normalization is fixed by `torusProjection4_measurePreserving`. -/
theorem torusPeriodizedMollifier_covariance {L R B : ℝ} [Fact (0 < L)] (hL : 1 ≤ L) (hR : 0 ≤ R)
    (φ : Coordinates 4 → ℂ) (hφ : Measurable φ) (hφInt : Integrable (fun x => φ (-x)))
    (hSupport : ∀ x, R < ‖x‖ → φ x = 0) (hBound : ∀ x, ‖φ x‖ ≤ B) (x z : PAMTorus L) :
    (∫ y, torusPeriodizedMollifier L φ (x - y) * torusPeriodizedMollifier L φ (z - y)) =
      torusPeriodizedMollifier L (fun u => ∫ y, φ (u - y) * φ (-y)) (x - z) := by
  let ψ := fun y => φ (-y)
  have hψ : Measurable ψ := hφ.comp measurable_neg
  have hSuppψ : ∀ y, R < ‖y‖ → ψ y = 0 := fun y hy => hSupport _ (by simpa only [norm_neg] using hy)
  calc
    _ = ∫ y, torusPeriodizedMollifier L φ (x - z - y) * torusPeriodizedMollifier L ψ y := by
      rw [← integral_add_right_eq_self (μ := (volume : Measure (PAMTorus L))) _ z]
      apply integral_congr_ae
      filter_upwards with y
      rw [show x - (y + z) = x - z - y by abel, show z - (y + z) = -y by abel,
        ← torusPeriodizedMollifier_reflect (L := L) φ y]
    _ = _ := by
      have hm : Measurable (fun y => torusPeriodizedMollifier L φ (x - z - y) *
          torusPeriodizedMollifier L ψ y) :=
        ((torusPeriodizedMollifier_measurable hL hR hφ hSupport).comp
          (measurable_const.sub measurable_id)).mul (torusPeriodizedMollifier_measurable hL hR hψ hSuppψ)
      conv_lhs =>
        rw [← (torusProjection4_measurePreserving L).map_eq,
          integral_map (torusProjection4_measurePreserving L).measurable.aemeasurable hm.aestronglyMeasurable]
      have hrepr := torusProjection4_representative L (x - z)
      conv_lhs =>
        rw [← hrepr]
      simp_rw [← torusProjection4_sub, torusPeriodizedMollifier_projection]
      rw [periodMeasure4, mollifierPeriodize_convolution hL hR hR φ ψ hφ hψ hφInt hSupport hSuppψ hBound]
      nth_rw 2 [← hrepr]
      exact (torusPeriodizedMollifier_projection L _ _).symm

theorem torusRealMollifier_measurable {L R : ℝ} [Fact (0 < L)] (hL : 1 ≤ L) (hR : 0 ≤ R)
    {φ : Coordinates 4 → ℝ} (hφ : Measurable φ) (hSupport : ∀ x, R < ‖x‖ → φ x = 0) :
    Measurable (torusRealMollifier L φ) :=
  Complex.continuous_re.measurable.comp (torusPeriodizedMollifier_measurable hL hR
    (Complex.continuous_ofReal.measurable.comp hφ)
    (fun x hx => by rw [hSupport x hx, Complex.ofReal_zero]))

theorem torusRealMollifier_abs_le {L R B : ℝ} [Fact (0 < L)] (hL : 1 ≤ L) (hR : 0 ≤ R)
    {φ : Coordinates 4 → ℝ} (hSupport : ∀ x, R < ‖x‖ → φ x = 0) (hBound : ∀ x, |φ x| ≤ B)
    (x : PAMTorus L) : |torusRealMollifier L φ x| ≤ (mollifierStencil 4 R).card * B := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, torusRealMollifier_cast]
  exact mollifierPeriodize_sup hL hR (fun x => (φ x : ℂ))
    (fun x hx => by change (φ x : ℂ) = 0; rw [hSupport x hx, Complex.ofReal_zero])
    (fun x => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hBound x)
    (torusRepresentative4 L x)

/-- Finite Wick moments for evaluations of the actual periodic mollifier.
Each pair gets the periodized Euclidean covariance, with the dimension-four
Lebesgue Haar normalization throughout. -/
theorem periodizedWhiteNoise_Wick {L R B : ℝ} [Fact (0 < L)] {Ω : Type*} [MeasurableSpace Ω]
    (hL : 1 ≤ L) (hR : 0 ≤ R) {P : Measure Ω}
    (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
    (φ : Coordinates 4 → ℝ) (hφ : Measurable φ) (hφInt : Integrable (fun x => (φ (-x) : ℂ)))
    (hSupport : ∀ x, R < ‖x‖ → φ x = 0) (hBound : ∀ x, |φ x| ≤ B)
    {I : Type} [Fintype I] [LinearOrder I] (x : I → PAMTorus L) (s : Finset I) :
    let hm := torusRealMollifier_measurable hL hR hφ hSupport
    let hb := torusRealMollifier_abs_le hL hR hSupport hBound
    (∫ ω, ∏ i ∈ s, W.evaluate (mollifierNoiseTest hm hb (x i)) ω ∂P) =
      uvRealWickSum (fun i j => (torusPeriodizedMollifier L
        (fun u => ∫ y, (φ (u - y) : ℂ) * (φ (-y) : ℂ)) (x i - x j)).re) s := by
  intro hm hb
  rw [mollifiedNoise_Wick W hm hb x s]
  congr 1
  funext i j
  have h := torusPeriodizedMollifier_covariance hL hR (fun x => (φ x : ℂ))
    (Complex.continuous_ofReal.measurable.comp hφ) hφInt
    (fun x hx => by change (φ x : ℂ) = 0; rw [hSupport x hx, Complex.ofReal_zero])
    (fun x => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hBound x) (x i) (x j)
  simp_rw [← torusRealMollifier_cast, ← Complex.ofReal_mul, integral_complex_ofReal] at h
  simpa only [Complex.ofReal_re, ← Complex.ofReal_mul, integral_complex_ofReal] using congrArg Complex.re h

def mollifierDilation4 (ε : ℝ) (φ : Coordinates 4 → ℂ) (x : Coordinates 4) : ℂ :=
  (ε : ℂ)⁻¹ ^ 4 * φ (ε⁻¹ • x)

def mollifierCorrelation4 (φ : Coordinates 4 → ℂ) (u : Coordinates 4) : ℂ :=
  ∫ y, φ (u - y) * φ (-y)

/-- The autocorrelation has exactly the same density scaling as the
mollifier. The change of variables accounts for all four powers of `ε`. -/
theorem mollifierCorrelation4_dilation {ε : ℝ} (hε : 0 < ε) (φ : Coordinates 4 → ℂ) (u : Coordinates 4) :
    mollifierCorrelation4 (mollifierDilation4 ε φ) u = mollifierDilation4 ε (mollifierCorrelation4 φ) u := by
  let g : Coordinates 4 → ℂ := fun z => φ (ε⁻¹ • u - z) * φ (-z)
  let c : ℂ := (ε : ℂ)⁻¹ ^ 4
  have hdr (y : Coordinates 4) : mollifierDilation4 ε φ (u - y) * mollifierDilation4 ε φ (-y) =
      (c * c) * g (ε⁻¹ • y) := by
    simp only [mollifierDilation4, smul_sub, smul_neg, g, c]
    ring
  have hdim : Module.finrank ℝ (Coordinates 4) = 4 := by simp [Coordinates, Module.finrank_pi]
  have hεC : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have hscalar : (c * c) * ((ε ^ 4 : ℝ) : ℂ) = c := by
    dsimp [c]
    push_cast
    field_simp [hεC]
  unfold mollifierCorrelation4 mollifierDilation4
  calc
    (∫ y, mollifierDilation4 ε φ (u - y) * mollifierDilation4 ε φ (-y)) =
        (c * c) * ∫ y, g (ε⁻¹ • y) := by
      simp_rw [hdr, integral_const_mul]
    _ = _ := by
      rw [Measure.integral_comp_inv_smul_of_nonneg volume g hε.le, hdim, Complex.real_smul]
      change (c * c) * (((ε ^ 4 : ℝ) : ℂ) * ∫ y, g y) = c * ∫ y, g y
      rw [← mul_assoc, hscalar]

theorem mollifierPeriodize_dilation4 {L ε : ℝ} (hε : 0 < ε) (φ : Coordinates 4 → ℂ) (z : Coordinates 4) :
    mollifierPeriodize L (mollifierDilation4 ε φ) (ε • z) =
      (ε : ℂ)⁻¹ ^ 4 * mollifierPeriodize (L / ε) φ z := by
  unfold mollifierPeriodize mollifierDilation4
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  have hg : ε⁻¹ • (ε • z + gridPoint L k) = z + gridPoint (L / ε) k := by
    funext j
    change ε⁻¹ * (ε * z j + L * (k j : ℝ)) = z j + L / ε * (k j : ℝ)
    field_simp [hε.ne']
    ring
  rw [hg]

/-- UV white-noise covariance at unit scale. Multiplying both fields by
`ε²` cancels precisely the density factor of the scaled covariance. -/
theorem unitScaleMollifierCovariance {L ε : ℝ} (hε : 0 < ε) (φ : Coordinates 4 → ℂ) (z : Coordinates 4) :
    (ε : ℂ) ^ 4 * mollifierPeriodize L (mollifierCorrelation4 (mollifierDilation4 ε φ)) (ε • z) =
      mollifierPeriodize (L / ε) (mollifierCorrelation4 φ) z := by
  have heq : mollifierCorrelation4 (mollifierDilation4 ε φ) =
      mollifierDilation4 ε (mollifierCorrelation4 φ) := funext (mollifierCorrelation4_dilation hε φ)
  rw [heq, mollifierPeriodize_dilation4 hε, ← mul_assoc, inv_pow]
  have hεC : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  rw [mul_inv_cancel₀ (pow_ne_zero _ hεC), one_mul]

end PAM4D
