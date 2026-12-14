import PAM4D.EndpointFourier
import PAM4D.PhysicalDiagram
import PAM4D.TorusMassCentering
import PAM4D.TorusFreeResolvent

/-! Identification of the affine-mass time test on physical torus Fourier modes. -/

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Topology

noncomputable section

namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]

private def torusHeatEigenvalue (L : ℝ) (k : Grid 4) : ℝ :=
  squareSum (periodicFrequency L k)

omit [Fact (0 < L)] in
private theorem torusHeatEigenvalue_nonneg (k : Grid 4) : 0 ≤ torusHeatEigenvalue L k := by
  unfold torusHeatEigenvalue squareSum
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private theorem torusMassiveHeat_mode {t : ℝ} (ht : 0 < t) (k : Grid 4) (a : PAMTorus L) :
    (∫ x, (torusMassiveHeat L t (x-a) : ℂ) * compactTorusCharacter L k x) =
      causalDecay (1 + torusHeatEigenvalue L k) t * compactTorusCharacter L k a := by
  simp only [torusMassiveHeat, Complex.ofReal_mul, mul_assoc, integral_const_mul,
    compactTorusHeat4_shifted_fourierMultiplier L ht, causalDecay, indicator_of_mem (show t ∈ Ioi 0 from ht)]
  rw [← mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
  simp only [torusHeatEigenvalue, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one]
  congr 2
  ring

private theorem torusMassiveHeat_mode_factor {t : ℝ} (ht : 0 < t) (k : Grid 4) (a : PAMTorus L)
    (c : ℂ) :
    (∫ y, (torusMassiveHeat L t (a-y) : ℂ) * (c * compactTorusCharacter L k y)) =
      c * (causalDecay (1 + torusHeatEigenvalue L k) t * compactTorusCharacter L k a) := by
  rw [← torusMassiveHeat_mode ht k a, ← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun y ↦ by
    change (torusMassiveHeat L t (a-y) : ℂ) * (c * compactTorusCharacter L k y) =
      c * ((torusMassiveHeat L t (y-a) : ℂ) * compactTorusCharacter L k y)
    have hEven : torusMassiveHeat L t (a-y) = torusMassiveHeat L t (y-a) := by
      unfold torusMassiveHeat
      rw [← neg_sub y a, compactTorusHeat4_neg]
    rw [hEven]
    ring

/-- The two physical torus heat factors tested against two endpoint characters. -/
def torusHeatModeSpatial (β : ℝ) (φ : ℝ → ℂ) (k l : Grid 4) (t s : ℝ)
    (a : PAMTorus L) : ℂ :=
  ∫ x, (torusMassiveHeat L (β*(t-s)) (x-a) : ℂ) *
    ∫ y, (torusMassiveHeat L (β*s) (a-y) : ℂ) *
      (φ t * compactTorusCharacter L k x * compactTorusCharacter L l y)

/-- The deterministic response to the time-dependent Fourier test. -/
def torusHeatModeResponse (β T : ℝ) (φ : ℝ → ℂ) (k l : Grid 4) (a : PAMTorus L) : ℂ :=
  ∫ t in Ioo 0 T, ∫ s in Ioo 0 t, torusHeatModeSpatial β φ k l t s a

private theorem causalDecay_scale {β : ℝ} (hβ : 0 < β) (b t : ℝ) :
    causalDecay b (β*t) = causalDecay (β*b) t := by
  by_cases ht : 0 < t
  · simp only [causalDecay, indicator_of_mem (show β*t ∈ Ioi 0 from mul_pos hβ ht),
      indicator_of_mem (show t ∈ Ioi 0 from ht), Complex.ofReal_mul]
    congr 1
    ring
  · simp [causalDecay, ht, mul_pos_iff_of_pos_left hβ]

theorem torusHeatModeSpatial_eq {β t s : ℝ} (hβ : 0 < β) (hs : s ∈ Ioo (0 : ℝ) t)
    (φ : ℝ → ℂ) (k l : Grid 4) (a : PAMTorus L) :
    torusHeatModeSpatial β φ k l t s a =
      (compactTorusCharacter L k a * compactTorusCharacter L l a) *
        (causalDecay (β*(1 + torusHeatEigenvalue L k)) (t-s) *
          causalDecay (β*(1 + torusHeatEigenvalue L l)) s * φ t) := by
  simp only [torusHeatModeSpatial, torusMassiveHeat_mode_factor (mul_pos hβ hs.1)]
  let c := causalDecay (1 + torusHeatEigenvalue L l) (β*s) * compactTorusCharacter L l a
  calc
    _ = (∫ x, (torusMassiveHeat L (β*(t-s)) (x-a) : ℂ) * compactTorusCharacter L k x) * (φ t * c) := by
      rw [← integral_mul_const]
      apply integral_congr_ae
      exact .of_forall fun _ ↦ by dsimp [c]; ring
    _ = _ := by
      rw [torusMassiveHeat_mode (mul_pos hβ (sub_pos.mpr hs.2)) k a]
      dsimp [c]
      simp only [causalDecay_scale hβ]
      ring

private theorem causalDecay_pair_integral (b c t : ℝ) :
    (∫ s in Ioo (0 : ℝ) t, causalDecay b (t-s) * causalDecay c s) =
      laplaceTimeConvolution (causalDecay c) (causalDecay b) t := by
  rw [laplaceTimeConvolution, ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards with s
  by_cases h : s ∈ Ioo (0 : ℝ) t
  · rw [indicator_of_mem h, mul_comm]
  · rw [indicator_of_not_mem h]
    by_cases hs : 0 < s
    · have hts : ¬ 0 < t-s := by intro h'; exact h ⟨hs,sub_pos.mp h'⟩
      simp [causalDecay, hts]
    · simp [causalDecay, hs]

theorem torusHeatModeResponse_eq {β T : ℝ} (hβ : 0 < β) (φ : ℝ → ℂ)
    (hφT : ∀ t, t ∉ Ioo 0 T → φ t = 0) (k l : Grid 4) (a : PAMTorus L) :
    torusHeatModeResponse β T φ k l a =
      (compactTorusCharacter L k a * compactTorusCharacter L l a) *
        ∫ t, laplaceTimeConvolution (causalDecay (β*(1 + torusHeatEigenvalue L l)))
          (causalDecay (β*(1 + torusHeatEigenvalue L k))) t * φ t := by
  let e (i : Grid 4) := β * (1 + torusHeatEigenvalue L i)
  let κ := compactTorusCharacter L k a * compactTorusCharacter L l a
  unfold torusHeatModeResponse
  have ht (t : ℝ) :
      (∫ s in Ioo (0 : ℝ) t, torusHeatModeSpatial β φ k l t s a) =
        κ * (laplaceTimeConvolution (causalDecay (e l)) (causalDecay (e k)) t * φ t) := by
    rw [← causalDecay_pair_integral, ← integral_mul_const, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ torusHeatModeSpatial_eq hβ hs φ k l a
  simp_rw [ht, integral_const_mul]
  refine congrArg (κ * ·) ?_
  rw [← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards with t
  by_cases h : t ∈ Ioo 0 T
  · simp [h,e]
  · simp [h,hφT t h]

omit [Fact (0 < L)] in
private theorem affine_resolventMode {β : ℝ} (hβ : 0 < β) (τ : ℝ) (k : Grid 4) :
    ((1 + ((β*(1 + torusHeatEigenvalue L k) : ℝ) : ℂ)) + (τ : ℂ) * Complex.I)⁻¹ =
      (β : ℂ)⁻¹ * torusFreeResolventSymbol L (parabolicAffineMass β τ) k := by
  have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  rw [torusFreeResolventSymbol, ← mul_inv]
  congr 1
  simp only [parabolicAffineMass, parabolicLaplaceLine, torusHeatEigenvalue, Complex.ofReal_mul,
    Complex.ofReal_add, Complex.ofReal_one]
  field_simp [hβC]
  ring

/-- Tested affine-mass inversion with the physical Haar torus heat kernels
and the two factors of inverse time scaling. -/
theorem torusHeatModeResponse_affineMass {β T : ℝ} (hβ : 0 < β) {φ : ℝ → ℂ}
    (hφT : ∀ t, t ∉ Ioo 0 T → φ t = 0)
    (hφc : Continuous (fun t : ℝ ↦ Complex.exp (t : ℂ) * φ t))
    (hφ : Integrable (fun t : ℝ ↦ Complex.exp (t : ℂ) * φ t))
    (hφhat : Integrable (𝓕 (fun t : ℝ ↦ Complex.exp (t : ℂ) * φ t)))
    (k l : Grid 4) (a : PAMTorus L) :
    torusHeatModeResponse β T φ k l a =
      (compactTorusCharacter L k a * compactTorusCharacter L l a) *
        ((((2*Real.pi)⁻¹ : ℝ) : ℂ) * (β : ℂ)⁻¹ ^ 2 * ∫ τ : ℝ,
          torusFreeResolventSymbol L (parabolicAffineMass β τ) k *
          torusFreeResolventSymbol L (parabolicAffineMass β τ) l *
          angularFourier (fun t : ℝ ↦ Complex.exp (t : ℂ) * φ t) (-τ)) := by
  have hL₁ (i : Grid 4) : 0 ≤ β*(1 + torusHeatEigenvalue L i) :=
    mul_nonneg hβ.le (by linarith [torusHeatEigenvalue_nonneg (L := L) i])
  rw [torusHeatModeResponse_eq hβ φ hφT, causalTimeConvolution_laplace_line_inverse
    (hL₁ l) (hL₁ k) hφc hφ hφhat]
  simp_rw [affine_resolventMode hβ]
  rw [mul_assoc (((2*Real.pi)⁻¹ : ℝ) : ℂ)]
  apply congrArg ((compactTorusCharacter L k a * compactTorusCharacter L l a) * ·)
  apply congrArg ((((2*Real.pi)⁻¹ : ℝ) : ℂ) * ·)
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun _ ↦ by ring

def torusMassOneEndpointMultiplier (L : ℝ) (m : ℂ) (k : Grid 4) : ℂ :=
  (1 + (torusHeatEigenvalue L k : ℂ)) * torusFreeResolventSymbol L m k

omit [Fact (0 < L)] in
theorem torusMassOneEndpointMultiplier_mul_massOne (m : ℂ) (k : Grid 4) :
    torusMassOneEndpointMultiplier L m k * torusFreeResolventSymbol L 1 k =
      torusFreeResolventSymbol L m k := by
  have h : (1 + (torusHeatEigenvalue L k : ℂ)) ≠ 0 := by
    intro h
    have hRe := congrArg Complex.re h
    simp only [Complex.add_re,Complex.one_re,Complex.ofReal_re,Complex.zero_re] at hRe
    linarith [torusHeatEigenvalue_nonneg (L := L) k]
  unfold torusMassOneEndpointMultiplier
  change ((1 + (torusHeatEigenvalue L k : ℂ)) * torusFreeResolventSymbol L m k) *
    (1 + (torusHeatEigenvalue L k : ℂ))⁻¹ = _
  rw [mul_right_comm, mul_inv_cancel₀ h, one_mul]

/-- The two physical Green responses on a Fourier test at mass one.
Each Green kernel is integrated first against the endpoint character. -/
def torusMassOneModeResponse (k l : Grid 4) (a : PAMTorus L) : ℂ :=
  (∫ t in Ioi (0 : ℝ), ∫ x, (torusMassiveHeat L t (x-a) : ℂ) * compactTorusCharacter L k x) *
    (∫ t in Ioi (0 : ℝ), ∫ y, (torusMassiveHeat L t (y-a) : ℂ) * compactTorusCharacter L l y)

theorem torusMassOneModeResponse_eq (k l : Grid 4) (a : PAMTorus L) :
    torusMassOneModeResponse k l a =
      (compactTorusCharacter L k a * compactTorusCharacter L l a) *
        (torusFreeResolventSymbol L 1 k * torusFreeResolventSymbol L 1 l) := by
  have h (i : Grid 4) :
      (∫ t in Ioi (0 : ℝ), ∫ x, (torusMassiveHeat L t (x-a) : ℂ) * compactTorusCharacter L i x) =
        torusFreeResolventSymbol L 1 i * compactTorusCharacter L i a := by
    calc
      _ = ∫ t in Ioi (0 : ℝ), Complex.exp (-((1 + torusHeatEigenvalue L i : ℝ) : ℂ)*t) *
          compactTorusCharacter L i a := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        change (∫ x, (torusMassiveHeat L t (x-a) : ℂ) * compactTorusCharacter L i x) =
          Complex.exp (-((1 + torusHeatEigenvalue L i : ℝ) : ℂ)*t) * compactTorusCharacter L i a
        rw [torusMassiveHeat_mode (show 0 < t from ht) i a,causalDecay,indicator_of_mem ht]
      _ = _ := by
        have hRe : (-((1 + torusHeatEigenvalue L i : ℝ) : ℂ)).re < 0 := by
          simp only [Complex.neg_re,Complex.ofReal_re]
          linarith [torusHeatEigenvalue_nonneg (L := L) i]
        rw [integral_mul_const, integral_exp_mul_complex_Ioi hRe,Complex.ofReal_zero,mul_zero,Complex.exp_zero,
          neg_div_neg_eq,one_div]
        simp only [torusFreeResolventSymbol,torusHeatEigenvalue,Complex.ofReal_add,Complex.ofReal_one]
  rw [torusMassOneModeResponse,h,h]
  ring

def torusMassOneTransformedMode (L β : ℝ) (φ : ℝ → ℂ) (k l : Grid 4) : ℂ :=
  (((2*Real.pi)⁻¹ : ℝ) : ℂ) * ∫ τ : ℝ,
    torusMassOneEndpointMultiplier L (parabolicAffineMass β τ) k *
      torusMassOneEndpointMultiplier L (parabolicAffineMass β τ) l *
        angularFourier (fun t : ℝ ↦ Complex.exp (t : ℂ) * φ t) (-τ)

/-- Time testing the parabolic limit is exactly testing the common
elliptic mass-one response on the transformed test mode. -/
theorem torusHeatModeResponse_eq_commonMassOne {β T : ℝ} (hβ : 0 < β) {φ : ℝ → ℂ}
    (hφT : ∀ t, t ∉ Ioo 0 T → φ t = 0)
    (hφc : Continuous (fun t : ℝ ↦ Complex.exp (t : ℂ) * φ t))
    (hφ : Integrable (fun t : ℝ ↦ Complex.exp (t : ℂ) * φ t))
    (hφhat : Integrable (𝓕 (fun t : ℝ ↦ Complex.exp (t : ℂ) * φ t)))
    (k l : Grid 4) (a : PAMTorus L) :
    torusHeatModeResponse β T φ k l a =
      (β : ℂ)⁻¹ ^ 2 * torusMassOneTransformedMode L β φ k l * torusMassOneModeResponse k l a := by
  rw [torusHeatModeResponse_affineMass hβ hφT hφc hφ hφhat, torusMassOneModeResponse_eq,
    torusMassOneTransformedMode]
  let c := torusFreeResolventSymbol L 1 k * torusFreeResolventSymbol L 1 l
  have h : (∫ τ : ℝ,
      torusFreeResolventSymbol L (parabolicAffineMass β τ) k *
      torusFreeResolventSymbol L (parabolicAffineMass β τ) l *
      angularFourier (fun t : ℝ ↦ Complex.exp (t : ℂ) * φ t) (-τ)) =
    c * ∫ τ : ℝ, torusMassOneEndpointMultiplier L (parabolicAffineMass β τ) k *
      torusMassOneEndpointMultiplier L (parabolicAffineMass β τ) l *
      angularFourier (fun t : ℝ ↦ Complex.exp (t : ℂ) * φ t) (-τ) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact .of_forall fun τ ↦ by
      dsimp [c]
      rw [show (torusFreeResolventSymbol L 1 k * torusFreeResolventSymbol L 1 l) *
        (torusMassOneEndpointMultiplier L (parabolicAffineMass β τ) k *
          torusMassOneEndpointMultiplier L (parabolicAffineMass β τ) l *
          angularFourier (fun t : ℝ ↦ Complex.exp (t : ℂ) * φ t) (-τ)) =
        (torusMassOneEndpointMultiplier L (parabolicAffineMass β τ) k * torusFreeResolventSymbol L 1 k) *
          (torusMassOneEndpointMultiplier L (parabolicAffineMass β τ) l * torusFreeResolventSymbol L 1 l) *
          angularFourier (fun t : ℝ ↦ Complex.exp (t : ℂ) * φ t) (-τ) by ring]
      rw [torusMassOneEndpointMultiplier_mul_massOne,torusMassOneEndpointMultiplier_mul_massOne]
  rw [h]
  dsimp [c]
  ring

set_option maxHeartbeats 450000 in
/-- The spectral identification for twice continuously differentiable
compactly supported time tests. -/
theorem torusHeatModeResponse_eq_commonMassOne_of_compactSupport {β T : ℝ} (hβ : 0 < β) {φ : ℝ → ℂ}
    (hφT : ∀ t, t ∉ Ioo 0 T → φ t = 0) (hφ : ContDiff ℝ 2 φ) (hφs : HasCompactSupport φ)
    (k l : Grid 4) (a : PAMTorus L) :
    torusHeatModeResponse β T φ k l a =
      (β : ℂ)⁻¹ ^ 2 * torusMassOneTransformedMode L β φ k l * torusMassOneModeResponse k l a := by
  have hExp : Continuous (fun t : ℝ ↦ Complex.exp (t : ℂ)) :=
    Complex.continuous_exp.comp Complex.continuous_ofReal
  have hD := hExp.mul hφ.continuous
  have hDcomp := hφs.mul_left (f := fun t : ℝ ↦ Complex.exp (t : ℂ))
  have hA := angularFourier_laplaceTimeCutoff_integrable hφ hφs
  simp_rw [mul_comm (φ _)] at hA
  have heq : (𝓕 (fun t : ℝ ↦ Complex.exp (t : ℂ) * φ t)) =
      fun s : ℝ ↦ angularFourier (fun t : ℝ ↦ Complex.exp (t : ℂ) * φ t) ((2*Real.pi)*s) := by
    funext s
    rw [angularFourier, mul_comm, mul_div_cancel_right₀ _ (mul_ne_zero (by norm_num) Real.pi_ne_zero)]
  have hAF : Integrable (𝓕 (fun t : ℝ ↦ Complex.exp (t : ℂ) * φ t)) := by
    rw [heq]
    exact hA.comp_mul_left' (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  exact torusHeatModeResponse_eq_commonMassOne hβ hφT hD (hD.integrable_of_hasCompactSupport hDcomp) hAF k l a

private theorem apply_integral_real_mul {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (ℓ : ℂ →L[ℝ] ℝ) (w : X → ℝ) (F : X → ℂ)
    (hI : Integrable (fun x ↦ (w x : ℂ) * F x) ν) :
    ℓ (∫ x, (w x : ℂ) * F x ∂ν) = ∫ x, w x * ℓ (F x) ∂ν := by
  rw [← ℓ.integral_comp_comm hI]
  simp only [← Complex.real_smul, map_smul, smul_eq_mul]

private theorem norm_causalDecay_le_one {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    ‖causalDecay r t‖ ≤ 1 := by
  by_cases ht : 0 < t
  · rw [causalDecay, indicator_of_mem (show t ∈ Ioi 0 from ht), Complex.norm_exp]
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      neg_zero, zero_mul, sub_zero]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) ht.le)
  · simp [causalDecay, ht]

private theorem causalDecay_measurable (r : ℝ) : Measurable (causalDecay r) :=
  ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).measurable).indicator
    measurableSet_Ioi

set_option maxHeartbeats 450000 in
private theorem torusMassiveHeat_integrable_bounded_product {t : ℝ} (ht : 0 < t) (a : PAMTorus L)
    (left : Bool) {F : PAMTorus L → ℂ} (hF : Measurable F) {B : ℝ} (hB : ∀ x, ‖F x‖ ≤ B) :
    Integrable (fun x ↦ (torusMassiveHeat L t (if left then a-x else x-a) : ℂ)*F x) := by
  let w (x : PAMTorus L) := torusMassiveHeat L t (if left then a-x else x-a)
  have hwM : Measurable w := by
    let b (x : PAMTorus L) := if left then a-x else x-a
    have hb : Measurable b := by
      cases left
      · exact measurable_id.sub measurable_const
      · exact measurable_const.sub measurable_id
    have hc : Measurable (fun x ↦ compactTorusHeat4 L t (b x)) :=
      (compactTorusHeat4_measurable L t).comp hb
    change Measurable (fun x ↦ Real.exp (-t) * compactTorusHeat4 L t (b x))
    exact hc.const_mul _
  have hwI : Integrable w := by
    have hMass : (∫ x, w x) = Real.exp (-t) := by
      cases left
      · exact torusMassiveHeat_mass_right ht a
      · exact torusMassiveHeat_mass_left ht a
    by_cases h : Integrable w
    · exact h
    · exact (Real.exp_ne_zero _ (hMass.symm.trans (integral_undef h))).elim
  refine (hwI.mul_const B).mono' ((Complex.continuous_ofReal.measurable.comp hwM).mul hF).aestronglyMeasurable ?_
  exact .of_forall fun x ↦ by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (torusMassiveHeat_nonneg _ _ _)]
    exact mul_le_mul_of_nonneg_left (hB x) (torusMassiveHeat_nonneg _ _ _)

private theorem torusHeatModeSpatial_project {β t s : ℝ} (hβ : 0 < β) (hs : s ∈ Ioo (0 : ℝ) t)
    (φ : ℝ → ℂ) (k l : Grid 4) (a : PAMTorus L) (ℓ : ℂ →L[ℝ] ℝ) :
    ℓ (torusHeatModeSpatial β φ k l t s a) =
      testedTorusHeatSpatial β (fun z ↦ ℓ
        (φ z.1 * compactTorusCharacter L k z.2.1 * compactTorusCharacter L l z.2.2)) t s a := by
  let J (x y : PAMTorus L) := φ t * compactTorusCharacter L k x * compactTorusCharacter L l y
  let Y (x : PAMTorus L) := ∫ y, (torusMassiveHeat L (β*s) (a-y) : ℂ) * J x y
  let c := causalDecay (1 + torusHeatEigenvalue L l) (β*s) * compactTorusCharacter L l a
  have hY (x : PAMTorus L) : Y x = (φ t * compactTorusCharacter L k x) * c :=
    torusMassiveHeat_mode_factor (mul_pos hβ hs.1) l a _
  have hYMeas : Measurable Y := by
    rw [funext hY]
    exact ((compactTorusCharacter_measurable L k).const_mul _).mul_const _
  have hYN (x : PAMTorus L) : ‖Y x‖ ≤ ‖φ t‖ * ‖c‖ := by
    rw [hY,norm_mul,norm_mul,compactTorusCharacter_norm,mul_one]
  have hOut : Integrable (fun x ↦ (torusMassiveHeat L (β*(t-s)) (x-a) : ℂ) * Y x) :=
    torusMassiveHeat_integrable_bounded_product (mul_pos hβ (sub_pos.mpr hs.2)) a false hYMeas hYN
  have hIn (x : PAMTorus L) : Integrable (fun y ↦ (torusMassiveHeat L (β*s) (a-y) : ℂ) * J x y) :=
    torusMassiveHeat_integrable_bounded_product (mul_pos hβ hs.1) a true (B := ‖φ t‖)
      ((compactTorusCharacter_measurable L l).const_mul _)
      (fun y ↦ by simp only [J,norm_mul,compactTorusCharacter_norm,mul_one,le_rfl])
  unfold torusHeatModeSpatial testedTorusHeatSpatial testedTorusHeatFirst
  change ℓ (∫ x, (torusMassiveHeat L (β*(t-s)) (x-a) : ℂ) * Y x) =
    ∫ x, torusMassiveHeat L (β*(t-s)) (x-a) * ∫ y, torusMassiveHeat L (β*s) (a-y) * ℓ (J x y)
  rw [apply_integral_real_mul ℓ _ Y hOut]
  apply integral_congr_ae
  exact .of_forall fun x ↦ by
    change (torusMassiveHeat L (β*(t-s)) (x-a) * ℓ (Y x)) =
      torusMassiveHeat L (β*(t-s)) (x-a) * ∫ y, torusMassiveHeat L (β*s) (a-y) * ℓ (J x y)
    exact congrArg (torusMassiveHeat L (β*(t-s)) (x-a) * ·) (apply_integral_real_mul ℓ _ (J x) (hIn x))

private theorem torusHeatModeSpatial_integrableOn {β : ℝ} (hβ : 0 < β) (φ : ℝ → ℂ)
    (k l : Grid 4) (a : PAMTorus L) (t : ℝ) :
    IntegrableOn (fun s ↦ torusHeatModeSpatial β φ k l t s a) (Ioo 0 t) := by
  let e (i : Grid 4) := β * (1 + torusHeatEigenvalue L i)
  let κ := compactTorusCharacter L k a * compactTorusCharacter L l a
  let F (s : ℝ) := κ * (causalDecay (e k) (t-s) * causalDecay (e l) s * φ t)
  have he (i : Grid 4) : 0 ≤ e i := mul_nonneg hβ.le (by linarith [torusHeatEigenvalue_nonneg (L := L) i])
  have hF : Measurable F := (((causalDecay_measurable (e k)).comp (measurable_const.sub measurable_id)).mul
    (causalDecay_measurable (e l))).mul_const (φ t) |>.const_mul κ
  have hI : IntegrableOn F (Ioo 0 t) := memLp_one_iff_integrable.mp <|
    MemLp.of_bound hF.aestronglyMeasurable (‖κ‖ * ‖φ t‖) (.of_forall fun s ↦ by
      simp only [F,norm_mul]
      gcongr
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul (norm_causalDecay_le_one (he k) _) (norm_causalDecay_le_one (he l) _)
          (norm_nonneg _) zero_le_one) (norm_nonneg _)).trans_eq (by simp))
  apply hI.congr
  exact (ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun s hs ↦
    (torusHeatModeSpatial_eq hβ hs φ k l a).symm)

/-- Real and imaginary components of the complex separated test are
the actual real Gaussian heat responses. -/
theorem torusHeatModeResponse_project {β T : ℝ} (hβ : 0 < β) {φ : ℝ → ℂ}
    (hφ : Measurable φ) {B : ℝ} (hB : ∀ t, ‖φ t‖ ≤ B)
    (k l : Grid 4) (a : PAMTorus L) (ℓ : ℂ →L[ℝ] ℝ) :
    ℓ (torusHeatModeResponse β T φ k l a) = testedTorusHeatResponse β T
      (fun z ↦ ℓ (φ z.1 * compactTorusCharacter L k z.2.1 * compactTorusCharacter L l z.2.2)) a := by
  let e (i : Grid 4) := β * (1 + torusHeatEigenvalue L i)
  let κ := compactTorusCharacter L k a * compactTorusCharacter L l a
  have he (i : Grid 4) : 0 < e i := mul_pos hβ (by linarith [torusHeatEigenvalue_nonneg (L := L) i])
  have hi (t : ℝ) :
      (∫ s in Ioo (0 : ℝ) t, torusHeatModeSpatial β φ k l t s a) =
        κ * (laplaceTimeConvolution (causalDecay (e l)) (causalDecay (e k)) t * φ t) := by
    rw [← causalDecay_pair_integral, ← integral_mul_const, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ torusHeatModeSpatial_eq hβ hs φ k l a
  have hC := laplaceTimeConvolution_integrable (causalDecay_integrable (he l)) (causalDecay_integrable (he k))
  have hC' : Integrable (fun t ↦ laplaceTimeConvolution (causalDecay (e l)) (causalDecay (e k)) t * φ t) :=
    (hC.norm.mul_const B).mono' (hC.aestronglyMeasurable.mul hφ.aestronglyMeasurable) (.of_forall fun t ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hB t) (norm_nonneg _))
  have hOuter : IntegrableOn (fun t ↦ ∫ s in Ioo 0 t, torusHeatModeSpatial β φ k l t s a) (Ioo 0 T) := by
    simp_rw [hi]
    exact (hC'.const_mul κ).integrableOn
  rw [torusHeatModeResponse, testedTorusHeatResponse, ← ℓ.integral_comp_comm hOuter]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t _
  change ℓ (∫ s in Ioo (0 : ℝ) t, torusHeatModeSpatial β φ k l t s a) = _
  rw [← ℓ.integral_comp_comm (torusHeatModeSpatial_integrableOn hβ φ k l a t)]
  exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ torusHeatModeSpatial_project hβ hs φ k l a ℓ

private def torusProjectedModeTest (φ : ℝ → ℂ) (k l : Grid 4) (ℓ : ℂ →L[ℝ] ℝ) : TorusKernelTest L :=
  fun z ↦ ℓ (φ z.1 * compactTorusCharacter L k z.2.1 * compactTorusCharacter L l z.2.2)

private theorem torusProjectedModeTest_measurable {φ : ℝ → ℂ} (hφ : Measurable φ)
    (k l : Grid 4) (ℓ : ℂ →L[ℝ] ℝ) : Measurable (torusProjectedModeTest (L := L) φ k l ℓ) :=
  ℓ.continuous.measurable.comp (((hφ.comp measurable_fst).mul ((compactTorusCharacter_measurable L k).comp
    (measurable_fst.comp measurable_snd))).mul ((compactTorusCharacter_measurable L l).comp
      (measurable_snd.comp measurable_snd)))

private theorem torusProjectedModeTest_bound {φ : ℝ → ℂ} {B : ℝ} (hB : ∀ t, ‖φ t‖ ≤ B)
    (k l : Grid 4) (ℓ : ℂ →L[ℝ] ℝ) (z : ℝ × (PAMTorus L × PAMTorus L)) :
    |torusProjectedModeTest φ k l ℓ z| ≤ ‖ℓ‖ * B := by
  rw [← Real.norm_eq_abs]
  refine (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg ℓ))
  simpa only [norm_mul,compactTorusCharacter_norm,mul_one] using hB z.1

/-- The L² test used in the actual white-noise evaluation has the
mass-one representation, for either real component of a complex mode. -/
theorem testedTorusHeatLp_ae_commonMassOneMode {β T B : ℝ} (hβ : 0 < β) (hT : 0 ≤ T)
    (hB₀ : 0 ≤ B) {φ : ℝ → ℂ} (hφT : ∀ t, t ∉ Ioo 0 T → φ t = 0)
    (hφ : ContDiff ℝ 2 φ) (hφs : HasCompactSupport φ) (hB : ∀ t, ‖φ t‖ ≤ B)
    (k l : Grid 4) (ℓ : ℂ →L[ℝ] ℝ) :
    ⇑(testedTorusHeatLp hβ hT (mul_nonneg (norm_nonneg ℓ) hB₀)
      (torusProjectedModeTest_measurable (L := L) hφ.continuous.measurable k l ℓ)
      (torusProjectedModeTest_bound hB k l ℓ)) =ᵐ[volume]
      fun a ↦ ℓ ((β : ℂ)⁻¹ ^ 2 * torusMassOneTransformedMode L β φ k l * torusMassOneModeResponse k l a) := by
  refine (testedTorusHeatLp_coeFn hβ hT (mul_nonneg (norm_nonneg ℓ) hB₀) _ _).trans (.of_forall fun a ↦ ?_)
  unfold torusProjectedModeTest
  rw [← torusHeatModeResponse_project hβ hφ.continuous.measurable hB k l a ℓ,
    torusHeatModeResponse_eq_commonMassOne_of_compactSupport hβ hφT hφ hφs]

end PAM4D
