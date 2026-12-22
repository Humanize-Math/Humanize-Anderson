import PAM4D.PhysicalNoiseOperatorVariance
import PAM4D.PhysicalMollifierL1
import PAM4D.TorusSectorResolvent

/-! Uniform variance of the actual first stochastic resolvent coefficient. -/

open Filter Function MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace

noncomputable section

namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local notation "R" => PhysicalTorusOperator L

theorem torusSectorResolvent_sandwich_mode (m : ℂ) {b : ℝ} (hb : 0 < b)
    (h : ∀ k : Grid 4, b ≤ ‖m + (squareSum (periodicFrequency L k) : ℂ)‖)
    (X : R) (k l : Grid 4) :
    torusOperatorKernelCoeff (torusSectorResolvent m hb h * X * torusSectorResolvent m hb h) k l =
      (torusFreeResolventSymbol L m k * torusFreeResolventSymbol L m l) * torusOperatorKernelCoeff X k l := by
  let G := torusSectorResolvent m hb h
  let e := torusOperatorFourierBasis L
  have hr (Z : R) : e.repr (Z (torusOperatorMode L l)) k = torusOperatorKernelCoeff Z k l := by
    rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply]
    rfl
  rw [← hr, ← hr]
  change e.repr (G (X (G (torusOperatorMode L l)))) k = _
  rw [show G (torusOperatorMode L l) = torusFreeResolventSymbol L m l • torusOperatorMode L l from
      torusSectorResolvent_mode m hb h l,map_smul,map_smul]
  change (torusOperatorFourierBasis L).repr (torusFreeResolventSymbol L m l •
    torusSectorResolvent m hb h (X (torusOperatorMode L l))) k = _
  rw [map_smul,lp.coeFn_smul, Pi.smul_apply,smul_eq_mul,torusSectorResolvent_repr]
  ring

set_option maxHeartbeats 650000 in
/-- The first stochastic resolvent coefficient at any angular sector
mass has an L⁻⁴ mode variance bound uniform in the mollification scale. -/
theorem torusPhysicalLinearResolvent_mode_secondMoment_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε R₀ B₀ : ℝ} (hL : 1 ≤ L) (hε : 0 < ε) (hR : 0 ≤ R₀)
    (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Measurable φ) (hφI : Integrable φ) (hφB : ∀ x, |φ x| ≤ B₀)
    (hφS : ∀ x, R₀ < ‖x‖ → φ x = 0)
    (ξ : T → Ω → ℝ) (hξ : Measurable (uncurry ξ))
    (hV : ∀ x, ξ x =ᵐ[P] W.evaluate (mollifierNoiseTest
      (torusRealMollifier_measurable hL (mul_nonneg hε.le hR)
        (realMollifierDilation4_measurable ε hφ) (realMollifierDilation4_support hε hφS))
      (torusRealMollifier_abs_le hL (mul_nonneg hε.le hR)
        (realMollifierDilation4_support hε hφS) (realMollifierDilation4_abs_bound hε hφB)) x))
    {B : Ω → ℝ} (hB : MemLp B 2 P) (hξB : ∀ x ω, |ξ x ω| ≤ B ω)
    (A : Ω → C(T,ℂ)) (hA : ∀ ω x, A ω x = (ξ x ω : ℂ))
    (m : ℂ) {b : ℝ} (hb : 0 < b)
    (h : ∀ k : Grid 4, b ≤ ‖m + (squareSum (periodicFrequency L k) : ℂ)‖)
    (k l : Grid 4) :
    let G := torusSectorResolvent m hb h
    (∫ ω, ‖torusOperatorKernelCoeff (G * torusMultiplication (A ω) * G) k l‖ ^ 2 ∂P) ≤
      2 * (∫ x, |φ x|) ^ 2 * b⁻¹ ^ (4 : ℕ) * L⁻¹ ^ (4 : ℕ) := by
  intro G
  let f := torusRealMollifier L (realMollifierDilation4 ε φ)
  let d := torusFreeResolventSymbol L m k * torusFreeResolventSymbol L m l
  have hD (j : Grid 4) : ‖torusFreeResolventSymbol L m j‖ ≤ b⁻¹ := by
    rw [torusFreeResolventSymbol,norm_inv]
    exact inv_anti₀ hb (h j)
  have hDel : ‖d‖ ^ 2 ≤ b⁻¹ ^ (4 : ℕ) := by
    unfold d
    rw [norm_mul, show b⁻¹ ^ (4 : ℕ) = (b⁻¹ * b⁻¹) ^ 2 by ring]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul (hD k) (hD l) (norm_nonneg _) (inv_nonneg.mpr hb.le)) _
  have hF := torusMollifiedNoiseMultiplication_mode_secondMoment_le W
    (torusRealMollifier_measurable hL (mul_nonneg hε.le hR)
      (realMollifierDilation4_measurable ε hφ) (realMollifierDilation4_support hε hφS))
    (torusRealMollifier_abs_le hL (mul_nonneg hε.le hR)
      (realMollifierDilation4_support hε hφS) (realMollifierDilation4_abs_bound hε hφB))
    ξ hξ hV hB hξB A hA k l
  have hf : (∫ x, |f x|) ≤ ∫ x, |φ x| :=
    torusRealMollifier_dilation_integral_abs_le hL hε hR hφ hφI hφB hφS
  have hFs : (∫ x, |f x|) ^ 2 ≤ (∫ x, |φ x|) ^ 2 :=
    pow_le_pow_left₀ (integral_nonneg fun _ ↦ abs_nonneg _) hf _
  have hMode (ω : Ω) : torusOperatorKernelCoeff (G * torusMultiplication (A ω) * G) k l =
      d * torusOperatorKernelCoeff (torusMultiplication (A ω)) k l :=
    torusSectorResolvent_sandwich_mode m hb h _ k l
  simp_rw [hMode,norm_mul,mul_pow,integral_const_mul]
  have hF₀ : 0 ≤ (∫ ω, ‖torusOperatorKernelCoeff (torusMultiplication (A ω)) k l‖ ^ 2 ∂P) :=
    integral_nonneg fun ω ↦ sq_nonneg _
  have hF' : (∫ ω, ‖torusOperatorKernelCoeff (torusMultiplication (A ω)) k l‖ ^ 2 ∂P) ≤
      2 * (∫ x, |φ x|) ^ 2 * L⁻¹ ^ (4 : ℕ) :=
    hF.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFs (by norm_num)) (by positivity))
  exact (mul_le_mul hDel hF' hF₀ (by positivity)).trans_eq (by ring)

end PAM4D
