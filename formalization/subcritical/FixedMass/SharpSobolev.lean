import FixedMass.RareProfile
import FixedMass.Model
import Mathlib.MeasureTheory.Function.L2Space

/-! The precise sharp Sobolev input cited in v9, §1.2, and its
application to the quadratic form of an actual rare potential. -/

open MeasureTheory PAM4D
open scoped BigOperators ENNReal

namespace FixedMass

def hasWeakGradient4 (u : Coordinates 4 → ℝ) (du : Fin 4 → Coordinates 4 → ℝ) : Prop :=
  ∀ (i : Fin 4) (f : Coordinates 4 → ℝ), ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
    (∫ x, u x * fderiv ℝ f x (Pi.single i 1)) = -(∫ x, du i x * f x)

noncomputable def gradientEnergy4 (du : Fin 4 → Coordinates 4 → ℝ) : ℝ :=
  ∑ i, ∫ x, (du i x) ^ 2

/-- Talenti's sharp inequality, with the normalization of Lebesgue
measure and of the Euclidean gradient used in the paper. -/
def TalentiSharpSobolev4 : Prop :=
  ∀ (u : Coordinates 4 → ℝ) (du : Fin 4 → Coordinates 4 → ℝ),
    MemLp u 2 volume → (∀ i, MemLp (du i) 2 volume) → hasWeakGradient4 u du →
    MemLp u 4 volume ∧
      Real.sqrt sobolevSq * Real.sqrt (∫ x, (u x) ^ 4) ≤ gradientEnergy4 du

theorem memLp_sq_of_memLp_four {X : Type*} [MeasurableSpace X] {μ : Measure X} {u : X → ℝ}
    (hu : MemLp u 4 μ) : MemLp (fun x => (u x)^2) 2 μ := by
  have hu₄ : Integrable (fun x ↦ (u x) ^ 4) μ := by
    have h := hu.integrable_norm_rpow (by norm_num) (by norm_num)
    norm_num only [ENNReal.toReal_ofNat] at h
    rw [show (fun x ↦ ‖u x‖ ^ (4 : ℝ)) = fun x ↦ (u x) ^ 4 by
      funext x
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs,
        ← abs_pow, abs_of_nonneg (by positivity)]] at h
    exact h
  have hM : AEStronglyMeasurable (fun x ↦ u x ^ 2) μ := hu.aestronglyMeasurable.pow 2
  apply (memLp_two_iff_integrable_sq hM).mpr
  simpa only [← pow_mul, show 2 * 2 = 4 by decide] using hu₄

theorem potential_pairing_abs_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {h u : X → ℝ} (hh : MemLp h 2 μ) (hu : MemLp u 4 μ) :
    |∫ x, h x * (u x) ^ 2 ∂μ| ≤
      Real.sqrt (∫ x, (h x) ^ 2 ∂μ) * Real.sqrt (∫ x, (u x) ^ 4 ∂μ) := by
  have hu₂ := memLp_sq_of_memLp_four hu
  have hp : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hHolder := integral_mul_norm_le_Lp_mul_Lq (μ := μ) Real.HolderConjugate.two_two
    (hp ▸ hh) (hp ▸ hu₂)
  have hEq : (fun x ↦ ‖h x * (u x) ^ 2‖) = fun x ↦ ‖h x‖ * ‖(u x) ^ 2‖ :=
    funext fun _ ↦ norm_mul _ _
  have hNormH : (fun x ↦ ‖h x‖ ^ 2) = fun x ↦ (h x) ^ 2 := by funext x; simp [Real.norm_eq_abs]
  have hNormU : (fun x ↦ ‖(u x) ^ 2‖ ^ 2) = fun x ↦ (u x) ^ 4 := by
    funext x
    simp only [Real.norm_eq_abs, sq_abs, ← pow_mul]
  calc
    _ = ‖∫ x, h x * (u x) ^ 2 ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, ‖h x * (u x) ^ 2‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ _ := by
      rw [hEq]
      simp only [Real.rpow_two, hNormH, hNormU] at hHolder
      simpa only [Real.sqrt_eq_rpow] using hHolder

/-- The rare-profile cost and Talenti's inequality give coercivity of
the limiting form on actual weakly differentiable functions. -/
theorem rareProfile_gradient_coercivity
    (hTalenti : TalentiSharpSobolev4) {strength t ν : ℝ}
    (hstrength : 0 < strength) (hcrit : strength < lambdaCritical) (ht : t ≤ 1) (hν : ν ≤ 1)
    {h u : Coordinates 4 → ℝ} {du : Fin 4 → Coordinates 4 → ℝ}
    (hh : MemLp h 2 volume) (hu : MemLp u 2 volume) (hdu : ∀ i, MemLp (du i) 2 volume)
    (hWeak : hasWeakGradient4 u du)
    (hCost : (∫ x, (h x) ^ 2) ≤ 2 * ldBudget strength ν t * varianceFlow strength t)
    {added : ℝ} (hAdded : 0 ≤ added) :
    let κ := 1 - Real.sqrt (1 - ν)
    κ * gradientEnergy4 du + added ≤ gradientEnergy4 du + added - (∫ x, h x * (u x) ^ 2) ∧
      κ * (gradientEnergy4 du + added) ≤ gradientEnergy4 du + added - (∫ x, h x * (u x) ^ 2) := by
  let κ := 1 - Real.sqrt (1 - ν)
  obtain ⟨hu₄, hSob⟩ := hTalenti u du hu hdu hWeak
  have hSq : (Real.sqrt (∫ x, (h x) ^ 2)) ^ 2 = ∫ x, (h x) ^ 2 :=
    Real.sq_sqrt (integral_nonneg (fun _ ↦ sq_nonneg _))
  have hNorm := rareProfile_norm_le hstrength hcrit ht hν (hSq.trans_le hCost)
  have hSmall : Real.sqrt (∫ x, (h x) ^ 2) ≤ (1 - κ) * Real.sqrt sobolevSq := by
    simpa [κ] using hNorm
  exact profile_form_coercivity (sub_le_self _ (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _) hAdded
    hSmall (potential_pairing_abs_le hh hu₄) hSob

end FixedMass
