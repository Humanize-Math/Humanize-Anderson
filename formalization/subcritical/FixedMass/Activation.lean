import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! The activation probability of v9, §§2.1 and 10.2. The cutoff is the
standard flat exponential transition applied in the decreasing direction. -/

open Filter Set
open scoped Topology

noncomputable section
namespace FixedMass

def activationProfile (z : ℝ) : ℝ := Real.smoothTransition (1 - z)

def activationProbability (δ e : ℝ) : ℝ := activationProfile ((e - 4 * δ) / δ)

theorem activationProfile_contDiff {n : ℕ∞} : ContDiff ℝ n activationProfile :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem activationProbability_continuous (δ : ℝ) : Continuous (activationProbability δ) :=
  (activationProfile_contDiff (n := 0)).continuous.comp
    ((continuous_id.sub continuous_const).div_const δ)

theorem activationProfile_nonneg (z : ℝ) : 0 ≤ activationProfile z :=
  Real.smoothTransition.nonneg _

theorem activationProfile_le_one (z : ℝ) : activationProfile z ≤ 1 :=
  Real.smoothTransition.le_one _

theorem activationProfile_eq_one {z : ℝ} (hz : z ≤ 0) : activationProfile z = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem activationProfile_eq_zero {z : ℝ} (hz : 1 ≤ z) : activationProfile z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem activationProbability_eq_one {δ e : ℝ} (hδ : 0 < δ) (he : e ≤ 4 * δ) :
    activationProbability δ e = 1 :=
  activationProfile_eq_one (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) hδ.le)

theorem activationProbability_eq_zero {δ e : ℝ} (hδ : 0 < δ) (he : 5 * δ ≤ e) :
    activationProbability δ e = 0 :=
  activationProfile_eq_zero ((le_div_iff₀ hδ).mpr (by linarith))

theorem activationProfile_interior {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    activationProfile z =
      Real.exp (-(1 - z)⁻¹) / (Real.exp (-(1 - z)⁻¹) + Real.exp (-z⁻¹)) := by
  have h₁ : 0 < 1 - z := sub_pos.mpr hz.2
  simp [activationProfile, Real.smoothTransition, expNegInvGlue,
    h₁.not_le, hz.1.not_le, div_eq_mul_inv]

private theorem activationProfile_hasDerivAt {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt activationProfile
      (-(activationProfile z * (1 - activationProfile z)) * (z⁻¹ ^ 2 + (1 - z)⁻¹ ^ 2)) z := by
  have hz₁ : 0 < 1 - z := sub_pos.mpr hz.2
  have hA := ((((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z)).inv hz₁.ne').neg).exp
  have hB := ((((hasDerivAt_id z).inv hz.1.ne').neg).exp)
  let a := Real.exp (-(1 - z)⁻¹)
  let b := Real.exp (-z⁻¹)
  have hdenom : a + b ≠ 0 :=
    (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
  have hA' : HasDerivAt (fun x : ℝ ↦ Real.exp (-(1 - x)⁻¹))
      (-(a * (1 - z)⁻¹ ^ 2)) z := by
    convert hA using 1
    simp [a, ← inv_pow, div_eq_mul_inv]
  have hB' : HasDerivAt (fun x : ℝ ↦ Real.exp (-x⁻¹)) (b * z⁻¹ ^ 2) z := by
    convert hB using 1
    simp [b, ← inv_pow, div_eq_mul_inv]
  have hQ := hA'.div (hA'.add hB') hdenom
  have hEvent : (fun t ↦ Real.exp (-(1 - t)⁻¹) /
      (Real.exp (-(1 - t)⁻¹) + Real.exp (-t⁻¹))) =ᶠ[𝓝 z] activationProfile := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht
    exact (activationProfile_interior ht).symm
  convert hQ.congr_of_eventuallyEq hEvent.symm using 1
  rw [activationProfile_interior hz]
  change -(a / (a + b) * (1 - a / (a + b))) * (z⁻¹ ^ 2 + (1 - z)⁻¹ ^ 2) =
    (-(a * (1 - z)⁻¹ ^ 2) * (a + b) -
      a * (-(a * (1 - z)⁻¹ ^ 2) + b * z⁻¹ ^ 2)) / (a + b) ^ 2
  generalize (1 - z)⁻¹ = u
  generalize z⁻¹ = v
  field_simp [hdenom]
  ring

theorem activationProfile_deriv_abs {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    |deriv activationProfile z| =
      activationProfile z * (1 - activationProfile z) * (z⁻¹ ^ 2 + (1 - z)⁻¹ ^ 2) := by
  rw [(activationProfile_hasDerivAt hz).deriv, neg_mul, abs_neg, abs_of_nonneg]
  exact mul_nonneg (mul_nonneg (activationProfile_nonneg z)
    (sub_nonneg.mpr (activationProfile_le_one z))) (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem activationProfile_deriv_middle {z η : ℝ} (hη : 0 < η) (hz₀ : η ≤ z)
    (hz₁ : z ≤ 1 - η) :
    |deriv activationProfile z| ≤
      (2 * η⁻¹ ^ 2) * (activationProfile z * (1 - activationProfile z)) := by
  have hz : z ∈ Ioo (0 : ℝ) 1 := ⟨hη.trans_le hz₀, by linarith⟩
  rw [activationProfile_deriv_abs hz, mul_comm (2 * η⁻¹ ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (activationProfile_nonneg z)
    (sub_nonneg.mpr (activationProfile_le_one z)))
  have h₁ := pow_le_pow_left₀ (inv_nonneg.mpr hz.1.le) (inv_anti₀ hη hz₀) 2
  have h₂ := pow_le_pow_left₀ (inv_nonneg.mpr (sub_nonneg.mpr hz.2.le))
    (inv_anti₀ hη (show η ≤ 1 - z by linarith)) 2
  linarith

/-- Infima of Rayleigh quotients on the same nonempty class of unit
tests are Lipschitz under a uniform perturbation of the quadratic form. -/
theorem rayleighInf_sub_le {S : Type*} [Nonempty S] (p q : S → ℝ)
    (hp : BddBelow (range p)) (hq : BddBelow (range q)) {B : ℝ}
    (hB : ∀ u, |p u - q u| ≤ B) :
    |sInf (range p) - sInf (range q)| ≤ B := by
  rw [abs_le]
  constructor
  · have hLower : sInf (range q) - B ≤ sInf (range p) := by
      apply le_csInf (range_nonempty p)
      rintro _ ⟨u, rfl⟩
      linarith [csInf_le hq (mem_range_self u), (abs_le.mp (hB u)).1]
    linarith
  · have hLower : sInf (range p) - B ≤ sInf (range q) := by
      apply le_csInf (range_nonempty q)
      rintro _ ⟨u, rfl⟩
      linarith [csInf_le hp (mem_range_self u), (abs_le.mp (hB u)).2]
    linarith

end FixedMass
