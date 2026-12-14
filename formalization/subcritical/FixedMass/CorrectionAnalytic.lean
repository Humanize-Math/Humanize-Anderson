import FixedMass.ScaleResolvent
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.RemovableSingularity

/-! Pole exclusion for the symbol of the screening correction in §2.1. -/

open Filter Set
open scoped BigOperators Topology

noncomputable section
namespace FixedMass

def shiftedCorrectionArgument (a : ℝ) (p y : Fin 4 → ℝ) : ℂ :=
  (a : ℂ) + ∑ j : Fin 4, ((p j : ℂ) + (y j : ℂ) * Complex.I) ^ 2

theorem shiftedCorrectionArgument_re (a : ℝ) (p y : Fin 4 → ℝ) :
    (shiftedCorrectionArgument a p y).re = a + ∑ j, (p j ^ 2 - y j ^ 2) := by
  rw [shiftedCorrectionArgument, Complex.add_re, Complex.ofReal_re]
  change a + Complex.reCLM (∑ j : Fin 4, ((p j : ℂ) + (y j : ℂ) * Complex.I) ^ 2) = _
  rw [map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  change (((p j : ℂ) + (y j : ℂ) * Complex.I) ^ 2).re = _
  simp [pow_two, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.I_re, Complex.I_im]

theorem shiftedCorrectionArgument_im (a : ℝ) (p y : Fin 4 → ℝ) :
    (shiftedCorrectionArgument a p y).im = ∑ j, 2 * p j * y j := by
  rw [shiftedCorrectionArgument, Complex.add_im, Complex.ofReal_im, zero_add]
  change Complex.imCLM (∑ j : Fin 4, ((p j : ℂ) + (y j : ℂ) * Complex.I) ^ 2) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (((p j : ℂ) + (y j : ℂ) * Complex.I) ^ 2).im = _
  simp only [pow_two, Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem abs_shiftedCorrectionArgument_im_le {a : ℝ} (ha : 0 ≤ a) (p y : Fin 4 → ℝ)
    (hRe : (shiftedCorrectionArgument a p y).re = 0) :
    |(shiftedCorrectionArgument a p y).im| ≤ 2 * ∑ j, y j ^ 2 := by
  rw [shiftedCorrectionArgument_re, Finset.sum_sub_distrib] at hRe
  rw [shiftedCorrectionArgument_im]
  calc
    _ ≤ ∑ j, |2 * p j * y j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (p j ^ 2 + y j ^ 2) := Finset.sum_le_sum (fun j _ ↦ by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith only [sq_nonneg (|p j| - |y j|), sq_abs (p j), sq_abs (y j)])
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      linarith only [hRe, ha]

theorem exp_shiftedCorrectionArgument_eq_one_iff {a : ℝ} (ha : 0 ≤ a) (p y : Fin 4 → ℝ)
    (hy : ∑ j, y j ^ 2 < Real.pi) :
    Complex.exp (shiftedCorrectionArgument a p y) = 1 ↔ shiftedCorrectionArgument a p y = 0 := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
    have hRe : (shiftedCorrectionArgument a p y).re = 0 := by
      rw [hn]
      simp [Complex.mul_re, Complex.mul_im]
    have hIm : (shiftedCorrectionArgument a p y).im = (n : ℝ) * (2 * Real.pi) := by
      rw [hn]
      simp [Complex.mul_re, Complex.mul_im]
    have h := abs_shiftedCorrectionArgument_im_le ha p y hRe
    rw [hIm, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h
    have hn' : |(n : ℝ)| < 1 := by
      apply (mul_lt_mul_right (by positivity : 0 < 2 * Real.pi)).mp
      linarith only [h, hy]
    have hInt : |n| < 1 := by exact_mod_cast hn'
    have hZero : n = 0 := abs_eq_zero.mp (le_antisymm (Int.lt_add_one_iff.mp (by simpa using hInt)) (abs_nonneg _))
    rw [hn, hZero, Int.cast_zero, zero_mul]
  · rintro h
    rw [h, Complex.exp_zero]

theorem exp_shiftedCorrectionArgument_ne_one_on_strip {a : ℝ} (ha : 0 ≤ a) (p y : Fin 4 → ℝ)
    (hy : ∀ j, |y j| ≤ 1 / 4) (hz : shiftedCorrectionArgument a p y ≠ 0) :
    Complex.exp (shiftedCorrectionArgument a p y) ≠ 1 := by
  have h : ∑ j, y j ^ 2 < Real.pi := by
    calc
      _ ≤ ∑ _j : Fin 4, (1 / 4 : ℝ) ^ 2 := Finset.sum_le_sum (fun j _ ↦ by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hy j) 2)
      _ < _ := by
        norm_num
        linarith [Real.one_le_pi_div_two]
  exact fun hOne ↦ hz ((exp_shiftedCorrectionArgument_eq_one_iff ha p y h).mp hOne)

def complexCorrectionProfile (z : ℂ) : ℂ := (dslope Complex.exp 0 z)⁻¹

@[simp] theorem complexCorrectionProfile_zero : complexCorrectionProfile 0 = 1 := by
  rw [complexCorrectionProfile, dslope_same, (Complex.hasDerivAt_exp 0).deriv, Complex.exp_zero, inv_one]

theorem complexCorrectionProfile_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    complexCorrectionProfile z = z / (Complex.exp z - 1) := by
  rw [complexCorrectionProfile, dslope_of_ne _ hz]
  simp [slope, div_eq_mul_inv, mul_comm, vsub_eq_sub]

theorem complexCorrectionProfile_analyticAt {z : ℂ}
    (hz : z = 0 ∨ Complex.exp z ≠ 1) : AnalyticAt ℂ complexCorrectionProfile z := by
  have hD : Differentiable ℂ (dslope Complex.exp 0) := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope univ_mem).mpr Complex.differentiable_exp.differentiableOn
  have hNZ : dslope Complex.exp 0 z ≠ 0 := by
    rcases hz with rfl | hz
    · rw [dslope_same, (Complex.hasDerivAt_exp 0).deriv, Complex.exp_zero]
      exact one_ne_zero
    · have h0 : z ≠ 0 := fun h ↦ hz (by rw [h, Complex.exp_zero])
      rw [dslope_of_ne _ h0]
      simpa only [slope, vsub_eq_sub, sub_zero, smul_eq_mul, Complex.exp_zero] using
        mul_ne_zero (inv_ne_zero h0) (sub_ne_zero.mpr hz)
  exact ((Complex.analyticAt_iff_eventually_differentiableAt).mpr
    (Eventually.of_forall fun x ↦ hD x)).inv hNZ

theorem complexCorrectionProfile_analyticAt_shifted {a : ℝ} (ha : 0 ≤ a) (p y : Fin 4 → ℝ)
    (hy : ∀ j, |y j| ≤ 1 / 4) : AnalyticAt ℂ complexCorrectionProfile (shiftedCorrectionArgument a p y) := by
  by_cases hz : shiftedCorrectionArgument a p y = 0
  · exact complexCorrectionProfile_analyticAt (Or.inl hz)
  · exact complexCorrectionProfile_analyticAt (Or.inr (exp_shiftedCorrectionArgument_ne_one_on_strip ha p y hy hz))

theorem norm_complexCorrectionProfile_le_of_re_ge_one {z : ℂ} (hz : 1 ≤ z.re) :
    ‖complexCorrectionProfile z‖ ≤ 2 * ‖z‖ * Real.exp (-z.re) := by
  have hz0 : z ≠ 0 := by intro h; rw [h, Complex.zero_re] at hz; linarith
  have hExp : 2 ≤ Real.exp z.re := by
    calc
      _ ≤ z.re + 1 := by linarith
      _ ≤ _ := Real.add_one_le_exp _
  have hGap : Real.exp z.re / 2 ≤ ‖Complex.exp z - 1‖ := by
    have h := norm_sub_norm_le (Complex.exp z) (1 : ℂ)
    rw [Complex.norm_exp, norm_one] at h
    linarith only [h, hExp]
  rw [complexCorrectionProfile_of_ne_zero hz0, norm_div]
  calc
    _ ≤ ‖z‖ / (Real.exp z.re / 2) := div_le_div_of_nonneg_left
      (norm_nonneg _) (by positivity) hGap
    _ = _ := by
      rw [Real.exp_neg, div_div_eq_mul_div, div_eq_mul_inv]
      ring

theorem norm_shiftedCorrectionArgument_le {a : ℝ} (ha : 0 ≤ a) (p y : Fin 4 → ℝ) :
    ‖shiftedCorrectionArgument a p y‖ ≤ a + ∑ j, (p j ^ 2 + y j ^ 2) := by
  unfold shiftedCorrectionArgument
  apply (norm_add_le _ _).trans
  rw [Complex.norm_real, Real.norm_of_nonneg ha]
  refine add_le_add_left ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ ↦ ?_))) _
  rw [norm_pow, Complex.sq_norm]
  simp [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, pow_two]

theorem norm_complexCorrectionProfile_largeMomentum {a A : ℝ} (ha : 0 ≤ a) (haA : a ≤ A)
    (p y : Fin 4 → ℝ) (hy : ∀ j, |y j| ≤ 1 / 4) (hp : 5 / 4 ≤ ∑ j, p j ^ 2) :
    ‖complexCorrectionProfile (shiftedCorrectionArgument a p y)‖ ≤
      2 * (A + (∑ j, p j ^ 2) + 1 / 4) * Real.exp (1 / 4) * Real.exp (-(∑ j, p j ^ 2)) := by
  let z := shiftedCorrectionArgument a p y
  let S := ∑ j, p j ^ 2
  have hY : (∑ j, y j ^ 2) ≤ 1 / 4 := by
    calc
      _ ≤ ∑ _j : Fin 4, (1 / 4 : ℝ) ^ 2 := Finset.sum_le_sum (fun j _ ↦ by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hy j) 2)
      _ = _ := by norm_num
  have hRe : S - 1 / 4 ≤ z.re := by
    change S - 1 / 4 ≤ (shiftedCorrectionArgument a p y).re
    rw [shiftedCorrectionArgument_re, Finset.sum_sub_distrib]
    change S - 1 / 4 ≤ a + (S - ∑ j, y j ^ 2)
    linarith only [ha, hY]
  have hRe1 : 1 ≤ z.re := by linarith only [hRe, show 5 / 4 ≤ S from hp]
  have hZ : ‖z‖ ≤ A + S + 1 / 4 := by
    refine (norm_shiftedCorrectionArgument_le ha p y).trans ?_
    rw [Finset.sum_add_distrib]
    change a + (S + ∑ j, y j ^ 2) ≤ A + S + 1 / 4
    linarith only [haA, hY]
  calc
    _ ≤ 2 * ‖z‖ * Real.exp (-z.re) := norm_complexCorrectionProfile_le_of_re_ge_one hRe1
    _ ≤ 2 * (A + S + 1 / 4) * Real.exp (1 / 4 - S) := mul_le_mul
      (mul_le_mul_of_nonneg_left hZ (by norm_num)) (Real.exp_le_exp.mpr (by linarith only [hRe]))
      (Real.exp_pos _).le (mul_nonneg (by norm_num) ((norm_nonneg _).trans hZ))
    _ = _ := by rw [sub_eq_add_neg, Real.exp_add, mul_assoc (2 * _)]

end FixedMass
