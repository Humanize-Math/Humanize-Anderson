import FixedMass.ScreeningCorrectionHighDifferences
import PAM4D.PeriodLiftSchur

/-! Uniform finite-difference decay for the actual discrete Fourier correction. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 600000

private def correctionSliceArgument (a : ℝ) (p : Coordinates 4) (i : Fin 4) (z : ℂ) : ℂ :=
  (a : ℂ) + z ^ 2 + ∑ j ∈ Finset.univ.erase i, ((p j : ℝ) : ℂ) ^ 2

private def correctionSlice (a : ℝ) (p : Coordinates 4) (i : Fin 4) (z : ℂ) : ℂ :=
  complexCorrectionProfile (correctionSliceArgument a p i z)

private theorem correctionSliceArgument_eq (a : ℝ) (p : Coordinates 4) (i : Fin 4) (z : ℂ) :
    correctionSliceArgument a p i z =
      shiftedCorrectionArgument a (Function.update p i z.re) (Pi.single i z.im) := by
  classical
  unfold correctionSliceArgument shiftedCorrectionArgument
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [Function.update_self, Pi.single_eq_same, Complex.re_add_im]
  have hSum : (∑ j ∈ Finset.univ.erase i, ((p j : ℝ) : ℂ) ^ 2) =
      ∑ j ∈ Finset.univ.erase i, ((Function.update p i z.re j : ℂ) + ((Pi.single i z.im : Coordinates 4) j : ℂ) * Complex.I) ^ 2 := by
    apply Finset.sum_congr rfl
    intro j hj
    have hji := (Finset.mem_erase.mp hj).1
    simp only [Function.update_of_ne hji, Pi.single_eq_of_ne hji, Complex.ofReal_zero, zero_mul, add_zero]
  rw [← hSum, add_assoc]

private theorem analyticAt_correctionSlice {a : ℝ} (ha : 0 ≤ a) (p : Coordinates 4) (i : Fin 4)
    (z : ℂ) (hz : |z.im| ≤ 1 / 4) : AnalyticAt ℂ (correctionSlice a p i) z := by
  have hy (j : Fin 4) : |(Pi.single i z.im : Coordinates 4) j| ≤ 1 / 4 := by
    by_cases hj : j = i
    · subst j
      simpa only [Pi.single_eq_same] using hz
    · simp [Pi.single_eq_of_ne hj]
  have hOuter : AnalyticAt ℂ complexCorrectionProfile (correctionSliceArgument a p i z) := by
    rw [correctionSliceArgument_eq]
    exact complexCorrectionProfile_analyticAt_shifted ha _ _ hy
  have hInner : AnalyticAt ℂ (correctionSliceArgument a p i) z :=
    (analyticAt_const.add (analyticAt_id.pow 2)).add analyticAt_const
  exact hOuter.comp hInner

private theorem norm_correctionSlice_le {B a : ℝ}
    (hGauss : ∀ p y : Coordinates 4, (∀ j, |y j| ≤ 1 / 4) →
      ‖complexCorrectionProfile (shiftedCorrectionArgument a p y)‖ ≤ B * Real.exp (-(∑ j, p j ^ 2) / 2))
    (p : Coordinates 4) (i : Fin 4) (z : ℂ) (hz : |z.im| ≤ 1 / 4) :
    ‖correctionSlice a p i z‖ ≤ (B * Real.exp (-(∑ j ∈ Finset.univ.erase i, p j ^ 2) / 2)) *
      Real.exp (-z.re ^ 2 / 2) := by
  have hy (j : Fin 4) : |(Pi.single i z.im : Coordinates 4) j| ≤ 1 / 4 := by
    by_cases hj : j = i
    · subst j
      simpa only [Pi.single_eq_same] using hz
    · simp [Pi.single_eq_of_ne hj]
  have hS : ∑ j, Function.update p i z.re j ^ 2 = z.re ^ 2 + ∑ j ∈ Finset.univ.erase i, p j ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl (fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1])
  rw [correctionSlice, correctionSliceArgument_eq]
  refine (hGauss _ _ hy).trans_eq ?_
  rw [hS, mul_assoc, ← Real.exp_add]
  congr 2
  ring

def correctionGridDifference (i : Fin 4) (f : Grid 4 → ℂ) : ℕ → Grid 4 → ℂ
  | 0 => f
  | n + 1 => fun k => correctionGridDifference i f n (k + Pi.single i (1 : ℤ)) - correctionGridDifference i f n k

private theorem correctionGridDifference_eq {m r : ℝ} (hm : 0 < m) (hr : 0 < r)
    (i : Fin 4) (n : ℕ) (k : Grid 4) :
    correctionGridDifference i (fun k => (correctionSymbol (r ^ 2) (massiveFrequency m k) : ℂ)) n k =
      (((r ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) * complexForwardDifference (2 * Real.pi * r)
        (correctionSlice (r ^ 2 * m) (r • periodicFrequency 1 k) i) n
        (((r • periodicFrequency 1 k : Coordinates 4) i : ℝ) : ℂ) := by
  classical
  induction n generalizing k with
  | zero =>
    simp only [correctionGridDifference, complexForwardDifference, correctionSlice, correctionSliceArgument_eq,
      Complex.ofReal_re, Complex.ofReal_im, Function.update_eq_self, Pi.single_zero]
    simpa only [Complex.ofReal_inv] using (scaled_complexCorrectionProfile_eq hm hr k).symm
  | succ n ih =>
    let e : Grid 4 := Pi.single i (1 : ℤ)
    have hCoordinate (j : Fin 4) : (r • periodicFrequency 1 (k + e) : Coordinates 4) j =
        (r • periodicFrequency 1 k : Coordinates 4) j + if j = i then 2 * Real.pi * r else 0 := by
      by_cases hj : j = i
      · subst j
        simp only [periodicFrequency, gridPoint, div_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e,
          Pi.single_eq_same, Int.cast_add, Int.cast_one, if_pos rfl, ite_true]
        ring
      · simp [periodicFrequency, gridPoint, Pi.smul_apply, e, Pi.single_eq_of_ne hj, hj]
    have hSlice : correctionSlice (r ^ 2 * m) (r • periodicFrequency 1 (k + e)) i =
        correctionSlice (r ^ 2 * m) (r • periodicFrequency 1 k) i := by
      funext z
      unfold correctionSlice correctionSliceArgument
      congr 2
      apply Finset.sum_congr rfl
      intro j hj
      rw [hCoordinate j, if_neg (Finset.mem_erase.mp hj).1, add_zero]
    change correctionGridDifference i _ n (k + e) - correctionGridDifference i _ n k = _
    rw [ih (k + e), ih k, hSlice, hCoordinate i, if_pos rfl, Complex.ofReal_add]
    simp only [complexForwardDifference, mul_sub]

theorem exists_norm_correctionGridDifference_le_gaussian {m : ℝ} (hm : 0 < m) (n : ℕ) (hn : n ≤ 16) :
    ∃ B K : ℝ, 0 ≤ B ∧ 0 < K ∧
      ∀ {r : ℝ}, 0 < r → r ≤ 1 → 2 * Real.pi * r ≤ 1 → ∀ i : Fin 4, ∀ k : Grid 4,
      ‖correctionGridDifference i (fun k => (correctionSymbol (r ^ 2) (massiveFrequency m k) : ℂ)) n k‖ ≤
        (B * r ^ n / r ^ 2) * Real.exp (-K * (r ^ 2 * squareSum (periodicFrequency 1 k))) := by
  obtain ⟨D,hD,hStrip⟩ := exists_norm_complexCorrectionProfile_le_gaussian hm.le
  obtain ⟨A,K,hA,hK,hDiff⟩ := exists_norm_complexForwardDifference_le_gaussian n
  let C := min K (1 / 2)
  have hC : 0 < C := lt_min hK (by norm_num)
  refine ⟨D * A * (2 * Real.pi) ^ n, C, by positivity, hC,?_⟩
  intro r hr hr₁ hStep i k
  let a := r ^ 2 * m
  let p : Coordinates 4 := r • periodicFrequency 1 k
  let S := ∑ j ∈ Finset.univ.erase i, p j ^ 2
  have hS₀ : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have haM : a ≤ m := mul_le_of_le_one_left hm.le (pow_le_one₀ hr.le hr₁)
  have hnR : (n : ℝ) / 64 ≤ 1 / 4 := by
    have h : (n : ℝ) ≤ 16 := by exact_mod_cast hn
    linarith
  have hStrip' (z : ℂ) (hz : |z.im| ≤ (0 : ℝ) + (n : ℝ) / 64) : |z.im| ≤ 1 / 4 :=
    (by simpa only [zero_add] using hz : |z.im| ≤ (n : ℝ) / 64).trans hnR
  have hFD := hDiff (f := correctionSlice a p i) (r := 0) (A := D * Real.exp (-S / 2))
    (h := 2 * Real.pi * r) (by positivity) (by positivity) hStep
    (fun z hz => analyticAt_correctionSlice ha p i z (hStrip' z hz))
    (fun z hz => norm_correctionSlice_le (fun p y => hStrip ha haM p y) p i z (hStrip' z hz))
    ((p i : ℝ) : ℂ) (by simp)
  rw [Complex.ofReal_re] at hFD
  have hSum : S + p i ^ 2 = r ^ 2 * squareSum (periodicFrequency 1 k) := by
    calc
      _ = ∑ j, p j ^ 2 := Finset.sum_erase_add _ _ (Finset.mem_univ i)
      _ = _ := by simp only [p, Pi.smul_apply, smul_eq_mul, mul_pow, squareSum, Finset.mul_sum]
  have hExp : Real.exp (-S / 2) * Real.exp (-K * p i ^ 2) ≤
      Real.exp (-C * (r ^ 2 * squareSum (periodicFrequency 1 k))) := by
    rw [← Real.exp_add, Real.exp_le_exp, ← hSum]
    have h₁ := mul_le_mul_of_nonneg_right (min_le_right K (1 / 2)) hS₀
    have h₂ := mul_le_mul_of_nonneg_right (min_le_left K (1 / 2)) (sq_nonneg (p i))
    nlinarith only [h₁,h₂]
  rw [correctionGridDifference_eq hm hr i n k, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg r))]
  change (r ^ 2)⁻¹ * ‖complexForwardDifference (2 * Real.pi * r) (correctionSlice a p i) n (p i : ℂ)‖ ≤ _
  refine (mul_le_mul_of_nonneg_left hFD (inv_nonneg.mpr (sq_nonneg r))).trans ?_
  have hCst : 0 ≤ D * A * (2 * Real.pi) ^ n * r ^ n / r ^ 2 := by positivity
  convert mul_le_mul_of_nonneg_left hExp hCst using 1
  rw [mul_pow, mul_pow, div_eq_mul_inv]
  ring

def correctionDifferenceConstant : ℝ := 11664 * Real.pi

theorem correctionDifferenceConstant_pos : 0 < correctionDifferenceConstant := by
  unfold correctionDifferenceConstant
  positivity

private theorem gaussian_le_inverse_cube {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t / 2) ≤ 343 / (1 + t) ^ 3 := by
  have hExp : 1 ≤ Real.exp (t / 6) := Real.one_le_exp_iff.2 (by positivity)
  have hAdd := Real.add_one_le_exp (t / 6)
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + t)
    (show 1 + t ≤ 7 * Real.exp (t / 6) by linarith only [hExp,hAdd]) 3
  rw [mul_pow, ← Real.exp_nat_mul, show (↑(3 : ℕ) : ℝ) * (t / 6) = t / 2 by norm_num; ring] at h
  apply (le_div_iff₀ (by positivity : 0 < (1 + t) ^ 3)).2
  calc
    _ ≤ Real.exp (-t / 2) * (7 ^ 3 * Real.exp (t / 2)) :=
      mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = _ := by
      rw [mul_left_comm, ← Real.exp_add, show -t / 2 + t / 2 = 0 by ring, Real.exp_zero]
      norm_num

/-- Uniform all-orders bound. The factor `n + 1` is the Cauchy
radius cost and the radial summable envelope is independent of `n`. -/
theorem exists_norm_correctionGridDifference_le_high {m : ℝ} (hm : 0 < m) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {r : ℝ}, 0 < r → r ≤ 1 → 2 * Real.pi * r ≤ 1 →
      ∀ (i : Fin 4) (n : ℕ) (k : Grid 4),
      ‖correctionGridDifference i (fun k => (correctionSymbol (r ^ 2) (massiveFrequency m k) : ℂ)) n k‖ ≤
        (B / r ^ 2) * (correctionDifferenceConstant * (n + 1 : ℝ) * r) ^ n *
          periodLiftDecay 3 (r • periodicFrequency 1 k) := by
  obtain ⟨D,hD,hStrip⟩ := exists_norm_complexCorrectionProfile_le_gaussian hm.le
  refine ⟨343 * D,by positivity,?_⟩
  intro r hr hr₁ hStep i n k
  let a := r ^ 2 * m
  let p : Coordinates 4 := r • periodicFrequency 1 k
  let S := ∑ j ∈ Finset.univ.erase i, p j ^ 2
  let h := 2 * Real.pi * r
  let ρ := (8 * ((n : ℝ) + 1))⁻¹
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have haM : a ≤ m := mul_le_of_le_one_left hm.le (pow_le_one₀ hr.le hr₁)
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hρ₁ : ρ ≤ 1 := by
    dsimp only [ρ]
    exact inv_le_one_of_one_le₀ (by linarith only [Nat.cast_nonneg (α := ℝ) n])
  have hnR : (n : ℝ) * ρ ≤ 1 / 4 := by
    dsimp only [ρ]
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hStrip' (z : ℂ) (hz : |z.im| ≤ (0 : ℝ) + (n : ℝ) * ρ) : |z.im| ≤ 1 / 4 :=
    (by simpa only [zero_add] using hz : |z.im| ≤ (n : ℝ) * ρ).trans hnR
  have hInv (z : ℂ) (hz : |z.im| ≤ 1 / 4) :
      ‖correctionSlice a p i z‖ ≤ (343 * D) / (1 + S + z.re ^ 2) ^ 3 := by
    have h := norm_correctionSlice_le (fun p y => hStrip ha haM p y) p i z hz
    refine h.trans ?_
    rw [mul_assoc, ← Real.exp_add, show -S / 2 + -z.re ^ 2 / 2 = -(S + z.re ^ 2) / 2 by ring]
    have hh := mul_le_mul_of_nonneg_left (gaussian_le_inverse_cube (add_nonneg hS (sq_nonneg z.re))) hD
    simpa only [← mul_div_assoc, mul_comm D (343 : ℝ), add_assoc] using hh
  have hFD := norm_complexForwardDifference_le_inverse_power n 3 hρ hρ₁ hS
    (f := correctionSlice a p i) (r := 0) (A := 343 * D) (h := h)
    (by positivity) (by dsimp only [h]; positivity) hStep
    (fun z hz => analyticAt_correctionSlice ha p i z (hStrip' z hz))
    (fun z hz => hInv z (hStrip' z hz)) ((p i : ℝ) : ℂ) (by simp)
  rw [Complex.ofReal_re] at hFD
  have hBracket : 1 + S + p i ^ 2 = bracketSq p := by
    simp only [bracketSq, add_assoc]
    exact congrArg (1 + ·) (Finset.sum_erase_add _ _ (Finset.mem_univ i))
  have hConstant : (9 : ℝ) ^ 3 / ρ * h = correctionDifferenceConstant * (n + 1 : ℝ) * r := by
    dsimp only [ρ,h,correctionDifferenceConstant]
    rw [div_inv_eq_mul]
    ring
  rw [hBracket,hConstant] at hFD
  rw [correctionGridDifference_eq hm hr i n k, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg r))]
  change (r ^ 2)⁻¹ * ‖complexForwardDifference (2 * Real.pi * r) (correctionSlice a p i) n (p i : ℂ)‖ ≤ _
  refine (mul_le_mul_of_nonneg_left hFD (inv_nonneg.mpr (sq_nonneg r))).trans_eq ?_
  change _ = _ * (bracketSq p)⁻¹ ^ 3
  rw [inv_pow]
  ring

end FixedMass
