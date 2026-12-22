import Critical.TransitArcLegTiltSlice

noncomputable section
namespace Critical.Decay.MatrixLine.Tilt
open FixedMass PAM4D MeasureTheory Modes
open scoped FixedMass ComplexConjugate InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000

variable {G : KineticMatrix}

private theorem scaled_original (hG : matrixCube G (1/8)) {r : ℝ} (hr : 0 < r)
    (i : Fin 4) (k : Grid 4) :
    let p : Coordinates 4 := r • periodicFrequency 1 k
    (((r^2:ℝ)⁻¹:ℝ):ℂ) * slice G (r^2) (base p i) (axis i) (p i:ℂ) =
      (correctionSymbol (r^2) (matrixSymbol G k):ℂ) := by
  intro p
  have he : matrixForm G p = r^2*matrixForm G (periodicFrequency 1 k) := by
    simp only [p,matrixForm,Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hp : 0 < matrixSymbol G k :=
    add_pos_of_pos_of_nonneg zero_lt_one (nonneg hG _)
  have ht := mul_pos (sq_pos_of_pos hr) hp
  rw [slice,arg_real,reset,Function.update_eq_self,he,
    show r^2 + r^2*matrixForm G (periodicFrequency 1 k) = r^2*matrixSymbol G k by
      rw [matrixSymbol]; ring,
    complexCorrectionProfile_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'),
    ← Complex.ofReal_exp,← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_div,
    ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  unfold correctionSymbol
  field_simp [pow_ne_zero 2 hr.ne']

private theorem scaled (hG : matrixCube G (1/8)) {r : ℝ} (hr : 0 < r)
    (i : Fin 4) (k : Grid 4) :
    let p : Coordinates 4 := r • periodicFrequency 1 k
    (((r^2:ℝ)⁻¹:ℝ):ℂ) * shifted G (r^2) (base p i) i (p i:ℂ) =
      (symbol G (r^2) k:ℂ) := by
  intro p
  have he : squareSum (base p i) + p i^2 = r^2*squareSum (periodicFrequency 1 k) := by
    rw [base_square,← sq_update,reset,Function.update_eq_self]
    simp only [p,squareSum,Finset.mul_sum,Pi.smul_apply,smul_eq_mul,mul_pow]
  rw [shifted,← mul_assoc,scaled_original hG hr i k,symbol,Complex.ofReal_mul,
    Complex.ofReal_exp,← he]
  push_cast
  rfl

private theorem grid_eq (hG : matrixCube G (1/8)) {r : ℝ} (hr : 0 < r)
    (i : Fin 4) (n : ℕ) (k : Grid 4) :
    correctionGridDifference i (fun k => (symbol G (r^2) k:ℂ)) n k =
      (((r^2:ℝ)⁻¹:ℝ):ℂ) * complexForwardDifference (2*Real.pi*r)
        (shifted G (r^2) (base (r • periodicFrequency 1 k) i) i) n
        (((r • periodicFrequency 1 k : Coordinates 4) i:ℝ):ℂ) := by
  induction n generalizing k with
  | zero => exact (scaled hG hr i k).symm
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
    have hSlice : base (r • periodicFrequency 1 (k + e)) i =
        base (r • periodicFrequency 1 k) i := by
      ext j
      by_cases hj : j = i
      · subst j
        rw [base,base,Function.update_self,Function.update_self]
      · simp [base,Function.update_of_ne hj,hCoordinate j,hj]
    change correctionGridDifference i _ n (k + e) - correctionGridDifference i _ n k = _
    rw [ih (k + e),ih k,hSlice,hCoordinate i,if_pos rfl,Complex.ofReal_add]
    simp only [complexForwardDifference,mul_sub]

private theorem gaussian_le_inverse_cube {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t / 8) ≤ 15625 / (1 + t) ^ 3 := by
  have hExp : 1 ≤ Real.exp (t / 24) := Real.one_le_exp_iff.2 (by positivity)
  have hAdd := Real.add_one_le_exp (t / 24)
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + t)
    (show 1 + t ≤ 25 * Real.exp (t / 24) by linarith only [hExp,hAdd]) 3
  rw [mul_pow, ← Real.exp_nat_mul, show (↑(3 : ℕ) : ℝ) * (t / 24) = t / 8 by norm_num; ring] at h
  apply (le_div_iff₀ (by positivity : 0 < (1 + t) ^ 3)).2
  calc
    _ ≤ Real.exp (-t / 8) * (25 ^ 3 * Real.exp (t / 8)) :=
      mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = _ := by
      rw [mul_left_comm, ← Real.exp_add, show -t / 8 + t / 8 = 0 by ring, Real.exp_zero]
      norm_num

/-- Uniform all-orders bound. The factor `n + 1` is the Cauchy
radius cost and the radial summable envelope is independent of `n`. -/
theorem grid_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {G : KineticMatrix}, matrixCube G (1/8) → ∀ {r : ℝ}, 0 < r → r ≤ 1 → 2 * Real.pi * r ≤ 1 →
      ∀ (i : Fin 4) (n : ℕ) (k : Grid 4),
      ‖correctionGridDifference i (fun k => (symbol G (r ^ 2) k : ℂ)) n k‖ ≤
        (B / r ^ 2) * (correctionDifferenceConstant * (n + 1 : ℝ) * r) ^ n *
          periodLiftDecay 3 (r • periodicFrequency 1 k) := by
  obtain ⟨D,hD,hStrip⟩ := exists_norm_complexCorrectionProfile_le_gaussian (A := 1) zero_le_one
  refine ⟨15625 * D,by positivity,?_⟩
  intro G hG r hr hr₁ hStep i n k
  let a := r ^ 2
  let p : Coordinates 4 := r • periodicFrequency 1 k
  let S := ∑ j ∈ Finset.univ.erase i, p j ^ 2
  let h := 2 * Real.pi * r
  let ρ := (8 * ((n : ℝ) + 1))⁻¹
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have haM : a ≤ 1 := pow_le_one₀ hr.le hr₁
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hρ₁ : ρ ≤ 1 := by
    dsimp only [ρ]
    exact inv_le_one_of_one_le₀ (by linarith only [Nat.cast_nonneg (α := ℝ) n])
  have hnR : (n : ℝ) * ρ ≤ 1 / 8 := by
    dsimp only [ρ]
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hStrip' (z : ℂ) (hz : |z.im| ≤ (0 : ℝ) + (n : ℝ) * ρ) : |z.im| ≤ 1 / 8 :=
    (by simpa only [zero_add] using hz : |z.im| ≤ (n : ℝ) * ρ).trans hnR
  have hInv (z : ℂ) (hz : |z.im| ≤ 1 / 8) :
      ‖shifted G a (base p i) i z‖ ≤ (15625 * D) / (1 + S + z.re ^ 2) ^ 3 := by
    have h := norm_shifted hG hD (fun p y => hStrip ha haM p y) p i z hz
    refine h.trans ?_
    have hh := mul_le_mul_of_nonneg_left (gaussian_le_inverse_cube (add_nonneg hS (sq_nonneg z.re))) hD
    simpa only [← mul_div_assoc, mul_comm D (15625 : ℝ), add_assoc] using hh
  have hFD := norm_complexForwardDifference_le_inverse_power n 3 hρ hρ₁ hS
    (f := shifted G a (base p i) i) (r := 0) (A := 15625 * D) (h := h)
    (by positivity) (by dsimp only [h]; positivity) hStep
    (fun z hz => shifted_analytic hG ha (base p i) i z (hStrip' z hz))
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
  rw [grid_eq hG hr i n k, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg r))]
  change (r ^ 2)⁻¹ * ‖complexForwardDifference (2 * Real.pi * r) (shifted G a (base p i) i) n (p i : ℂ)‖ ≤ _
  refine (mul_le_mul_of_nonneg_left hFD (inv_nonneg.mpr (sq_nonneg r))).trans_eq ?_
  change _ = _ * (bracketSq p)⁻¹ ^ 3
  rw [inv_pow]
  ring

end Critical.Decay.MatrixLine.Tilt
