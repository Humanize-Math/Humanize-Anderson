import Critical.JointOffGaussianLine

/-! The coordinate forward-difference estimate for the residual
Gaussian. We follow Decay.MatrixLine.grid_bound with the entire
exponential in place of the screening correction function. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Gaussian
open FixedMass PAM4D MeasureTheory Modes Decay.MatrixLine
open scoped FixedMass ComplexConjugate InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

variable {G : KineticMatrix}

private theorem grid_eq (G : KineticMatrix) (r : ℝ)
    (i : Fin 4) (n : ℕ) (k : Grid 4) :
    correctionGridDifference i (profile G r) n k =
      complexForwardDifference (2*Real.pi*r)
        (arc G (r^2) (r • periodicFrequency 1 k) i) n
        (((r • periodicFrequency 1 k : Coordinates 4) i:ℝ):ℂ) := by
  induction n generalizing k with
  | zero => exact (scaled G r i k).symm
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
    have hArc : arc G (r^2) (r • periodicFrequency 1 (k + e)) i =
        arc G (r^2) (r • periodicFrequency 1 k) i := by
      have hsum : (∑ j ∈ Finset.univ.erase i, ((r • periodicFrequency 1 (k+e) : Coordinates 4) j)^2) =
          ∑ j ∈ Finset.univ.erase i, ((r • periodicFrequency 1 k : Coordinates 4) j)^2 := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hCoordinate j,if_neg (Finset.mem_erase.mp hj).1,add_zero]
      unfold arc
      rw [hSlice,hsum]
    change correctionGridDifference i _ n (k + e) - correctionGridDifference i _ n k = _
    rw [ih (k + e),ih k,hArc,hCoordinate i,if_pos rfl,Complex.ofReal_add]
    rfl

private theorem gaussian_le_inverse_cube {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t / 4) ≤ 2197 / (1 + t) ^ 3 := by
  have hExp : 1 ≤ Real.exp (t / 12) := Real.one_le_exp_iff.2 (by positivity)
  have hAdd := Real.add_one_le_exp (t / 12)
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + t)
    (show 1 + t ≤ 13 * Real.exp (t / 12) by linarith only [hExp,hAdd]) 3
  rw [mul_pow, ← Real.exp_nat_mul, show (↑(3 : ℕ) : ℝ) * (t / 12) = t / 4 by norm_num; ring] at h
  apply (le_div_iff₀ (by positivity : 0 < (1 + t) ^ 3)).2
  calc
    _ ≤ Real.exp (-t / 4) * (13 ^ 3 * Real.exp (t / 4)) :=
      mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = _ := by
      rw [mul_left_comm, ← Real.exp_add, show -t / 4 + t / 4 = 0 by ring, Real.exp_zero]
      norm_num

/-- Uniform all-orders bound. The factor `n + 1` is the Cauchy
radius cost and the radial summable envelope is independent of `n`. -/
theorem grid_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {G : KineticMatrix}, matrixCube G (1/8) → ∀ {r : ℝ}, 0 < r → r ≤ 1 → 2 * Real.pi * r ≤ 1 →
      ∀ (i : Fin 4) (n : ℕ) (k : Grid 4),
      ‖correctionGridDifference i (profile G r) n k‖ ≤
        B * (correctionDifferenceConstant * (n + 1 : ℝ) * r) ^ n *
          periodLiftDecay 3 (r • periodicFrequency 1 k) := by
  let D := Real.exp 1
  have hD : 0 ≤ D := (Real.exp_pos 1).le
  refine ⟨2197 * D,by positivity,?_⟩
  intro G hG r hr _ hStep i n k
  let a := r ^ 2
  let p : Coordinates 4 := r • periodicFrequency 1 k
  let S := ∑ j ∈ Finset.univ.erase i, p j ^ 2
  let h := 2 * Real.pi * r
  let ρ := (8 * ((n : ℝ) + 1))⁻¹
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ha : 0 ≤ a := by dsimp only [a]; positivity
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
      ‖arc G a p i z‖ ≤ (2197 * D) / (1 + S + z.re ^ 2) ^ 3 := by
    have h := norm_arc hG ha p i z hz
    rw [sq_update] at h
    refine h.trans ?_
    have hh := mul_le_mul_of_nonneg_left (gaussian_le_inverse_cube (add_nonneg hS (sq_nonneg z.re))) hD
    simpa only [← mul_div_assoc, mul_comm D (2197 : ℝ), add_assoc] using hh
  have hFD := norm_complexForwardDifference_le_inverse_power n 3 hρ hρ₁ hS
    (f := arc G a p i) (r := 0) (A := 2197 * D) (h := h)
    (by positivity) (by dsimp only [h]; positivity) hStep
    (fun z _ => entire G a p i z)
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
  rw [grid_eq G r i n k]
  refine hFD.trans_eq ?_
  change _ = _ * (bracketSq p)⁻¹ ^ 3
  rw [inv_pow]
  ring

end Critical.Shield.Alarm.OffBall.Gaussian
