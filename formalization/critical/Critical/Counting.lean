import Critical.Fourier

/-!
Fixed-cutoff spectral counting in dimension four. The bounded potential
controls the free generator on a normalized eigenfunction. At least half
its energy is then in a Fourier box of cardinality O((1+|t|)²).
-/
noncomputable section
open PAM4D FixedMass MeasureTheory
open scoped ENNReal InnerProductSpace FixedMass
namespace Critical.Elliptic
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private def box (R : ℝ) : Finset (Grid 4) :=
  Fintype.piFinset fun _ : Fin 4 =>
    Finset.Icc (-⌈Real.sqrt (2*R)⌉ : ℤ) ⌈Real.sqrt (2*R)⌉

private theorem box_mem {R : ℝ} (k : Grid 4) (hk : frequency k ≤ 2*R) :
    k ∈ box R := by
  apply Fintype.mem_piFinset.mpr
  intro i
  have hi : (gridPoint (2*Real.pi/1) k i)^2 ≤ frequency k :=
    Finset.single_le_sum (f := fun b => (gridPoint (2*Real.pi/1) k b)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  have hpi : 1 ≤ 2*Real.pi/1 := by linarith only [Real.one_le_pi_div_two]
  have h : |(k i : ℝ)| ≤ Real.sqrt (2*R) := by
    apply Real.le_sqrt_of_sq_le
    refine le_trans ?_ (hi.trans hk)
    rw [← sq_abs (gridPoint _ _ _), gridPoint, abs_mul,
      abs_of_pos (zero_lt_one.trans_le hpi)]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_mul_of_one_le_left (abs_nonneg _) hpi) 2
  have hb := abs_le.mp (h.trans (Int.le_ceil _))
  rw [Finset.mem_Icc]
  exact_mod_cast hb

private theorem box_card {R : ℝ} (hR : 1 ≤ R) :
    ((box R).card : ℝ) ≤ 2500 * R^2 := by
  let d := Real.sqrt (2*R)
  have hd : 1 ≤ d := Real.one_le_sqrt.mpr (by linarith)
  have hc : (0 : ℤ) ≤ ⌈d⌉ := Int.ceil_nonneg (by linarith)
  have ht : (((Finset.Icc (-⌈d⌉ : ℤ) ⌈d⌉).card : ℕ) : ℝ) ≤ 5*d := by
    have h := Int.card_Icc_of_le (a := -⌈d⌉) (b := ⌈d⌉) (by omega)
    have h' := congrArg (fun z : ℤ => (z : ℝ)) h
    push_cast at h'
    linarith only [h', Int.ceil_lt_add_one d, hd]
  rw [box, Fintype.card_piFinset_const, Nat.cast_pow]
  refine (pow_le_pow_left₀ (by positivity) ht 4).trans_eq ?_
  have hs : d^2 = 2*R := Real.sq_sqrt (by linarith)
  rw [mul_pow, show (4 : ℕ) = 2*2 by decide, pow_mul d, hs]
  ring

private theorem parseval (f : UnitTorusL2) :
    (∑' k : Grid 4, ‖⟪torusOperatorMode 1 k, f⟫_ℂ‖^2) = ‖f‖^2 := by
  let e := torusOperatorFourierBasis 1
  have hp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (e.repr f)
  simpa [e, Real.rpow_two, HilbertBasis.repr_apply_apply] using hp.symm

private theorem capture {R : ℝ} (hR : 1 ≤ R) (f : UnitTorusDomain)
    (hf : ‖(f : UnitTorusL2)‖ = 1) (hg : ‖torusFreeGenerator 1 f‖ ≤ R) :
    1/2 ≤ ∑ k ∈ box R, ‖⟪torusOperatorMode 1 k, (f : UnitTorusL2)⟫_ℂ‖^2 := by
  let a := fun k => ‖⟪torusOperatorMode 1 k, (f : UnitTorusL2)⟫_ℂ‖^2
  let b := fun k => ‖⟪torusOperatorMode 1 k, torusFreeGenerator 1 f⟫_ℂ‖^2
  have hb (k) (hk : k ∉ box R) : 4*R^2 * a k ≤ b k := by
    have hfreq := lt_of_not_ge (mt (box_mem k) hk)
    have hm : 2*R ≤ 1 + frequency k := by linarith
    have he := torusFreeGenerator_repr f k
    simp only [HilbertBasis.repr_apply_apply, torusOperatorFourierBasis_apply] at he
    change ⟪torusOperatorMode 1 k, torusFreeGenerator 1 f⟫_ℂ =
      (1 + (frequency k : ℂ)) * ⟪torusOperatorMode 1 k, (f : UnitTorusL2)⟫_ℂ at he
    unfold b
    rw [he, ← Complex.ofReal_one, ← Complex.ofReal_add, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith : 0 ≤ 1 + frequency k), mul_pow]
    exact mul_le_mul_of_nonneg_right
      (by nlinarith only [pow_le_pow_left₀ (by linarith : 0 ≤ 2*R) hm 2]) (sq_nonneg _)
  have hs : (∑' k, 4*R^2 * a k) ≤ 4*R^2 * (∑ k ∈ box R, a k) + R^2 := by
    apply tsum_le_of_sum_le' (add_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _))
    intro S
    rw [← Finset.sum_filter_add_sum_filter_not S (fun k => k ∈ box R),
      ← Finset.mul_sum]
    refine add_le_add (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (fun _ h => (Finset.mem_filter.mp h).2)
        (fun _ _ _ => sq_nonneg _)) (by positivity)) ?_
    refine (Finset.sum_le_sum (fun k hk => hb k (Finset.mem_filter.mp hk).2)).trans ?_
    exact ((torusOperatorMode_orthonormal 1).sum_inner_products_le
      (torusFreeGenerator 1 f)).trans (pow_le_pow_left₀ (norm_nonneg _) hg 2)
  rw [tsum_mul_left, show (∑' k, a k) = ‖(f : UnitTorusL2)‖^2 from parseval _, hf] at hs
  change 1/2 ≤ ∑ k ∈ box R, a k
  apply le_of_mul_le_mul_left _ (show 0 < 4*R^2 by have := zero_lt_one.trans_le hR; positivity)
  linarith only [hs, sq_nonneg R]

private theorem count_low_modes (u : HilbertBasis ℕ ℂ UnitTorusL2) (j : ℕ) {R : ℝ}
    (hR : 1 ≤ R) (hd : ∀ i, u i ∈ UnitTorusDomain)
    (h : ∀ i ≤ j, ‖torusFreeGenerator 1 ⟨u i, hd i⟩‖ ≤ R) :
    (j : ℝ) + 1 ≤ 5000 * R^2 := by
  let S := Finset.range (j+1)
  have hc (i) (hi : i ∈ S) :
      1/2 ≤ ∑ k ∈ box R, ‖⟪torusOperatorMode 1 k, u i⟫_ℂ‖^2 :=
    capture hR ⟨u i, hd i⟩ (u.orthonormal.norm_eq_one i)
      (h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  have hb (k : Grid 4) (_ : k ∈ box R) :
      (∑ i ∈ S, ‖⟪torusOperatorMode 1 k, u i⟫_ℂ‖^2) ≤ 1 := by
    simp_rw [norm_inner_symm (torusOperatorMode 1 k)]
    refine (u.orthonormal.sum_inner_products_le _).trans ?_
    rw [(torusOperatorMode_orthonormal 1).norm_eq_one, one_pow]
  have hs := Finset.sum_le_sum hc
  rw [Finset.sum_comm] at hs
  have he := hs.trans (Finset.sum_le_sum hb)
  simp only [S, Finset.sum_const, nsmul_eq_mul, Finset.card_range, Nat.cast_add, Nat.cast_one,
    mul_one] at he
  linarith only [he, box_card hR]

/-- Counting with multiplicity in nondecreasing absolute spectral order.
The constant may depend on the residual sample and its cutoff. -/
theorem eigenvalue_count (u : HilbertBasis ℕ ℂ UnitTorusL2) (t : ℕ → ℝ)
    (strength ε : ℝ) (r : C(UnitTorus, ℂ)) (hd : ∀ i, u i ∈ UnitTorusDomain)
    (he : ∀ i, fixedMassOperator 1 strength ε (-1) r ⟨u i, hd i⟩ = (t i : ℂ) • u i)
    (hm : Monotone (fun i => |t i|)) :
    ∃ B : ℝ, 0 < B ∧ ∀ j : ℕ, (j : ℝ) + 1 ≤ B * (1 + |t j|)^2 := by
  let V := torusScaledNoiseOperator (coupling strength ε : ℂ) r
  refine ⟨5000*(1+‖V‖)^2, by positivity, fun j => ?_⟩
  let R := (1+‖V‖)*(1+|t j|)
  have hR : 1 + |t j| + ‖V‖ ≤ R := by
    unfold R
    linarith only [mul_nonneg (norm_nonneg V) (abs_nonneg (t j))]
  refine (count_low_modes u j (show 1 ≤ R by linarith [abs_nonneg (t j),norm_nonneg V])
    hd ?_).trans_eq ?_
  rotate_left
  · unfold R
    ring
  intro i hi
  have hv := he i
  rw [fixedMassOperator_apply, Complex.ofReal_one, sub_self, zero_smul, add_zero,
    Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, ← sub_eq_add_neg] at hv
  change torusFreeGenerator 1 ⟨u i, hd i⟩ - u i - V (u i) = (t i : ℂ) • u i at hv
  rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add] at hv
  rw [hv]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  have hV := V.le_opNorm (u i)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, u.orthonormal.norm_eq_one, mul_one]
  rw [u.orthonormal.norm_eq_one, mul_one] at hV
  linarith only [hV,hR,show |t i| ≤ |t j| from hm hi]

end Critical.Elliptic
