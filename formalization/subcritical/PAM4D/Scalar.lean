import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace PAM4D

open Set

/-- Right-hand side of the tagged scalar flow. In the paper `c = 1/(8π²)`
and the entries are elements of the finite algebra of the two coupling tags. -/
def taggedField {A : Type*} [Ring A] [SMul ℝ A] (c : ℝ) (u : Fin 2 → Fin 2 → A) :
    Fin 2 → Fin 2 → A := fun i j =>
  c • ((u i i + u j j) * u i j + (2 : ℝ) • (u i j * u i j))

/-- Degree-independent control of the quadratic scalar field on a norm ball. -/
theorem taggedField_sub_norm_le {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {c R : ℝ} {u v : Fin 2 → Fin 2 → A}
    (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    ‖taggedField c u - taggedField c v‖ ≤ (8 * |c| * R) * ‖u - v‖ := by
  have hR : 0 ≤ R := (norm_nonneg u).trans hu
  have huij (i j : Fin 2) : ‖u i j‖ ≤ R :=
    (norm_le_pi_norm (u i) j).trans ((norm_le_pi_norm u i).trans hu)
  have hvij (i j : Fin 2) : ‖v i j‖ ≤ R :=
    (norm_le_pi_norm (v i) j).trans ((norm_le_pi_norm v i).trans hv)
  have hd (i j : Fin 2) : ‖u i j - v i j‖ ≤ ‖u - v‖ :=
    (norm_le_pi_norm ((u - v) i) j).trans (norm_le_pi_norm (u - v) i)
  have hb : 0 ≤ (8 * |c| * R) * ‖u - v‖ := by positivity
  refine (pi_norm_le_iff_of_nonneg hb).2 fun i => (pi_norm_le_iff_of_nonneg hb).2 fun j => ?_
  change ‖c • ((u i i + u j j) * u i j + (2 : ℝ) • (u i j * u i j)) -
    c • ((v i i + v j j) * v i j + (2 : ℝ) • (v i j * v i j))‖ ≤ _
  rw [← smul_sub, norm_smul, Real.norm_eq_abs]
  have heq : ((u i i + u j j) * u i j + (2 : ℝ) • (u i j * u i j)) -
      ((v i i + v j j) * v i j + (2 : ℝ) • (v i j * v i j)) =
      ((u i i - v i i) + (u j j - v j j)) * u i j + (v i i + v j j) * (u i j - v i j) +
        (2 : ℝ) • ((u i j - v i j) * u i j + v i j * (u i j - v i j)) := by
    simp only [two_smul]
    noncomm_ring
  rw [heq]
  have ha := ((norm_mul_le ((u i i - v i i) + (u j j - v j j)) (u i j)).trans
    (mul_le_mul ((norm_add_le _ _).trans (add_le_add (hd i i) (hd j j)))
      (huij i j) (norm_nonneg _) (by positivity)))
  have hb' := ((norm_mul_le (v i i + v j j) (u i j - v i j)).trans
    (mul_le_mul ((norm_add_le _ _).trans (add_le_add (hvij i i) (hvij j j)))
      (hd i j) (norm_nonneg _) (by positivity)))
  have hc : ‖(u i j - v i j) * u i j + v i j * (u i j - v i j)‖ ≤
      ‖u - v‖ * R + R * ‖u - v‖ := by
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul (hd i j) (huij i j) (norm_nonneg _) (norm_nonneg _)))
      ((norm_mul_le _ _).trans (mul_le_mul (hvij i j) (hd i j) (norm_nonneg _) hR)))
  calc
    _ ≤ |c| * (((‖u - v‖ + ‖u - v‖) * R + (R + R) * ‖u - v‖) +
        2 * (‖u - v‖ * R + R * ‖u - v‖)) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg c)
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ha hb')) ?_)
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left hc (by norm_num)
    _ = _ := by ring

/-- Stability with an accumulated forcing error. The primitive `e` starts
at zero, and its norm is bounded by the integrated error budget `B`. -/
theorem taggedFlow_stability {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {c R B δ T : ℝ} {b u e : ℝ → Fin 2 → Fin 2 → A}
    (hK : 0 < 8 * |c| * R) (hb : ContinuousOn b (Icc 0 T)) (hu : ContinuousOn u (Icc 0 T))
    (he : ContinuousOn e (Icc 0 T)) (he0 : e 0 = 0) (h₀ : ‖b 0 - u 0‖ ≤ δ)
    (hB : ∀ t ∈ Icc 0 T, ‖e t‖ ≤ B)
    (hradius : ∀ t ∈ Ico 0 T, ‖b t‖ ≤ R ∧ ‖u t‖ ≤ R)
    (hderiv : ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun s => b s - u s - e s)
      (taggedField c (b t) - taggedField c (u t)) (Ici t) t) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖b t - u t‖ ≤ (δ + B) * Real.exp ((8 * |c| * R) * t) := by
  let K := 8 * |c| * R
  let v : ℝ → Fin 2 → Fin 2 → A := fun s => b s - u s - e s
  have hv0 : ‖v 0‖ ≤ δ := by simpa [v, he0] using h₀
  have htri (s : ℝ) : ‖b s - u s‖ ≤ ‖v s‖ + ‖e s‖ := by
    have h := norm_add_le (v s) (e s)
    simpa [v] using h
  have hderivBound (s : ℝ) (hs : s ∈ Ico 0 T) :
      ‖taggedField c (b s) - taggedField c (u s)‖ ≤ K * ‖v s‖ + K * B := by
    have h := taggedField_sub_norm_le (c := c) (hradius s hs).1 (hradius s hs).2
    have hBs := hB s ⟨hs.1, hs.2.le⟩
    exact h.trans ((mul_le_mul_of_nonneg_left ((htri s).trans (add_le_add_left hBs _)) hK.le).trans_eq
      (mul_add _ _ _))
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le ((hb.sub hu).sub he)
    hderiv hv0 hderivBound t ht
  rw [sub_zero, gronwallBound_of_K_ne_0 hK.ne'] at hg
  have hKB : K * B / K = B := by field_simp [hK.ne']
  rw [hKB] at hg
  change ‖v t‖ ≤ δ * Real.exp ((8 * |c| * R) * t) + B * (Real.exp ((8 * |c| * R) * t) - 1) at hg
  calc
    ‖b t - u t‖ ≤ ‖v t‖ + ‖e t‖ := htri t
    _ ≤ _ := by linarith only [hg, hB t ht]

/-- Coefficients selected by the monomials `z₁^(2*q+1) * z₂` of the scalar tagged flow. -/
noncomputable def taggedCoeff : ℕ → ℝ
  | 0 => 1
  | q + 1 => ((q : ℝ) + 1 / 4) / ((q : ℝ) + 1) * taggedCoeff q

theorem taggedCoeff_pos_le_one (q : ℕ) : 0 < taggedCoeff q ∧ taggedCoeff q ≤ 1 := by
  induction q with
  | zero => norm_num [taggedCoeff]
  | succ q ih =>
    have hden : 0 < (q : ℝ) + 1 := by positivity
    have hratio : ((q : ℝ) + 1 / 4) / ((q : ℝ) + 1) ≤ 1 := by
      apply (div_le_one hden).2
      linarith
    rw [taggedCoeff]
    exact ⟨mul_pos (by positivity) ih.1, mul_le_one₀ hratio ih.1.le ih.2⟩

theorem taggedCoeff_mul_succ (q : ℕ) :
    ((q : ℝ) + 1) * taggedCoeff (q + 1) = ((q : ℝ) + 1 / 4) * taggedCoeff q := by
  rw [taggedCoeff]
  have : (q : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- Cumulative form of the triangular coefficient equation for the term linear in `z₂`.
It incorporates the geometric diagonal solution, whose rescaled coefficients are all one. -/
theorem taggedCoeff_cumulative (q : ℕ) :
    (q : ℝ) * taggedCoeff q = (1 / 4) * ∑ j ∈ Finset.range q, taggedCoeff j := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.cast_succ, taggedCoeff_mul_succ, Finset.sum_range_succ, mul_add, ← ih]
    ring

/-- The coefficient of `z₁^(2*q+1) z₂` at time `t`, including its factor of `h`. -/
noncomputable def taggedLinear (h c : ℝ) (q : ℕ) (t : ℝ) : ℝ :=
  h * taggedCoeff q * (c * h * t) ^ q

theorem taggedLinear_initial (h c : ℝ) (q : ℕ) :
    taggedLinear h c q 0 = if q = 0 then h else 0 := by
  cases q <;> simp [taggedLinear, taggedCoeff]

/-- The projected triangular ODE in normalized diagonal time `x = c*h*t`,
where `c = 1/(2π²)`. Each summand is the product of a diagonal coefficient
and a lower coefficient of the mixed covariance. -/
theorem taggedLinear_ode (h c : ℝ) (q : ℕ) (t : ℝ) :
    HasDerivAt (taggedLinear h c (q + 1))
      ((c * h / 4) * ∑ j ∈ Finset.range (q + 1),
        (c * h * t) ^ (q - j) * taggedLinear h c j t) t := by
  have hd := ((hasDerivAt_id t).const_mul (c * h)).pow (q + 1)
  have hd := hd.const_mul (h * taggedCoeff (q + 1))
  convert hd using 1
  simp only [id_eq, Nat.cast_succ, Nat.add_sub_cancel]
  conv_lhs =>
    enter [2, 2, j]
    rw [taggedLinear]
  have hsum : (∑ j ∈ Finset.range (q + 1),
        (c * h * t) ^ (q - j) * (h * taggedCoeff j * (c * h * t) ^ j)) =
      h * (c * h * t) ^ q * ∑ j ∈ Finset.range (q + 1), taggedCoeff j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjq : j ≤ q := by simpa [Nat.lt_succ_iff] using Finset.mem_range.mp hj
    calc
      _ = h * taggedCoeff j * ((c * h * t) ^ (q - j) * (c * h * t) ^ j) := by ring
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel hjq]; ring
  rw [hsum]
  have hc := taggedCoeff_cumulative (q + 1)
  push_cast at hc
  calc
    _ = h * (c * h * t) ^ q * (c * h) * ((1 / 4) * ∑ j ∈ Finset.range (q + 1), taggedCoeff j) := by ring
    _ = _ := by rw [← hc]; ring

/-- Finite susceptibility polynomial after summing and dividing out `h`. -/
noncomputable def susceptibilityPolynomial (N : ℕ) (x : ℝ) : ℝ :=
  ∑ q ∈ Finset.range (N + 1), taggedCoeff q * x ^ q

noncomputable def susceptibilitySlope (N : ℕ) (x : ℝ) : ℝ :=
  ∑ q ∈ Finset.range N, (((q : ℝ) + 1) * taggedCoeff (q + 1)) * x ^ q

theorem hasDerivAt_susceptibilityPolynomial (N : ℕ) (x : ℝ) :
    HasDerivAt (susceptibilityPolynomial N) (susceptibilitySlope N x) x := by
  induction N with
  | zero =>
    have h : susceptibilityPolynomial 0 = fun _ => 1 := by
      funext y
      simp [susceptibilityPolynomial, taggedCoeff]
    rw [h]
    simpa [susceptibilitySlope] using (hasDerivAt_const x (1 : ℝ))
  | succ N ih =>
    have hd := ((hasDerivAt_id x).pow (N + 1)).const_mul (taggedCoeff (N + 1))
    have h : susceptibilityPolynomial (N + 1) = fun y =>
        susceptibilityPolynomial N y + taggedCoeff (N + 1) * y ^ (N + 1) := by
      funext y
      simp only [susceptibilityPolynomial, Finset.sum_range_succ (n := N + 1)]
    rw [h]
    simpa [susceptibilitySlope, Finset.sum_range_succ (n := N),
      mul_assoc, mul_comm, mul_left_comm] using ih.add hd

/-- The finite polynomial solves the scalar differential equation up to its top-degree residual. -/
theorem susceptibilityPolynomial_residual (N : ℕ) (x : ℝ) :
    (1 - x) * susceptibilitySlope N x - (1 / 4) * susceptibilityPolynomial N x =
      -(((N : ℝ) + 1 / 4) * taggedCoeff N * x ^ N) := by
  induction N with
  | zero => norm_num [susceptibilitySlope, susceptibilityPolynomial, taggedCoeff]
  | succ N ih =>
    unfold susceptibilitySlope at ih ⊢
    unfold susceptibilityPolynomial at ih ⊢
    rw [Finset.sum_range_succ (n := N + 1), Finset.sum_range_succ (n := N),
      taggedCoeff_mul_succ, Nat.cast_succ, pow_succ]
    have hnext := taggedCoeff_mul_succ N
    linear_combination ih + (x * x ^ N) * hnext

private theorem hasDerivAt_weightedError (N : ℕ) {x : ℝ} (hx : x < 1) :
    HasDerivAt (fun y => 1 - (1 - y) ^ (1 / 4 : ℝ) * susceptibilityPolynomial N y)
      ((1 - x) ^ (-3 / 4 : ℝ) * (((N : ℝ) + 1 / 4) * taggedCoeff N * x ^ N)) x := by
  have hbase : 0 < 1 - x := sub_pos.mpr hx
  have hlinear := (hasDerivAt_id x).const_sub (1 : ℝ)
  have hp := hlinear.rpow_const (p := (1 / 4 : ℝ)) (Or.inl hbase.ne')
  have hd := (hp.mul (hasDerivAt_susceptibilityPolynomial N x)).const_sub (1 : ℝ)
  change HasDerivAt _ _ _
  convert hd using 1
  have hpower : (1 - x) ^ (1 / 4 : ℝ) = (1 - x) ^ (-3 / 4 : ℝ) * (1 - x) := by
    rw [← Real.rpow_add_one hbase.ne']
    congr 1
    norm_num
  simp only [id_eq, one_div, mul_neg, mul_one, neg_mul] at *
  rw [show (4 : ℝ)⁻¹ - 1 = -3 / 4 by norm_num, hpower]
  have hr := susceptibilityPolynomial_residual N x
  simp only [one_div] at hr
  linear_combination (1 - x) ^ (-3 / 4 : ℝ) * hr

/-- Quantitative comparison with `(1 - x)⁻¹/⁴`. The proof uses the residual
of the finite polynomial, so it avoids any appeal to an infinite binomial expansion. -/
theorem susceptibilityPolynomial_tail (N : ℕ) {x x₀ : ℝ}
    (hx : 0 ≤ x) (hxx₀ : x ≤ x₀) (hx₀ : x₀ < 1) :
    0 ≤ (1 - x) ^ (-(1 / 4) : ℝ) - susceptibilityPolynomial N x ∧
      (1 - x) ^ (-(1 / 4) : ℝ) - susceptibilityPolynomial N x ≤ x ^ (N + 1) / (1 - x₀) := by
  let F : ℝ → ℝ := fun y => 1 - (1 - y) ^ (1 / 4 : ℝ) * susceptibilityPolynomial N y
  let K : ℝ := (1 - x₀) ^ (-3 / 4 : ℝ)
  have hb₀ : 0 < 1 - x₀ := sub_pos.mpr hx₀
  have hb : 0 < 1 - x := sub_pos.mpr (hxx₀.trans_lt hx₀)
  have hF (y : ℝ) (hy : y ∈ Set.Icc 0 x₀) := hasDerivAt_weightedError N (hy.2.trans_lt hx₀)
  have hR (y : ℝ) : HasDerivAt (fun z => K * z ^ (N + 1))
      (K * ((N : ℝ) + 1) * y ^ N) y := by
    convert ((hasDerivAt_id y).pow (N + 1)).const_mul K using 1
    push_cast
    simp [mul_assoc]
  have hP0 : ∀ n, susceptibilityPolynomial n 0 = 1 := by
    intro n
    induction n with
    | zero => simp [susceptibilityPolynomial, taggedCoeff]
    | succ n ih =>
      simp only [susceptibilityPolynomial, Finset.sum_range_succ (n := n + 1),
        zero_pow (Nat.succ_ne_zero n), mul_zero, add_zero]
      exact ih
  have hF0 : F 0 = 0 := by simp [F, hP0]
  have hy₀ : (0 : ℝ) ∈ Set.Icc 0 x₀ := ⟨le_rfl, hx.trans hxx₀⟩
  have hyx : x ∈ Set.Icc 0 x₀ := ⟨hx, hxx₀⟩
  have hmono : MonotoneOn F (Set.Icc 0 x₀) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x₀)
    · exact fun y hy => (hF y hy).continuousAt.continuousWithinAt
    · exact fun y hy => (hF y (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      have hys : y ∈ Set.Icc 0 x₀ := interior_subset hy
      have hy0 : 0 ≤ y := hys.1
      rw [(hF y hys).deriv]
      have hc := (taggedCoeff_pos_le_one N).1
      have hpos : 0 < 1 - y := sub_pos.mpr (hys.2.trans_lt hx₀)
      positivity
  have hupper : MonotoneOn (fun y => K * y ^ (N + 1) - F y) (Set.Icc 0 x₀) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x₀)
    · exact fun y hy => ((hR y).sub (hF y hy)).continuousAt.continuousWithinAt
    · exact fun y hy => ((hR y).sub (hF y (interior_subset hy))).differentiableAt.differentiableWithinAt
    · intro y hy
      have hys : y ∈ Set.Icc 0 x₀ := interior_subset hy
      rw [((hR y).sub (hF y hys)).deriv, sub_nonneg, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hys.1 _)
      have hpow : (1 - y) ^ (-3 / 4 : ℝ) ≤ K :=
        Real.rpow_le_rpow_of_exponent_nonpos hb₀ (sub_le_sub_left hys.2 1) (by norm_num)
      have hc := taggedCoeff_pos_le_one N
      have hcoef : ((N : ℝ) + 1 / 4) * taggedCoeff N ≤ (N : ℝ) + 1 := calc
        _ ≤ ((N : ℝ) + 1 / 4) * 1 := mul_le_mul_of_nonneg_left hc.2 (by positivity)
        _ ≤ _ := by linarith
      exact mul_le_mul hpow hcoef
        (mul_nonneg (by positivity) hc.1.le) (Real.rpow_nonneg hb₀.le _)
  have hFnonneg := hmono hy₀ hyx hx
  rw [hF0] at hFnonneg
  have hFle := hupper hy₀ hyx hx
  simp [hF0, zero_pow (Nat.succ_ne_zero N), sub_nonneg] at hFle
  let s : ℝ := (1 - x) ^ (1 / 4 : ℝ)
  have hs : 0 < s := Real.rpow_pos_of_pos hb _
  have hfactor : (1 - x) ^ (-(1 / 4) : ℝ) - susceptibilityPolynomial N x = F x / s := by
    rw [Real.rpow_neg hb.le]
    change s⁻¹ - susceptibilityPolynomial N x = (1 - s * susceptibilityPolynomial N x) / s
    field_simp [hs.ne']
  have hK : K = (1 - x₀) ^ (1 / 4 : ℝ) / (1 - x₀) := by
    have h := Real.rpow_add_one hb₀.ne' (-3 / 4 : ℝ)
    rw [show -3 / 4 + 1 = (1 / 4 : ℝ) by norm_num] at h
    exact (eq_div_iff hb₀.ne').2 h.symm
  have hs₀ : (1 - x₀) ^ (1 / 4 : ℝ) ≤ s :=
    Real.rpow_le_rpow hb₀.le (by linarith) (by norm_num)
  rw [hfactor]
  refine ⟨div_nonneg hFnonneg hs.le, (div_le_iff₀ hs).2 ?_⟩
  calc
    F x ≤ K * x ^ (N + 1) := hFle
    _ = (x ^ (N + 1) / (1 - x₀)) * (1 - x₀) ^ (1 / 4 : ℝ) := by rw [hK]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs₀ (by positivity)

/-- The deterministic time scaling in the two PAM limit theorems. -/
noncomputable def beta (coupling : ℝ) : ℝ :=
  (1 - coupling ^ 2 / (2 * Real.pi ^ 2)) ^ (1 / 4 : ℝ)

theorem beta_fourth_power {coupling : ℝ} (h : coupling ^ 2 / (2 * Real.pi ^ 2) ≤ 1) :
    beta coupling ^ (4 : ℕ) = 1 - coupling ^ 2 / (2 * Real.pi ^ 2) := by
  rw [beta, ← Real.rpow_natCast]
  have hbase := sub_nonneg.mpr h
  have hpow := Real.rpow_inv_rpow hbase (by norm_num : (4 : ℝ) ≠ 0)
  simpa only [one_div, Nat.cast_ofNat] using hpow

theorem beta_pos {coupling : ℝ} (h : coupling ^ 2 / (2 * Real.pi ^ 2) < 1) : 0 < beta coupling :=
  Real.rpow_pos_of_pos (sub_pos.mpr h) _

theorem susceptibilityPolynomial_at_coupling (N : ℕ) {coupling x₀ : ℝ}
    (hcoup : coupling ^ 2 / (2 * Real.pi ^ 2) ≤ x₀) (hx₀ : x₀ < 1) :
    0 ≤ (beta coupling)⁻¹ - susceptibilityPolynomial N (coupling ^ 2 / (2 * Real.pi ^ 2)) ∧
      (beta coupling)⁻¹ - susceptibilityPolynomial N (coupling ^ 2 / (2 * Real.pi ^ 2)) ≤
        (coupling ^ 2 / (2 * Real.pi ^ 2)) ^ (N + 1) / (1 - x₀) := by
  have hnonneg : 0 ≤ coupling ^ 2 / (2 * Real.pi ^ 2) := by positivity
  have hbase : 0 ≤ 1 - coupling ^ 2 / (2 * Real.pi ^ 2) := by linarith
  simpa only [Real.rpow_neg hbase, beta] using susceptibilityPolynomial_tail N hnonneg hcoup hx₀

/-- Monomials used by the susceptibility functional in the two-tag quotient. -/
def taggedMonomials (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (N + 1)).image (fun q => (2 * q + 1, 1))

/-- Restricting the two-tag coefficient array to the monomials used by the
constant-mode Ward identity is a contraction for the absolute coefficient norm. -/
theorem taggedSelection_bound (N : ℕ) (B : ℕ × ℕ → ℂ) {S : Finset (ℕ × ℕ)}
    (hS : taggedMonomials N ⊆ S) :
    ‖∑ q ∈ Finset.range (N + 1), B (2 * q + 1, 1)‖ ≤ ∑ j ∈ S, ‖B j‖ := by
  have hinj : Function.Injective (fun q : ℕ => (2 * q + 1, (1 : ℕ))) := by
    intro p q hpq
    have h := congrArg Prod.fst hpq
    change 2 * p + 1 = 2 * q + 1 at h
    omega
  have hsum : (∑ j ∈ taggedMonomials N, B j) = ∑ q ∈ Finset.range (N + 1), B (2 * q + 1, 1) :=
    Finset.sum_image (fun _ _ _ _ hab => hinj hab)
  rw [← hsum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg hS
    (fun j _ _ => norm_nonneg (B j)))

/-- Applying the susceptibility functional to the tagged terminal error.
`hB` is the coefficient-level Ward cut and `hU` evaluates the scalar flow. -/
theorem susceptibility_from_tagged_error {N : ℕ} {S : Finset (ℕ × ℕ)}
    {B U : ℕ × ℕ → ℂ} {D P : ℂ} {h error : ℝ}
    (hh : 0 < h) (hS : taggedMonomials N ⊆ S)
    (hB : (∑ q ∈ Finset.range (N + 1), B (2 * q + 1, 1)) = (h : ℂ) * D)
    (hU : (∑ q ∈ Finset.range (N + 1), U (2 * q + 1, 1)) = (h : ℂ) * P)
    (herr : (∑ j ∈ S, ‖B j - U j‖) ≤ h * error) : ‖D - P‖ ≤ error := by
  have hselect := (taggedSelection_bound N (fun j => B j - U j) hS).trans herr
  rw [Finset.sum_sub_distrib, hB, hU, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hh] at hselect
  exact le_of_mul_le_mul_left hselect hh

/-- Replacing the scale endpoint `x` by the limiting `y` costs at most a
constant times the short-scale shift. The cutoff remainder is quantified separately. -/
theorem susceptibilityPolynomial_shift (N : ℕ) {x y x₀ : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ x₀) (hx₀ : x₀ < 1) :
    |susceptibilityPolynomial N x - (1 - y) ^ (-(1 / 4) : ℝ)| ≤
      x ^ (N + 1) / (1 - x₀) + (1 / 4) * (1 - x₀) ^ (-5 / 4 : ℝ) * (y - x) := by
  let F : ℝ → ℝ := fun a => (1 - a) ^ (-(1 / 4) : ℝ)
  have hF (a : ℝ) (ha : a ∈ Set.Icc x y) :
      HasDerivAt F ((1 / 4) * (1 - a) ^ (-5 / 4 : ℝ)) a := by
    have hne : 1 - a ≠ 0 := (sub_pos.mpr (ha.2.trans_lt (hy.trans_lt hx₀))).ne'
    have hd := ((hasDerivAt_id a).const_sub (1 : ℝ)).rpow_const
      (p := -(1 / 4 : ℝ)) (Or.inl hne)
    convert hd using 1
    simp only [id_eq]
    rw [show -(1 / 4 : ℝ) - 1 = -5 / 4 by norm_num]
    ring
  have hpow (a : ℝ) (ha : a ∈ Set.Icc x y) :
      ‖(1 / 4) * (1 - a) ^ (-5 / 4 : ℝ)‖ ≤ (1 / 4) * (1 - x₀) ^ (-5 / 4 : ℝ) := by
    have hbase : 0 ≤ 1 - a := (sub_pos.mpr (ha.2.trans_lt (hy.trans_lt hx₀))).le
    rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hbase _))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_nonpos
      (sub_pos.mpr hx₀) (sub_le_sub_left (ha.2.trans hy) 1) (by norm_num)) (by norm_num)
  have hMVT := (convex_Icc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun a ha => (hF a ha).hasDerivWithinAt) hpow (Set.left_mem_Icc.mpr hxy) (Set.right_mem_Icc.mpr hxy)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (sub_nonneg.mpr hxy)] at hMVT
  have htail := susceptibilityPolynomial_tail N hx (hxy.trans hy) hx₀
  change 0 ≤ F x - susceptibilityPolynomial N x ∧
    F x - susceptibilityPolynomial N x ≤ x ^ (N + 1) / (1 - x₀) at htail
  change |susceptibilityPolynomial N x - F y| ≤ _
  calc
    _ = |(susceptibilityPolynomial N x - F x) + (F x - F y)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add
      (by rw [abs_sub_comm, abs_of_nonneg htail.1]; exact htail.2)
      (by rw [abs_sub_comm]; exact hMVT))

/-- A paper-specific finite-scale susceptibility error. The input compares
the tagged terminal coefficients with the scalar flow. The resulting bound
shows separately the short-scale shift and the geometric cutoff error. -/
theorem susceptibility_terminal_bound {N : ℕ} {S : Finset (ℕ × ℕ)}
    {B U : ℕ × ℕ → ℂ} {D : ℂ} {coupling ε ρ x₀ error : ℝ}
    (he : 0 < ε) (heρ : ε ≤ ρ) (hρ : ρ < 1) (hcoup : coupling ≠ 0)
    (h₀ : coupling ^ 2 / (2 * Real.pi ^ 2) ≤ x₀) (hx₀ : x₀ < 1) :
    let h := coupling ^ 2 / (-Real.log ε)
    let x := h * Real.log (ρ / ε) / (2 * Real.pi ^ 2)
    taggedMonomials N ⊆ S →
    (∑ q ∈ Finset.range (N + 1), B (2 * q + 1, 1)) = (h : ℂ) * D →
    (∑ q ∈ Finset.range (N + 1), U (2 * q + 1, 1)) =
      (h : ℂ) * (susceptibilityPolynomial N x : ℂ) →
    (∑ j ∈ S, ‖B j - U j‖) ≤ h * error →
    ‖D - ((beta coupling : ℝ) : ℂ)⁻¹‖ ≤ error + x ^ (N + 1) / (1 - x₀) +
      (1 / 4) * (1 - x₀) ^ (-5 / 4 : ℝ) * (h * (-Real.log ρ) / (2 * Real.pi ^ 2)) := by
  intro h x hS hB hU herr
  let y := coupling ^ 2 / (2 * Real.pi ^ 2)
  have hℓ : 0 < -Real.log ε := neg_pos.mpr (Real.log_neg he (heρ.trans_lt hρ))
  have hh : 0 < h := div_pos (sq_pos_of_ne_zero hcoup) hℓ
  have hρpos : 0 < ρ := he.trans_le heρ
  have hx : 0 ≤ x := div_nonneg (mul_nonneg hh.le (Real.log_nonneg (by
    exact (one_le_div he).mpr heρ))) (by positivity)
  have hshift : y - x = h * (-Real.log ρ) / (2 * Real.pi ^ 2) := by
    dsimp [y, x]
    rw [Real.log_div hρpos.ne' he.ne']
    have hrel : h * (-Real.log ε) = coupling ^ 2 := div_mul_cancel₀ _ hℓ.ne'
    rw [← hrel]
    ring
  have hxy : x ≤ y := by
    apply sub_nonneg.mp
    rw [hshift]
    exact div_nonneg (mul_nonneg hh.le (neg_nonneg.mpr (Real.log_neg hρpos hρ).le)) (by positivity)
  have hy : 0 ≤ 1 - y := by linarith
  have hp := susceptibilityPolynomial_shift N hx hxy h₀ hx₀
  rw [Real.rpow_neg hy, ← show beta coupling = (1 - y) ^ (1 / 4 : ℝ) from rfl, hshift] at hp
  have ht := susceptibility_from_tagged_error hh hS hB hU herr
  have hc : ‖(susceptibilityPolynomial N x : ℂ) - ((beta coupling : ℝ) : ℂ)⁻¹‖ ≤
      x ^ (N + 1) / (1 - x₀) +
      (1 / 4) * (1 - x₀) ^ (-5 / 4 : ℝ) * (h * (-Real.log ρ) / (2 * Real.pi ^ 2)) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hp
  have htri := norm_sub_le (D - (susceptibilityPolynomial N x : ℂ))
    (((beta coupling : ℝ) : ℂ)⁻¹ - (susceptibilityPolynomial N x : ℂ))
  rw [sub_sub_sub_cancel_right, norm_sub_rev (((beta coupling : ℝ) : ℂ)⁻¹)] at htri
  linarith only [htri, ht, hc]

end PAM4D
