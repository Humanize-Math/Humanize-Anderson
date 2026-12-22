import Critical.FinalTrace

/-! Inverse-square trace of the screened endpoint at the damping cut.
The gap is used only below D. Every higher exponential shell contributes
at most C exp(2), independently of the size of the gap. -/
noncomputable section
namespace Critical.ShortTest
set_option maxHeartbeats 850000

variable {e : ℕ → ℝ} {D N C g : ℝ}

private theorem finiteScreenSum (hD : 1 ≤ D) (hg : 0 < g) (gap : ∀ i, g ≤ e i)
    (count : ∀ u : ℝ, D ≤ u → ∀ J : Finset ℕ,
      (∀ i ∈ J, |e i| ≤ u) → (J.card:ℝ) ≤ C*u^2)
    (m : ℕ) (J : Finset ℕ) (hJ : ∀ i ∈ J, |e i| ≤ D*Real.exp m) :
    (∑ i ∈ J, (e i^2)⁻¹) ≤ C*D^2*(g^2)⁻¹ + m*(C*Real.exp 2) := by
  induction m generalizing J with
  | zero =>
    simp only [Nat.cast_zero,Real.exp_zero,mul_one] at hJ
    simp only [Nat.cast_zero,zero_mul,add_zero]
    have hb (i : ℕ) (_ : i ∈ J) : (e i^2)⁻¹ ≤ (g^2)⁻¹ :=
      by
        rw [← one_div,← one_div]
        exact one_div_le_one_div_of_le (sq_pos_of_pos hg) (pow_le_pow_left₀ hg.le (gap i) 2)
    refine (Finset.sum_le_sum hb).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (count _ le_rfl J hJ) (by positivity)
  | succ m ih =>
    let t := D*Real.exp m
    have ht : D ≤ t :=
      le_mul_of_one_le_right (zero_le_one.trans hD) (Real.one_le_exp (Nat.cast_nonneg _))
    have hp := zero_lt_one.trans_le (hD.trans ht)
    let K := J.filter (fun i => ¬ |e i| ≤ t)
    have hc : (K.card:ℝ) ≤ C*Real.exp 2*t^2 := by
      have hh := count (D*Real.exp (m+1:ℕ)) (le_mul_of_one_le_right (zero_le_one.trans hD)
        (Real.one_le_exp (Nat.cast_nonneg _))) K (fun i hi => hJ i (Finset.mem_filter.mp hi).1)
      refine hh.trans_eq ?_
      unfold t
      rw [mul_pow,mul_pow,← Real.exp_nat_mul,← Real.exp_nat_mul]
      push_cast
      rw [show (2:ℝ)*(m+1) = 2+2*m by ring,Real.exp_add]
      ring
    have hu : ∑ i ∈ K, (e i^2)⁻¹ ≤ C*Real.exp 2 := by
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
      rw [Finset.sum_mul]
      have he (i : ℕ) (hi : i ∈ K) : (e i^2)⁻¹ * t^2 ≤ 1 := by
        have hl : t < |e i| := lt_of_not_ge (Finset.mem_filter.mp hi).2
        have hb := pow_le_pow_left₀ hp.le hl.le 2
        rw [sq_abs] at hb
        rw [inv_mul_le_iff₀ (sq_pos_of_pos (hg.trans_le (gap i))),mul_one]
        exact hb
      exact (Finset.sum_le_sum he).trans (by simpa using hc)
    rw [← Finset.sum_filter_add_sum_filter_not J (fun i => |e i| ≤ t)]
    have hl := ih (J.filter fun i => |e i| ≤ t) (fun _ hi => (Finset.mem_filter.mp hi).2)
    exact (add_le_add hl hu).trans_eq (by push_cast; ring)

theorem screenSum (hD : 1 ≤ D) (hN : 1 ≤ N) (hC : 0 ≤ C) (hg : 0 < g)
    (gap : ∀ i, g ≤ e i)
    (count : ∀ u : ℝ, D ≤ u → ∀ J : Finset ℕ,
      (∀ i ∈ J, |e i| ≤ u) → (J.card:ℝ) ≤ C*u^2) :
    ∃ J : Finset ℕ, (∀ i ∉ J, Real.exp (6*N) ≤ |e i|) ∧
      (∑ i ∈ J, (e i^2)⁻¹) ≤ C*D^2*(g^2)⁻¹ + 8*C*Real.exp 2*(N+1) := by
  let m := ⌈6*N⌉₊
  let t := D*Real.exp m
  have ht : D ≤ t :=
    le_mul_of_one_le_right (zero_le_one.trans hD) (Real.one_le_exp (Nat.cast_nonneg _))
  have hf : {i : ℕ | |e i| ≤ t}.Finite := by
    by_contra hn
    obtain ⟨n,h₀⟩ := exists_nat_gt (C*t^2)
    obtain ⟨K,hK,hcard⟩ := Set.Infinite.exists_subset_card_eq hn n
    have hh := count t ht K (fun _ hi => hK hi)
    rw [hcard] at hh
    exact (not_le_of_gt h₀) hh
  refine ⟨hf.toFinset,?_,?_⟩
  · intro i hi
    have hi' : ¬ |e i| ≤ t := fun hh => hi (hf.mem_toFinset.mpr hh)
    exact ((Real.exp_le_exp.mpr (Nat.le_ceil (6*N))).trans
      (le_mul_of_one_le_left (Real.exp_pos _).le hD)).trans (lt_of_not_ge hi').le
  · refine (finiteScreenSum hD hg gap count m hf.toFinset (fun _ hi => hf.mem_toFinset.mp hi)).trans ?_
    have hm : (m:ℝ) ≤ 8*(N+1) := by
      unfold m
      linarith only [hN,Nat.ceil_lt_add_one (by linarith only [hN] : 0 ≤ 6*N)]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right hm
      (mul_nonneg hC (Real.exp_pos 2).le)).trans_eq (by ring))

end Critical.ShortTest
