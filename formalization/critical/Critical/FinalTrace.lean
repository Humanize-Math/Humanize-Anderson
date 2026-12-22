import Critical.TraceHS

/-!
# Damped trace after the final insertion

Counting starts only above the energy D. Each shell from D to the
terminal frequency has bounded cost, and the remaining tail is paid
for by the rank of the Fourier projection. All estimates are first
proved on arbitrary finite subsets of the spectrum.
-/

noncomputable section
namespace Critical.FinalTrace
open Filter

def cost (N H D : ℝ) : ℝ :=
  H * D^2 + 40 * Real.exp 2 * H * (N + 1) + H

variable {N H D : ℝ} {w e : ℕ → ℝ}

private def level (D : ℝ) (j : ℕ) := D * Real.exp j

private theorem level_ge (hD : 1 ≤ D) (j : ℕ) : D ≤ level D j :=
  le_mul_of_one_le_right (zero_le_one.trans hD) (Real.one_le_exp (Nat.cast_nonneg _))

private theorem level_square (D : ℝ) (j : ℕ) :
    level D (j+1)^2 = Real.exp 2 * level D j ^ 2 := by
  unfold level
  rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_left_comm (Real.exp 2),
    ← Real.exp_add]
  push_cast
  ring

private theorem low
    (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) 1)
    (hc : ∀ u : ℝ, D ≤ u → ∀ J : Finset ℕ,
      (∀ i ∈ J, |e i| ≤ u) → (J.card:ℝ) ≤ H*u^2)
    (J : Finset ℕ) (hJ : ∀ i ∈ J, |e i| ≤ D) :
    ∑ i ∈ J, w i * (1+(e i)^2)⁻¹ ≤ H * D^2 := by
  have ht (i : ℕ) (_ : i ∈ J) : w i * (1+(e i)^2)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
    exact (hw i).2.trans (le_add_of_nonneg_right (sq_nonneg _))
  refine (Finset.sum_le_sum ht).trans ?_
  simpa using hc _ le_rfl J hJ

private theorem shell (hD : 1 ≤ D)
    (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) 1)
    (hc : ∀ u : ℝ, D ≤ u → ∀ J : Finset ℕ,
      (∀ i ∈ J, |e i| ≤ u) → (J.card:ℝ) ≤ H*u^2)
    (j : ℕ) (J : Finset ℕ) (hl : ∀ i ∈ J, level D j < |e i|)
    (hu : ∀ i ∈ J, |e i| ≤ level D (j+1)) :
    ∑ i ∈ J, w i * (1+(e i)^2)⁻¹ ≤ H * Real.exp 2 := by
  have hp := zero_lt_one.trans_le (hD.trans (level_ge hD j))
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  rw [Finset.sum_mul]
  have ht (i : ℕ) (hi : i ∈ J) : w i * (1+(e i)^2)⁻¹ * level D j ^ 2 ≤ 1 := by
    rw [← div_eq_mul_inv, div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul]
    refine (mul_le_of_le_one_left (sq_nonneg _) (hw i).2).trans ?_
    have ht := pow_le_pow_left₀ hp.le (hl i hi).le 2
    rw [sq_abs] at ht
    exact ht.trans (le_add_of_nonneg_left zero_le_one)
  refine (Finset.sum_le_sum ht).trans ?_
  have h := hc _ (level_ge hD _) J hu
  rw [level_square] at h
  simpa [mul_assoc] using h

private theorem through_level (hD : 1 ≤ D)
    (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) 1)
    (hc : ∀ u : ℝ, D ≤ u → ∀ J : Finset ℕ,
      (∀ i ∈ J, |e i| ≤ u) → (J.card:ℝ) ≤ H*u^2)
    (m : ℕ) (J : Finset ℕ) (hJ : ∀ i ∈ J, |e i| ≤ level D m) :
    ∑ i ∈ J, w i * (1+(e i)^2)⁻¹ ≤ H*D^2 + m * (H * Real.exp 2) := by
  induction m generalizing J with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero]
    exact low hw hc J (by simpa only [level, Nat.cast_zero, Real.exp_zero, mul_one] using hJ)
  | succ m ih =>
    rw [← Finset.sum_filter_add_sum_filter_not J (fun i => |e i| ≤ level D m)]
    have hl := ih (J.filter fun i => |e i| ≤ level D m) (fun _ hi => (Finset.mem_filter.mp hi).2)
    have hu := shell hD hw hc m (J.filter fun i => ¬|e i| ≤ level D m)
      (fun _ hi => lt_of_not_ge (Finset.mem_filter.mp hi).2)
      (fun _ hi => hJ _ (Finset.mem_filter.mp hi).1)
    exact (add_le_add hl hu).trans_eq (by push_cast; ring)

private theorem tail (hD : 1 ≤ D)
    (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) 1)
    (hr : ∀ J : Finset ℕ, ∑ i ∈ J, w i ≤ H*Real.exp (80*N))
    (J : Finset ℕ) (hJ : ∀ i ∈ J, level D ⌈40*N⌉₊ < |e i|) :
    ∑ i ∈ J, w i * (1+(e i)^2)⁻¹ ≤ H := by
  apply le_of_mul_le_mul_right _ (Real.exp_pos (80*N))
  rw [Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum ?_) (hr J)
  intro i hi
  have h : Real.exp (40*N) ≤ |e i| :=
    ((Real.exp_le_exp.mpr (Nat.le_ceil (40*N))).trans
      (le_mul_of_one_le_left (Real.exp_pos _).le hD)).trans (hJ i hi).le
  have he := pow_le_pow_left₀ (Real.exp_pos _).le h 2
  rw [← Real.exp_nat_mul, show ((2 : ℕ):ℝ)*(40*N) = 80*N by push_cast; ring, sq_abs] at he
  rw [← div_eq_mul_inv, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (he.trans (le_add_of_nonneg_left zero_le_one)) (hw i).1

theorem finite_bound (hN : 1 ≤ N) (hH : 1 ≤ H) (hD : 1 ≤ D)
    (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) 1)
    (hr : ∀ J : Finset ℕ, ∑ i ∈ J, w i ≤ H*Real.exp (80*N))
    (hc : ∀ u : ℝ, D ≤ u → ∀ J : Finset ℕ,
      (∀ i ∈ J, |e i| ≤ u) → (J.card:ℝ) ≤ H*u^2)
    (J : Finset ℕ) :
    ∑ i ∈ J, w i * (1+(e i)^2)⁻¹ ≤ cost N H D := by
  let m := ⌈40*N⌉₊
  rw [← Finset.sum_filter_add_sum_filter_not J (fun i => |e i| ≤ level D m)]
  have hl := through_level hD hw hc m (J.filter fun i => |e i| ≤ level D m)
    (fun _ hi => (Finset.mem_filter.mp hi).2)
  have hh := tail (e := e) hD hw hr (J.filter fun i => ¬|e i| ≤ level D m)
    (fun _ hi => lt_of_not_ge (Finset.mem_filter.mp hi).2)
  have hm : (m:ℝ) ≤ 40 * (N+1) := by
    unfold m
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ 40*N)]
  refine (add_le_add hl hh).trans ?_
  unfold cost
  have h₀ := zero_le_one.trans hH
  linarith only [mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ H * Real.exp 2)]

/-- The trace estimate at the fully inserted, damped endpoint. -/
theorem bound (hN : 1 ≤ N) (hH : 1 ≤ H) (hD : 1 ≤ D)
    (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) 1)
    (hr : ∀ J : Finset ℕ, ∑ i ∈ J, w i ≤ H*Real.exp (80*N))
    (hc : ∀ u : ℝ, D ≤ u → ∀ J : Finset ℕ,
      (∀ i ∈ J, |e i| ≤ u) → (J.card:ℝ) ≤ H*u^2) :
    (∑' i : ℕ, w i * (1+(e i)^2)⁻¹) ≤ cost N H D := by
  have hb := finite_bound hN hH hD hw hr hc
  have hs := summable_of_sum_le (f := fun i => w i * (1+(e i)^2)⁻¹)
    (fun i => mul_nonneg (hw i).1 (by positivity)) hb
  exact le_of_tendsto hs.hasSum (Eventually.of_forall hb)

end Critical.FinalTrace
