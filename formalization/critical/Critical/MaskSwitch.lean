import Critical.SeedCut

/-! Scalar functions in (T:mask). The displacement is clipped smoothly
before adding it to the local decision. The derivative of the second
test drops out wherever the first has saturated. -/
noncomputable section
namespace Critical.Shield
open scoped ContDiff
open Real

def ψ (x : ℝ) := smoothTransition (2*x-1/2)
def j₀ (x : ℝ) := x*smoothTransition (2-16*x)*smoothTransition (2+16*x)
def first (H x : ℝ) := smoothTransition ((x-H)/H)
def second (δ x : ℝ) := smoothTransition ((6*δ-x)/δ)
def decision (H δ x y : ℝ) := first H x + (1-first H x)*second δ y

theorem ψ_smooth : ContDiff ℝ ∞ ψ :=
  smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem j₀_smooth : ContDiff ℝ ∞ j₀ :=
  (contDiff_id.mul (smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul contDiff_id)))).mul
    (smoothTransition.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id)))

theorem first_smooth (H : ℝ) : ContDiff ℝ ∞ (first H) :=
  smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const H)

theorem second_smooth (δ : ℝ) : ContDiff ℝ ∞ (second δ) :=
  smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const δ)

theorem ψ_range (x : ℝ) : ψ x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

theorem ψ_off {x : ℝ} (h : x ≤ 1/4) : ψ x = 0 :=
  smoothTransition.zero_of_nonpos (by linarith only [h])

theorem ψ_on {x : ℝ} (h : 3/4 ≤ x) : ψ x = 1 :=
  smoothTransition.one_of_one_le (by linarith only [h])

theorem j₀_small {x : ℝ} (h : |x| ≤ 1/16) : j₀ x = x := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  rw [j₀,smoothTransition.one_of_one_le (by linarith only [hu] : 1 ≤ 2-16*x),
    smoothTransition.one_of_one_le (by linarith only [hl] : 1 ≤ 2+16*x),mul_one,mul_one]

theorem j₀_bound (x : ℝ) : |j₀ x| ≤ 1/8 := by
  rcases le_or_gt |x| (1/8) with h | h
  · rw [j₀,abs_mul,abs_mul,abs_of_nonneg (smoothTransition.nonneg _),
      abs_of_nonneg (smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (smoothTransition.nonneg _))
      (smoothTransition.le_one _)).trans
      ((mul_le_of_le_one_right (abs_nonneg _) (smoothTransition.le_one _)).trans h)
  rcases lt_abs.mp h with h | h
  · rw [j₀,smoothTransition.zero_of_nonpos (by linarith only [h] : 2-16*x ≤ 0)]
    norm_num
  · rw [j₀,smoothTransition.zero_of_nonpos (by linarith only [h] : 2+16*x ≤ 0)]
    norm_num

theorem first_off {H x : ℝ} (hp : 0 < H) (h : x ≤ H) : first H x = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hp.le)

theorem first_on {H x : ℝ} (hp : 0 < H) (h : 2*H ≤ x) : first H x = 1 :=
  smoothTransition.one_of_one_le ((le_div_iff₀ hp).mpr (by linarith only [h]))

theorem second_off {δ x : ℝ} (hp : 0 < δ) (h : 6*δ ≤ x) : second δ x = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hp.le)

theorem second_on {δ x : ℝ} (hp : 0 < δ) (h : x ≤ 5*δ) : second δ x = 1 :=
  smoothTransition.one_of_one_le ((le_div_iff₀ hp).mpr (by linarith only [h]))

theorem decision_range (H δ x y : ℝ) : decision H δ x y ∈ Set.Icc (0:ℝ) 1 := by
  have hp : 0 ≤ first H x := smoothTransition.nonneg _
  have hn : 0 ≤ 1-first H x := sub_nonneg.mpr (smoothTransition.le_one _)
  exact ⟨add_nonneg hp (mul_nonneg hn (smoothTransition.nonneg _)),
    (add_le_add le_rfl (mul_le_of_le_one_right hn (smoothTransition.le_one _))).trans_eq
      (add_sub_cancel _ _)⟩

theorem decision_saturated {H x : ℝ} (hp : 0 < H) (h : 2*H ≤ x) (δ y : ℝ) :
    decision H δ x y = 1 := by simp [decision,first_on hp h]

theorem decision_zero {H δ x y : ℝ} (hH : 0 < H) (hd : 0 < δ)
    (hx : x ≤ H) (hy : 6*δ ≤ y) : decision H δ x y = 0 := by
  simp [decision,first_off hH hx,second_off hd hy]

end Critical.Shield
