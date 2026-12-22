import PaperAlignment.WaveTheta

/-! Sensitivity at scale b comparable to 1/N. The estimate is global
after clipping, including the event of a small empirical variance. -/
noncomputable section
namespace Critical.Waves
open PAM4D FixedMass MeasureTheory Readout Filter Topology
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000

private theorem log_le {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    Real.log x - Real.log y ≤ |x-y| := by
  have hx' : 0 < x := by linarith
  have hy' : 0 < y := by linarith
  rw [← Real.log_div hx'.ne' hy'.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hx' hy')).trans ?_
  rw [sub_le_iff_le_add,div_le_iff₀ hy']
  nlinarith [le_abs_self (x-y),abs_nonneg (x-y)]

theorem clock_lipschitz {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    |clock x - clock y| ≤ 2 * |x-y| := by
  have hlo := log_le hy hx
  rw [abs_sub_comm] at hlo
  unfold clock
  apply abs_le.mpr
  constructor <;> linarith [log_le hx hy, le_abs_self (x-y), neg_le_abs (x-y),
    abs_nonneg (x-y)]

theorem read_bound {v b p q a L : ℝ} (hL : 1 ≤ L) (hb : 0 < b)
    (hbl : 1 ≤ L*b) (ha : 1 ≤ a) (hp : |p| ≤ 2)
    (hx : 1 ≤ a*p/v) (hy : 1 ≤ a*q/b) :
    min 1 |clock (a*p/v) - clock (a*q/b)| ≤
        2*a*L*|p-q| + 8*a*L^2*|v-b| := by
  have hL' := zero_lt_one.trans_le hL
  have ha' := zero_lt_one.trans_le ha
  by_cases hv : b/2 ≤ v
  · have hv' : 0 < v := by linarith
    have h₁ : 1/b ≤ L := (div_le_iff₀ hb).mpr hbl
    have h₂ : 1/v ≤ 2*L := (div_le_iff₀ hv').mpr (by nlinarith)
    have ht : a*p/v-a*q/b = a*(1/b)*(p-q) + a*p*(1/v)*(1/b)*(b-v) := by
      field_simp
      ring
    refine (min_le_right _ _).trans ((clock_lipschitz hx hy).trans ?_)
    rw [ht]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    simp only [abs_mul,abs_of_pos ha', abs_of_pos (one_div_pos.mpr hb),
      abs_of_pos (one_div_pos.mpr hv'),abs_sub_comm b v]
    calc
      _ ≤ 2*(a*L*|p-q| + a*2*(2*L)*L*|v-b|) := by gcongr
      _ = _ := by ring
  · have h₁ : 1 ≤ 2*L*|v-b| := by nlinarith [neg_le_abs (v-b)]
    have h₂ : 2*L ≤ 8*a*L^2 := by
      calc
        _ ≤ 8*1*L^2 := by nlinarith
        _ ≤ _ := by gcongr
    exact (min_le_left _ _).trans ((h₁.trans
      (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _))).trans (le_add_of_nonneg_left (by positivity)))

theorem bound_shifted {v b p q a L s w : ℝ} (hL : 1 ≤ L) (hb : 0 < b)
    (hbl : 1 ≤ L*b) (ha : 1 ≤ a) (hp : |p| ≤ 2)
    (hx : 1 ≤ a*p/v) (hy : 1 ≤ a*q/b) :
    min 1 |clock (a*p/v) - s - w| ≤
        2*a*L*|p-q| + 8*a*L^2*|v-b| + |clock (a*q/b) - s - w| := by
  have hr := read_bound hL hb hbl ha hp hx hy
  rcases le_total 1 |clock (a*p/v) - clock (a*q/b)| with h|h
  · rw [min_eq_left h] at hr
    exact (min_le_left _ _).trans (hr.trans (le_add_of_nonneg_right (abs_nonneg _)))
  rw [min_eq_right h] at hr
  refine (min_le_right _ _).trans ?_
  have h₀ := abs_add_le (clock (a*p/v) - clock (a*q/b)) (clock (a*q/b) - s - w)
  rw [show clock (a*p/v) - clock (a*q/b) + (clock (a*q/b) - s - w) =
    clock (a*p/v) - s - w by ring] at h₀
  exact h₀.trans (add_le_add hr le_rfl)

end Critical.Waves
