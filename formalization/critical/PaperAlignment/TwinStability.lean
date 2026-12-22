import PaperAlignment.WaveClockShift

/-! A deterministic error estimate for changing both coordinates in the
independent-copy test, including the cost of removing its truncation. -/
noncomputable section
namespace Critical.Twin
open PAM4D FixedMass MeasureTheory Readout Filter Topology Waves Modes
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 430000

def slack (D δ N : ℝ) := |D| * N^(-δ)+4/N+64*N^(-(1/2):ℝ)

theorem slack_zero (D : ℝ) {δ : ℝ} (hd : 0 < δ) :
    Tendsto (fun k => slack D δ (scale k)) atTop (𝓝 0) := by
  have ha := ((tendsto_rpow_neg_atTop hd).comp scale_tendsto).const_mul |D|
  have hb := (tendsto_inv_atTop_zero.comp scale_tendsto).const_mul (4:ℝ)
  have hc := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).comp
    scale_tendsto).const_mul (64:ℝ)
  simpa only [slack,div_eq_mul_inv,Function.comp_apply,mul_zero,add_zero] using
    (ha.add hb).add hc

theorem upper {b v N d A : ℝ} (hn : 1 ≤ N) (hd : d ≤ 1) (hb : b ≤ A/N)
    (hv : |v-b| ≤ d/N^2) : v ≤ (A+1)/N := by
  have hn' := zero_lt_one.trans_le hn
  have hh : d/N^2 ≤ 1/N := by
    rw [div_le_div_iff₀ (by positivity) hn']
    nlinarith [mul_le_mul_of_nonneg_right hd hn'.le]
  rw [add_div]
  linarith [abs_le.mp hv]

theorem stability {G H F : Four} {b v f N D δ A : ℝ}
    (hn : 1 ≤ N) (hu : slack D δ N ≤ 1/100)
    (hH : matrixCube H (1/64)) (hl : 1/(9*N) ≤ b) (hb : b ≤ 1/2) (ha : b ≤ A/N)
    (hg : ∀ i j, |F i j-H i j| ≤ |D| * N^(-δ)/N)
    (hv : |f-b| ≤ |D| * N^(-δ)/N^2)
    (hg' : ∀ i j, |G i j-F i j| ≤ 4/N^3)
    (hv' : |v-f| ≤ 4/N^3+64*N^(-(5/2):ℝ)) :
    matrixCube G (1/32) ∧ 1/(18*N) ≤ v ∧ v ≤ (A+1)/N ∧ 1 ≤ centerClock G v ∧
    |clock (centerClock G v) - clock (centerClock H b)| ≤ shiftPrice 1 * slack D δ N := by
  have hn' := zero_lt_one.trans_le hn
  have hd : 0 ≤ slack D δ N := by unfold slack; positivity
  have hg₀ : ∀ i j, |G i j-H i j| ≤ slack D δ N/N := by
    intro i j
    refine (abs_sub_le _ (F i j) _).trans ((add_le_add (hg' i j) (hg i j)).trans ?_)
    have hh : 4/N^3 ≤ (4/N)/N := by
      rw [div_div,← sq]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ hn (by decide))
    unfold slack
    rw [add_div,add_div]
    linarith only [hh,show 0 ≤ 64*N^(-(1/2):ℝ)/N by positivity]
  have hv₀ : |v-b| ≤ slack D δ N/N^2 := by
    refine (abs_sub_le _ f _).trans ((add_le_add hv' hv).trans_eq ?_)
    have hh : N^(-(5/2):ℝ) = N^(-(1/2):ℝ)/N^2 := by
      rw [← Real.rpow_natCast,← Real.rpow_sub hn']
      congr 1
      norm_num
    rw [hh]
    unfold slack
    field_simp
    ring
  obtain ⟨hG,ht,hc⟩ := shift_read hn hd hu hH hl hb hg₀ hv₀
  refine ⟨hG,?_,upper hn (by linarith : slack D δ N ≤ 1) ha hv₀,ht,?_⟩
  · have hh : slack D δ N/N^2 ≤ 1/(18*N) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hu hn'.le]
    have he : 1/(9*N) = 2*(1/(18*N)) := by field_simp; ring
    linarith only [hl,he,hh,abs_le.mp hv₀]
  simpa only [shiftPrice,abs_one,mul_one] using hc

end Critical.Twin
end
