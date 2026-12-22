import Critical.TensorMatrix

/-! Changing the screening matrix at fixed physical radius. The scalar
comparison uses the time derivative of the screening multiplier only
between times t and t times the ratio of the two frequencies. -/
noncomputable section
namespace Critical.Screen
open PAM4D FixedMass Modes
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 260000

private theorem scalar {x r t : ℝ} (hx : 0 < x) (ht : 0 < t) (hr : 1/2 ≤ r) :
    |correctionSymbol t (r*x) - correctionSymbol t x| ≤ 16*|r-1|/t := by
  have hr' : 0 < r := by linarith only [hr]
  have hm := mul_pos ht hr'
  have hh : t/2 ≤ t*r := by linarith only [mul_le_mul_of_nonneg_left hr ht.le]
  have he : correctionSymbol t (r*x) = r*correctionSymbol (t*r) x := by
    rw [correctionSymbol,correctionSymbol,← mul_assoc,← mul_div_assoc]
  have hs := correctionSymbol_norm_sub_le hx (half_pos ht) hh (half_le_self ht.le)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, show t*r-t = t*(r-1) by ring, abs_mul,
    abs_of_pos ht] at hs
  refine le_trans ?_ (hs.trans_eq (by field_simp; ring))
  rcases le_total r 1 with h|h
  · have hc := corr_antitone ht (mul_pos hr' hx) (mul_le_of_le_one_left hx.le h)
    rw [abs_of_nonneg (sub_nonneg.mpr hc),he]
    exact (sub_le_sub (mul_le_of_le_one_left
      (correctionSymbol_pos hm hx).le h) le_rfl).trans (le_abs_self _)
  · have hc := corr_antitone ht hx (le_mul_of_one_le_left hx.le h)
    rw [abs_of_nonpos (sub_nonpos.mpr hc),he]
    exact (neg_le_neg (sub_le_sub (le_mul_of_one_le_left
      (correctionSymbol_pos hm hx).le h) le_rfl)).trans (neg_le_abs _)

theorem corr_matrix_norm {G : KineticMatrix} (hG : matrixCube G (1/8))
    {ε t : ℝ} (he : 0 ≤ ε) (h : matrixCube G ε) (ht : 0 < t) :
    ‖corr (matrixHeat G hG) t - freeCorrection 1 t zero_lt_one ht‖ ≤ 64*ε/t := by
  let b (k : Grid 4) : ℂ := ↑(correctionSymbol t (matrixSymbol G k) -
    correctionSymbol t (massiveFrequency 1 k))
  have hc : 0 ≤ 64*ε/t := by positivity
  have hb (k) : ‖b k‖ ≤ 64*ε/t := by
    have hx := massiveFrequency_pos zero_lt_one k
    let r := matrixSymbol G k / massiveFrequency 1 k
    have hr : 1/2 ≤ r := by unfold r; linarith only [(abs_le.mp (hG.ratio k)).1]
    have hh : |r-1| ≤ 4*ε := by
      unfold r
      rw [div_sub_one hx.ne',abs_div,abs_of_pos hx,div_le_iff₀ hx]
      apply (h.bound he k).trans
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
    have hs := scalar hx ht hr
    rw [show r * massiveFrequency 1 k = matrixSymbol G k from div_mul_cancel₀ _ hx.ne'] at hs
    unfold b
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hs.trans (div_le_div_of_nonneg_right (by linarith only [hh]) ht.le)
  have hf : corr (matrixHeat G hG) t - freeCorrection 1 t zero_lt_one ht =
      torusFourierMultiplier b hc hb := by
    ext u : 1
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    simp only [ContinuousLinearMap.sub_apply,map_sub,lp.coeFn_sub,Pi.sub_apply,
      torusFourierMultiplier_repr,corr_repr _ ht,freeCorrection_repr,b,
      Complex.ofReal_sub,sub_mul,matrixHeat]
  rw [hf]
  exact torusFourierMultiplier_norm_le _ _ _

end Critical.Screen

