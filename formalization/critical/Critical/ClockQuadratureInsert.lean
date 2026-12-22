import Critical.ClockQuadraturePerturb

/-! Gaussian first moments from a two-sided convexity estimate. -/
noncomputable section
namespace Critical.TwoLoop.Quadrature
open PAM4D FixedMass Modes
set_option maxHeartbeats 550000

variable {G D : KineticMatrix} {t v d h : ℝ}

def insertion (G D : KineticMatrix) (t v : ℝ) (k : Grid 4) :=
  arg D t k * gauss G t v k

theorem secant (G D : KineticMatrix) (t v h : ℝ) (k : Grid 4) :
    gauss G t v k - h*v*insertion G D t v k ≤ gauss (G+h • D) t v k := by
  have he : arg (G+h • D) t k = arg G t k+h*arg D t k := by
    simp only [arg,matrixForm,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,add_mul,
      Finset.sum_add_distrib,Finset.mul_sum,mul_add]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  unfold insertion gauss
  rw [he,mul_add,Real.exp_add]
  linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-v*(h*arg D t k)))
    (Real.exp_pos (-v*arg G t k)).le]

theorem insertion_sum (hd : 0 < d) (hv : 0 < v)
    (hl : Summable (gauss (G+(-d) • D) t v))
    (hr : Summable (gauss (G+d • D) t v)) : Summable (insertion G D t v) := by
  apply Summable.of_norm_bounded _ ((hl.add hr).div_const (d*v))
  intro k
  rw [Real.norm_eq_abs,le_div_iff₀ (by positivity)]
  have he : 0 ≤ gauss G t v k := (Real.exp_pos _).le
  have h₁ : 0 ≤ gauss (G+(-d) • D) t v k := (Real.exp_pos _).le
  have h₂ : 0 ≤ gauss (G+d • D) t v k := (Real.exp_pos _).le
  rcases le_total 0 (insertion G D t v k) with hn | hn
  · rw [abs_of_nonneg hn]
    linarith only [secant G D t v (-d) k,h₂,he]
  · rw [abs_of_nonpos hn]
    linarith only [secant G D t v d k,h₁,he]

private theorem secant_total (hg : 0 < Real.sqrt G.det)
    (hw : Summable (gauss G t v)) (hz : Summable (insertion G D t v))
    (ha : Summable (gauss (G+h • D) t v)) :
    total G t v - h*v*(wt G t * ∑' k, insertion G D t v k) ≤
      wt G t * ∑' k, gauss (G+h • D) t v k := by
  have he := (hw.sub (hz.mul_left (h*v))).tsum_le_tsum (secant G D t v h) ha
  change (∑' k, (gauss G t v k - h*v*insertion G D t v k)) ≤ _ at he
  rw [hw.tsum_sub (hz.mul_left _),tsum_mul_left] at he
  unfold total
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ wt G t by unfold wt; positivity)]

theorem inserted (hg : 0 < Real.sqrt G.det) (hG : matrixCube G (1/32))
    (hs : ∀ i j, G i j = G j i) (hD : ∀ i j, |D i j| ≤ 2)
    (hr : ∀ i j, D i j = D j i) (hd : 0 < d) (hd' : d ≤ 1/128)
    (ht : 0 < t) (hv : 0 < v) (hu : t*v ≤ d^4) :
    Summable (insertion G D t v) ∧
    |wt G t * (∑' k, insertion G D t v k) - κ*(G⁻¹*D).trace/(2*v^3)| ≤
      13000*d*(κ/v^3) := by
  have hG' : matrixCube G (1/8) := fun i j => (hG i j).trans (by norm_num)
  obtain ⟨hl,ha⟩ := perturbed_sum hg hG hs hD hr hd hd'
    (show |-d| ≤ d by simp [abs_of_pos hd]) ht hv hu
  obtain ⟨hr',hb⟩ := perturbed_sum hg hG hs hD hr hd hd'
    (show |d| ≤ d by rw [abs_of_pos hd]) ht hv hu
  have hz := insertion_sum hd hv hl hr'
  have hw := gaussian_sum hg hG' hs ht hv
  have hc := calibration hg hG' hs ht hv (sq_pos_of_pos hd)
    ((pow_le_pow_left₀ hd.le hd' 2).trans (by norm_num)) (by rwa [← pow_mul])
  refine ⟨hz,?_⟩
  apply le_of_mul_le_mul_left _ (mul_pos hd hv)
  rw [show (d*v)*|wt G t * (∑' k, insertion G D t v k) - κ*(G⁻¹*D).trace/(2*v^3)| =
       |d*v*(wt G t * ∑' k, insertion G D t v k) - d*(G⁻¹*D).trace/2*(κ/v^2)| by
        conv_lhs => lhs; rw [← abs_of_pos (mul_pos hd hv)]
        rw [← abs_mul,mul_sub]
        congr 2
        field_simp
        ring]
  rw [show d*v*(13000*d*(κ/v^3)) = 13000*d^2*(κ/v^2) by field_simp; ring,abs_le]
  constructor
  · linarith only [secant_total hg hw hz hr',(abs_le.mp hb).2,(abs_le.mp hc).1]
  · linarith only [secant_total hg hw hz hl,(abs_le.mp ha).2,(abs_le.mp hc).1]

end Critical.TwoLoop.Quadrature

