import Critical.LinearPath
import Critical.LinearDerivative

/-! Section 8. Integrate the residual of the moving measurement
variation over one logarithmic arc, before charging the jump at its
right endpoint. The argument includes arcs of length zero. -/
noncomputable section
namespace Critical.LinearFlow.Path
open Set MeasureTheory
set_option maxHeartbeats 440000

variable {p : Path} {j : ℕ}

theorem rate_continuous (hj : j < p.n) :
    ContinuousOn (fun t => rate p.d p.e (p.b j t) (p.v j t) (p.R j t) (p.S j t))
      (Icc (p.time j) (p.time (j+1))) := by
  have hb := HasDerivAt.continuousOn (p.ordinary j hj)
  have hv := HasDerivAt.continuousOn (p.tangent j hj)
  obtain ⟨hr,hs⟩ := p.regular j hj
  have h₁ (t : ℝ) (ht : t ∈ Icc (p.time j) (p.time (j+1))) :
      p.d * (p.b j t)^2 ≠ 0 :=
    (mul_pos p.drift (sq_pos_of_pos (p.variance j hj t ht).1)).ne'
  have h₂ (t : ℝ) (ht : t ∈ Icc (p.time j) (p.time (j+1))) :
      p.d * (p.b j t)^3 ≠ 0 :=
    (mul_pos p.drift (pow_pos (p.variance j hj t ht).1 _)).ne'
  have h₃ (t : ℝ) (ht : t ∈ Icc (p.time j) (p.time (j+1))) :
      p.d^2 * (p.b j t)^2 ≠ 0 :=
    (mul_pos (sq_pos_of_pos p.drift) (sq_pos_of_pos (p.variance j hj t ht).1)).ne'
  exact ((hs.neg.div (continuousOn_const.mul (hb.pow 2)) h₁).add
    (((continuousOn_const.mul hv).mul hr).div (continuousOn_const.mul (hb.pow 3)) h₂)).add
      ((continuousOn_const.mul hr).div (continuousOn_const.mul (hb.pow 2)) h₃)

theorem arc {K : ℝ} (hj : j < p.n) (hK : 1 ≤ K) (hi : 1/p.d ≤ K) (he : |p.e| ≤ K)
    (hb : ∀ t ∈ Icc (p.time j) (p.time (j+1)), 1/p.b j t ≤ K/p.q)
    (hv : ∀ t ∈ Icc (p.time j) (p.time (j+1)), |p.v j t| ≤ K*p.q) :
    |variation p.d p.e (p.b j (p.time (j+1))) (p.v j (p.time (j+1))) -
      variation p.d p.e (p.X j) (p.V j)| ≤ 4*K^6*p.smooth j/p.q^2 := by
  have ho := p.order j hj
  have hc := rate_continuous hj
  have hd : ∀ t ∈ uIcc (p.time j) (p.time (j+1)), HasDerivAt
      (fun s => variation p.d p.e (p.b j s) (p.v j s))
      (rate p.d p.e (p.b j t) (p.v j t) (p.R j t) (p.S j t)) t := by
    rw [uIcc_of_le ho]
    intro t ht
    exact variation_deriv p.drift (p.variance j hj t ht).1
      (p.ordinary j hj t ht) (p.tangent j hj t ht)
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc ho)
  rw [X,V,← hh,← div_mul_eq_mul_div,smooth,← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs ho).trans
    (intervalIntegral.integral_mono_on ho (hc.abs.intervalIntegrable_of_Icc ho)
      ((p.integrable hj).const_mul _) ?_)
  intro t ht
  rw [div_mul_eq_mul_div]
  refine (variation_bound hK p.drift hi he p.positive (p.variance j hj t ht).1
    (hb t ht) (hv t ht)).trans ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK (show 5 ≤ 6 by decide)) (by norm_num))
      (add_nonneg (abs_nonneg _) (abs_nonneg _))) (sq_nonneg _)

end Critical.LinearFlow.Path

