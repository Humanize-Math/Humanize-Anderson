import Critical.ShortPrice

/-! Exponential (rather than polynomial) payment before centering. -/
noncomputable section
namespace Critical.ShortTest
open Filter Topology
set_option maxHeartbeats 1300000

private theorem twice (x : ℝ) : Real.exp (2*x) = Real.exp x ^ 2 := by
  rw [two_mul,Real.exp_add,sq]

def comparisonRate (β b : ℝ) := min β (2*b-100*β)
def comparisonConstant (T C D : ℝ) := 2*T+(4*C+2)*T+2*D

theorem rate_pos {β b : ℝ} (hβ : 0 < β) (hb : 50*β < b) : 0 < comparisonRate β b :=
  lt_min hβ (by linarith)

theorem comparison_decay {β b C D T H A N : ℝ} (hβ : 0 < β)
    (hu : b ≤ 1) (hC : 0 ≤ C) (hD : 0 ≤ D) (hT : 0 ≤ T) (hn : 0 ≤ N)
    (hH : H ≤ Real.exp (100*β*N)) (hA : A ≤ Real.exp (100*β*N)) :
    let w := Real.exp (-b*N)
    let σ := Real.exp (-20*β*N)
    1/w^2 * ((σ/Real.exp (6*N)^2 + σ/Real.exp (6*N)^2)*T +
      (σ * (4 * Real.exp (2*(6*β)*N)) * (C * Real.exp (4*β*N)) + H + A)*(T*w^4)) +
      D*Real.exp (-β*N) * 2 ≤ comparisonConstant T C D * Real.exp (-comparisonRate β b*N) := by
  intro w σ
  have hw : 0 < w := Real.exp_pos _
  let W := Real.exp (100*β*N)
  have hc : comparisonRate β b ≤ β := min_le_left _ _
  have hc' : comparisonRate β b ≤ 2*b-100*β := min_le_right _ _
  have hs : σ * (4 * Real.exp (2*(6*β)*N)) * (C * Real.exp (4*β*N)) ≤ 4*C*W := by
    have hh : Real.exp (-4*β*N) ≤ W :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hn)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hh (by positivity))
    rw [show -4*β*N = -20*β*N + (2*(6*β)*N + 4*β*N) by ring,Real.exp_add,Real.exp_add]
    unfold σ
    ring
  have he : σ / Real.exp (6*N)^2 / w^2 ≤ Real.exp (-comparisonRate β b*N) := by
    unfold w σ
    rw [← twice,← twice,← Real.exp_sub,← Real.exp_sub,Real.exp_le_exp,
      show -20*β*N - 2*(6*N) - 2*(-b*N) = (-20*β-12+2*b)*N by ring]
    exact mul_le_mul_of_nonneg_right (by linarith only [hβ,hc,hu]) hn
  have he' : W*w^2 ≤ Real.exp (-comparisonRate β b*N) := by
    unfold w W
    rw [← twice,← Real.exp_add,Real.exp_le_exp,
      show 100*β*N + 2*(-b*N) = (100*β - 2*b)*N by ring]
    exact mul_le_mul_of_nonneg_right (by linarith only [hc']) hn
  have hn' : Real.exp (-β*N) ≤ Real.exp (-comparisonRate β b*N) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hc) hn)
  have h₁ := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*T by positivity)
  have h₂ := mul_le_mul_of_nonneg_left he' (show 0 ≤ (4*C+2)*T by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hn' (show 0 ≤ 2*D by positivity)
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (add_le_add (add_le_add hs hH) hA) (by positivity)))
      (by positivity)) le_rfl).trans ?_
  unfold comparisonConstant
  conv_rhs => rw [add_mul,add_mul]
  refine le_trans ?_ (add_le_add (add_le_add h₁ h₂) h₃)
  unfold W
  field_simp
  exact le_of_eq (by ring)

end Critical.ShortTest
