import Critical.OriginCancel

/-! From remainder estimates in the differentiated cubic expansion
to the scalar matching hypotheses. The covariance estimate is only
used along the exact mass constraint. -/
noncomputable section
namespace Critical.Tangent.Origin
open Filter Topology
set_option maxHeartbeats 370000

variable {N A L θ g t C H J ℓ M d w a : ℝ}

open Match
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f b : Row E} {p : Terms}

structure Remainders (p : Terms) (f b : Row E) (C t g ℓ : ℝ) : Prop where
  inverse : |f (0,1,0,0)+1| ≤ 1/20
  mass : ∀ a w, |a| ≤ 2*C*(g*ℓ^2)^2 → |w| ≤ (2+C)*(g^2)^2 →
    |f (1,a,w,0)-p.drift g a w| ≤ t^2*(g*ℓ^2)^4
  covariance : ∀ a w, |a| ≤ 2*C*(g*ℓ^2)^2 → |w| ≤ (2+C)*(g^2)^2 →
    f (1,a,w,0) = 0 →
    |b (1,a,w,0)-p.variance g a w| ≤ t^2*(g*ℓ^2)^5

namespace Remainders
open Terms
variable (h : Remainders p f b C t g ℓ) (hp : p.Bounds C t g ℓ d) (hs : Small t g ℓ)
include h hp hs

theorem response (hw : |w| ≤ (2+C)*(g^2)^2) :
    |f (1,0,w,0)| ≤ C*(g*ℓ^2)^2 := by
  have hc : 0 ≤ C := by linarith only [hp.large]
  have ha := (h.mass 0 w (by rw [abs_zero]; positivity) hw).trans (err_mass hs)
  have he : g^2*(t^2)⁻¹ ≤ (g*ℓ^2)^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left ((inv_le_one_of_one_le₀ (one_le_pow₀ hs.unit)).trans
      (one_le_pow₀ (one_le_pow₀ hs.lower))) (sq_nonneg _)
  have hd := drift_size hp hs hw
  have hi := abs_sub_le (f (1,0,w,0)) (p.drift g 0 w) 0
  rw [sub_zero,sub_zero] at hi
  linarith only [hi,ha,he,hd,sq_nonneg (g*ℓ^2),mul_le_mul_of_nonneg_right hp.large (sq_nonneg (g*ℓ^2))]

theorem matched (ha : |a| ≤ 2*C*(g*ℓ^2)^2) (hw : |w| ≤ (2+C)*(g^2)^2)
    (hf : f (1,a,w,0) = 0) :
    |b (1,a,w,0)-(w+d*(g^2)^2)| ≤ C*(g^2)^2*(t^2)⁻¹ := by
  have he := (h.mass a w ha hw).trans (err_mass hs)
  rw [hf,zero_sub,abs_neg] at he
  have hd := (h.covariance a w ha hw hf).trans (err_cov hs)
  have ht := moving_weight hp hs hw
  have hm := correction hp hs hw he
  have hj : |(g^2)^2*(p.jetB-d)| ≤ C/2*((g^2)^2*(t^2)⁻¹) := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left hp.jetB (sq_nonneg _)).trans_eq (by ring)
  refine (abs_sub_le _ (p.variance g a w) _).trans ?_
  rw [show p.variance g a w - (w+d*(g^2)^2) =
    (2*g^2*w*p.B+(g^2)^2*(p.jetB-d)) + 4*p.zero*(w*p.linear g + g^2*p.drift g a w)
    by rw [Terms.variance]; ring]
  refine (add_le_add hd ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add ht hj)) hm))).trans ?_
  have h₀ : 0 ≤ (g^2)^2*(t^2)⁻¹ := by positivity
  linarith only [h₀,mul_le_mul_of_nonneg_right hp.large h₀]

theorem leading (hn : 0 < N) (ht : t = root N) :
    Leading f b C d N g (g*ℓ^2) := by
  refine ⟨h.inverse,fun _ hw => response h hp hs hw,?_⟩
  intro a w ha hw hf
  rw [← square hn,← ht]
  exact matched h hp hs ha hw hf

end Remainders

end Critical.Tangent.Origin
