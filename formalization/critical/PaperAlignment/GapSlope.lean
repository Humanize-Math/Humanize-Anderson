import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.MeanValue
import Critical.AlarmScalePeel

/-! Uniform bounds for mixed second differences imply ordinary
differentiability on every line, with a quadratic Taylor bound. -/
noncomputable section
namespace Critical.Shield.Endpoint
open MeasureTheory Filter Set
open scoped NNReal Topology
set_option maxHeartbeats 1300000

def quot (f : ℝ → ℂ) (x h : ℝ) := h⁻¹ • (f (x+h)-f x)

theorem slope_limit {f : ℝ → ℂ} {A B C : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (h₀ : ∀ x, ‖f x‖ ≤ A)
    (h₁ : ∀ x h, |h| ≤ 1 → ‖quot f x h‖ ≤ B)
    (h₂ : ∀ x h, |h| ≤ 1 → ∀ t, |t| ≤ 1 →
      ‖t⁻¹ • (quot f (x+t) h - quot f x h)‖ ≤ C) :
    Differentiable ℝ f := by
  have hf : LipschitzWith (⟨B+2*A,by positivity⟩ : ℝ≥0) f := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    change dist (f x) (f y) ≤ (B+2*A)*dist x y
    by_cases h : dist x y ≤ 1
    · by_cases he : x = y
      · simp [he]
      have hxy : 0 < |x-y| := abs_pos.mpr (sub_ne_zero.mpr he)
      rw [Real.dist_eq] at h ⊢
      have hh := h₁ y (x-y) h
      rw [quot,norm_smul,Real.norm_eq_abs,abs_inv,add_sub_cancel,
        inv_mul_le_iff₀ hxy,mul_comm] at hh
      rw [dist_eq_norm]
      exact hh.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity)) hxy.le)
    · rw [dist_eq_norm]
      refine (norm_sub_le _ _).trans ((add_le_add (h₀ x) (h₀ y)).trans ?_)
      exact (by linarith : A+A ≤ B+2*A).trans
        (le_mul_of_one_le_right (by positivity) (le_of_not_ge h))
  have hd := Measure.dense_of_ae hf.ae_differentiableAt_real
  intro x
  have close (h t : ℝ) (hh : |h| ≤ 1) (ht : |t| ≤ 1) :
      dist (quot f x h) (quot f (x+t) h) ≤ |t| * C := by
    by_cases e : t = 0
    · simp [e]
    have he := h₂ x h hh t ht
    rw [norm_smul,Real.norm_eq_abs,abs_inv,inv_mul_le_iff₀ (abs_pos.mpr e)] at he
    rw [dist_comm,dist_eq_norm]
    exact he
  have hq : Cauchy ((𝓝[≠] (0:ℝ)).map (quot f x)) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε he => ?_⟩
    obtain ⟨y,hy,hxy⟩ := hd.exists_dist_lt x
      (show 0 < min 1 (ε/4/(C+1)) by positivity)
    have hdist : |y-x| < min 1 (ε/4/(C+1)) := by
      rwa [← Real.dist_eq,dist_comm]
    have h₃ : |y-x| * C < ε/4 := by
      have hh := (lt_div_iff₀ (by positivity : 0 < C+1)).mp (lt_min_iff.mp hdist).2
      linarith only [hh,abs_nonneg (y-x)]
    have hy' : DifferentiableAt ℝ f y := hy
    refine ⟨Metric.ball (deriv f y) (ε/2),?_,fun a ha b hb => ?_⟩
    · change ∀ᶠ h in 𝓝[≠] (0:ℝ), quot f x h ∈ Metric.ball (deriv f y) (ε/2)
      have ht : ∀ᶠ h in 𝓝[≠] (0:ℝ), |h| ≤ 1 := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℝ) zero_lt_one)]
          with h hh
        simpa only [Real.dist_eq,sub_zero] using (Metric.mem_ball.mp hh).le
      filter_upwards [ht,Metric.tendsto_nhds.mp hy'.hasDerivAt.tendsto_slope_zero _
        (show 0 < ε/4 by positivity)] with h hh hh'
      have hi := close h (y-x) hh (lt_min_iff.mp hdist).1.le
      rw [add_sub_cancel] at hi
      apply Metric.mem_ball.mpr
      exact (dist_triangle _ (quot f y h) _).trans_lt ((add_lt_add
        (hi.trans_lt h₃) hh').trans_le (by linarith))
    · exact (dist_triangle_right a b (deriv f y)).trans_lt
        ((add_lt_add (Metric.mem_ball.mp ha) (Metric.mem_ball.mp hb)).trans_eq (by ring))
  obtain ⟨v,hv⟩ := cauchy_map_iff_exists_tendsto.mp hq
  exact (hasDerivAt_iff_tendsto_slope_zero.mpr hv).differentiableAt

end Critical.Shield.Endpoint