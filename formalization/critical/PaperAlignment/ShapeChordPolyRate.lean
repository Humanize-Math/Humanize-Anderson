import PaperAlignment.ShapeChordSextic

/-! Differentiate the seven-node interpolation at any point, endpoints
included. A constant is freely subtracted from all node prices. -/
noncomputable section
namespace Critical.Shield.Method.Vary.ShapeGauges.Six
open Filter MeasureTheory Set PAM4D FixedMass Modes
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 600000

def rate (f : ℝ → ℝ) (t : ℝ) := ∑ i, slope i t * f (point i)

def blend (f : ℝ → ℝ) (t : ℝ) := ∑ i, weight t i * f (point i)

theorem change (f : ℝ → ℝ) (t : ℝ) :
    HasDerivAt (blend f) (rate f t) t := by
  unfold blend rate slope
  exact HasDerivAt.sum (fun i _ =>
    (((smooth i).differentiable (by simp)) t).hasDerivAt.mul_const (f (point i)))

theorem within {f : ℝ → ℝ} (hf : ∀ t ∈ Icc (0:ℝ) 1, f t = blend f t)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt f (rate f t) (Icc 0 1) t :=
  (change f t).hasDerivWithinAt.congr hf (hf t ht)

theorem slope_sum (t : ℝ) : ∑ i, slope i t = 0 := by
  have he : blend (fun _ => 1) = fun _ => 1 := by
    funext x
    simpa [blend] using monomial x 0
  have hv := change (fun _ => 1) t
  rw [he] at hv
  simpa [rate] using hv.unique (hasDerivAt_const _ _)

theorem rate_bound {V M Z : ℝ → ℝ} {a b d K R t : ℝ}
    (hw : ∑ i, |slope i t| ≤ K) (hR : 0 ≤ R)
    (hu : ∀ i, |V (point i) - (d+a*Z (point i)+b*M (point i))| ≤ R) :
    |rate V t - (a*rate Z t+b*rate M t)| ≤ K*R := by
  have he : rate V t - (a*rate Z t+b*rate M t) =
      ∑ i, slope i t * (V (point i) - (d+a*Z (point i)+b*M (point i))) := by
    simp only [rate,mul_add,mul_sub,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      ← Finset.sum_mul,slope_sum,zero_mul,zero_add]
    simp only [Finset.mul_sum,mul_left_comm a,mul_left_comm b]
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hw hR)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hu i) (abs_nonneg _))

end Critical.Shield.Method.Vary.ShapeGauges.Six
end