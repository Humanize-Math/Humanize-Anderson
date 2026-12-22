import PaperAlignment.ShapeQuartic
import PaperAlignment.FiniteError

/-! Shape derivatives are evaluated on a single polynomial extension through
both endpoints.  Constants in the estimates below do not depend on the
subdivision of the segment. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart.Mixing
open Filter MeasureTheory Set Metric PAM4D FixedMass Modes
open scoped Topology ContDiff
set_option maxHeartbeats 480000
variable (m n : UnitTorusMollifier) {t a b : ℝ} {Q : Entries}

def change (i : Fin 5) (t : ℝ) : ℝ := deriv (fun s => weight s i) t

def polynomial (u : Fin 5 → ℝ) (t : ℝ) : ℝ := ∑ i, weight t i * u i

def slope (u : Fin 5 → ℝ) (t : ℝ) : ℝ := ∑ i, change i t * u i

theorem polynomial_deriv (u : Fin 5 → ℝ) (t : ℝ) :
    HasDerivAt (polynomial u) (slope u t) t := by
  unfold polynomial slope
  exact HasDerivAt.sum (fun i _ =>
    (((weight_smooth i).differentiable (by simp)) t).hasDerivAt.mul_const (u i))

theorem change_sum (t : ℝ) : ∑ i, change i t = 0 := by
  have he := polynomial_deriv (fun _ => 1) t
  unfold polynomial slope at he
  simp only [mul_one,weight_sum] at he
  exact he.unique (hasDerivAt_const _ _)

theorem change_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ t ∈ Icc (0:ℝ) 1, ∑ i, |change i t| ≤ K := by
  let f (t : ℝ) := ∑ i, |change i t|
  have h : Continuous f := continuous_finset_sum _ (fun i _ =>
    ((weight_smooth i).continuous_deriv (by simp)).abs)
  obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) h.continuousOn
  exact ⟨max 1 (f x), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun _ ht => (hx ht).trans (le_max_right _ _)⟩

theorem slope_bound {u v : Fin 5 → ℝ} {c K E : ℝ}
    (hw : ∑ i, |change i t| ≤ K) (hE : 0 ≤ E)
    (hu : ∀ i, |u i - c - v i| ≤ E) : |slope u t - slope v t| ≤ K * E := by
  have he : slope u t - slope v t = ∑ i, change i t * (u i - c - v i) := by
    simp only [slope,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,change_sum,zero_mul,sub_zero]
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hw hE)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hu i) (abs_nonneg _))

/-- The factor on the right is the length of this piece, with no endpoint loss. -/
theorem step_bound {u v : Fin 5 → ℝ} {E : ℝ}
    (hs : ∀ t ∈ Icc (0:ℝ) 1, |slope u t - slope v t| ≤ E)
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) (hab : a ≤ b) :
    |(polynomial u b - polynomial v b) - (polynomial u a - polynomial v a)| ≤ E * (b-a) := by
  rw [← Real.norm_eq_abs]
  exact norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun t => polynomial u t - polynomial v t) (f' := fun t => slope u t - slope v t)
    (fun t _ => ((polynomial_deriv u t).sub (polynomial_deriv v t)).hasDerivWithinAt)
    (fun t ht => by rw [Real.norm_eq_abs]; exact hs _ ⟨ha.1.trans ht.1,ht.2.le.trans hb.2⟩)
    b ⟨hab,le_rfl⟩

def finiteNodes (Q : Entries) : Fin 5 → ℝ := fun i => B (sample m n i) Q

def finiteSpeed (Q : Entries) (t : ℝ) : ℝ := slope (finiteNodes m n Q) t

theorem finite_value (ht : t ∈ Icc (0:ℝ) 1) (hQ : Q ∈ interior) :
    B (segment m n t ht) Q = polynomial (finiteNodes m n Q) t := by
  simp only [B,finiteNodes,polynomial,at_constant m n ht hQ,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem finite_deriv (Q : Entries) (t : ℝ) :
    HasDerivAt (polynomial (finiteNodes m n Q)) (finiteSpeed m n Q t) t :=
  polynomial_deriv _ _

theorem correction_deriv (Q : Entries) (t : ℝ) :
    HasDerivAt (fun s => extend m n s Q) (-finiteSpeed m n Q t / d Q) t := by
  have he := polynomial_deriv (fun i => C (sample m n i) Q) t
  convert he using 1
  simp only [slope,C,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,change_sum,zero_mul,
    zero_sub,← mul_div_assoc,← Finset.sum_div,finiteSpeed,finiteNodes,neg_div,zero_div]

end Critical.TwoLoop.Return.FinitePart.Mixing
end
