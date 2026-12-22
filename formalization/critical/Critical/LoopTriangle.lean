import Mathlib.Analysis.SpecialFunctions.Integrals

/-! For heat times measured in units of ε² the two time integrals
on [0,T]² have triangular density. The argument f already includes
one factor of time. This convention removes the singularity at zero. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set
open scoped Topology
set_option maxHeartbeats 260000
variable {T U K D : ℝ} {f g : ℝ → ℝ}

def tilt (T t : ℝ) := 2*T/t-1

def triangle (f : ℝ → ℝ) (T : ℝ) :=
  (∫ t in (0:ℝ)..T, f t) + ∫ t in T..2*T, f t * tilt T t

theorem tilt_bounds (ht : 0 < T) {t : ℝ} (h : t ∈ Icc T (2*T)) :
    0 ≤ tilt T t ∧ tilt T t ≤ 1 := by
  have hp := ht.trans_le h.1
  unfold tilt
  exact ⟨sub_nonneg.mpr ((one_le_div hp).mpr h.2),
    sub_le_iff_le_add.mpr ((div_le_iff₀ hp).mpr (by linarith only [h.1]))⟩

theorem tilt_cont (ht : 0 < T) : ContinuousOn (tilt T) (uIcc T (2*T)) := by
  rw [uIcc_of_le (by linarith only [ht])]
  exact (continuousOn_const.div continuousOn_id (fun _ hx => (ht.trans_le hx.1).ne')).sub
    continuousOn_const

theorem subinterval (ht : 0 < T) (hf : IntervalIntegrable f volume 0 (2*T)) :
    IntervalIntegrable f volume 0 T ∧ IntervalIntegrable (fun t => f t * tilt T t) volume T (2*T) := by
  have h := show T ≤ 2*T by linarith
  constructor
  · apply hf.mono_set
    rw [uIcc_of_le ht.le,uIcc_of_le (ht.le.trans h)]
    exact Icc_subset_Icc le_rfl h
  apply IntervalIntegrable.mul_continuousOn _ (tilt_cont ht)
  apply hf.mono_set
  rw [uIcc_of_le h,uIcc_of_le (ht.le.trans h)]
  exact Icc_subset_Icc ht.le le_rfl

theorem triangle_compare (ht : 0 < T)
    (hf : IntervalIntegrable f volume 0 (2*T)) (hg : IntervalIntegrable g volume 0 (2*T))
    (he : ∀ t ∈ Ioc 0 (2*T), |f t - g t| ≤ D) :
    |triangle f T - triangle g T| ≤ 2*D*T := by
  obtain ⟨ha,hb⟩ := subinterval ht hf
  obtain ⟨hc,hd⟩ := subinterval ht hg
  have h := show T ≤ 2*T by linarith
  unfold triangle
  rw [add_sub_add_comm,← intervalIntegral.integral_sub ha hc,
    ← intervalIntegral.integral_sub hb hd]
  refine (abs_add_le _ _).trans ?_
  rw [show 2*D*T = D*|T-0| + D*|2*T-T| by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.le),abs_of_nonneg (sub_nonneg.mpr h)]
    ring]
  simp only [← Real.norm_eq_abs]
  apply add_le_add <;> apply intervalIntegral.norm_integral_le_of_norm_le_const
  · rw [uIoc_of_le ht.le]
    intro t ht'
    exact (Real.norm_eq_abs _).trans_le (he t ⟨ht'.1,ht'.2.trans h⟩)
  rw [uIoc_of_le h]
  intro t ht'
  obtain ⟨hl,hu⟩ := tilt_bounds ht (t := t) ⟨ht'.1.le,ht'.2⟩
  rw [Real.norm_eq_abs,← sub_mul,abs_mul,abs_of_nonneg hl]
  exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans (he t ⟨ht.trans ht'.1,ht'.2⟩)

end Critical.TwoLoop.Return
