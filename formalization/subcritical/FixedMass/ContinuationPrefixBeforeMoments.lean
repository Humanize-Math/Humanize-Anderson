import FixedMass.ContinuationMeanPrefix

/-! The estimates available before the moment bootstrap is called on
the current clock prefix. -/

open Set

noncomputable section
namespace FixedMass

theorem continuation_rough_at_left_of_history (d : ContinuationData)
    (hInit : d.StrictRough (d.tailBefore 0 0))
    (hNext : ∀ i, d.tailBefore (i+1) 0 = d.tailDuringJump i 1)
    {i : ℕ} (hHistory : d.History i) :
    d.Rough (d.tailBefore i 0) := by
  cases i with
  | zero => exact d.rough_of_strict hInit
  | succ j =>
    rw [hNext j]
    exact (hHistory j (Nat.lt_succ_self j)).2.2 1 ⟨zero_le_one,le_rfl⟩

theorem continuation_tail_at_threshold_of_prefix (d : ContinuationData)
    {z weakLower weakRate c : ℝ} (hz : z ∈ Icc d.zMin d.zMax) (hWeakLower : weakLower ≤ z)
    (hL : 0 ≤ d.logScale) (hc : c ≤ d.tailConstant) (hc' : c ≤ weakRate)
    (hWeak : ∀ j v, d.weakBefore j v → ∀ w ≥ weakLower,
      d.tailBefore j v w ≤ Real.exp (-(weakRate*d.logScale*w^2)))
    {i : ℕ} {u : ℝ} (hHistory : d.History i)
    (hCurrent : ∀ v ∈ Icc (0:ℝ) u, d.weakBefore i v) :
    ∀ j ≤ i, ∀ v ∈ Icc (0:ℝ) (if j=i then u else 1),
      d.tailBefore j v z ≤ Real.exp (-(c*d.logScale*z^2)) := by
  intro j hj v hv
  have hRate {a : ℝ} (hh : c ≤ a) : Real.exp (-(a*d.logScale*z^2)) ≤ Real.exp (-(c*d.logScale*z^2)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hh hL) (sq_nonneg _)))
  by_cases he : j=i
  · subst j
    rw [if_pos rfl] at hv
    exact (hWeak i v (hCurrent v hv) z hWeakLower).trans (hRate hc')
  · rw [if_neg he] at hv
    have h := (hHistory j (lt_of_le_of_ne hj he)).1 v hv z hz
    exact h.trans (by simpa only [ContinuationData.roughBound,neg_mul] using hRate hc)

theorem exists_parameter_of_mem_clock_interval {a b u s : ℝ}
    (hab : a ≤ b) (hu : 0 ≤ u) (hs : s ∈ Icc a (a+(b-a)*u)) :
    ∃ v ∈ Icc (0:ℝ) u, a+(b-a)*v=s := by
  rcases lt_or_eq_of_le hab with h | rfl
  · have hba := sub_pos.mpr h
    refine ⟨(s-a)/(b-a),⟨div_nonneg (sub_nonneg.mpr hs.1) hba.le,?_⟩,?_⟩
    · apply (div_le_iff₀ hba).2
      have h := hs.2
      linarith
    · rw [mul_comm (b-a),div_mul_cancel₀ _ hba.ne']
      ring
  · have he : s=a := le_antisymm (by simpa only [sub_self,zero_mul,add_zero] using hs.2) hs.1
    exact ⟨0,⟨le_rfl,hu⟩,by simpa only [mul_zero,add_zero] using he.symm⟩

end FixedMass
