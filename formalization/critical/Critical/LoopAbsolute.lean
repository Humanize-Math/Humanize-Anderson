import Critical.LoopTonelli

/-! Termwise time integration for signed frequencies dominated on
the entire triangular interval by a summable family. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set
open scoped Topology
set_option maxHeartbeats 260000
variable {ι : Type*} [Countable ι] {F : ι → ℝ → ℝ} {a b T : ℝ} {f : ℝ → ℝ} {D : ι → ℝ}

theorem integrate_absolute (hab : a ≤ b) (hd : Summable D)
    (hj : ∀ i, IntervalIntegrable (F i) volume a b)
    (hn : ∀ t ∈ Ioc a b, ∀ i, |F i t| ≤ D i)
    (hs : ∀ t ∈ Ioc a b, HasSum (fun i => F i t) (f t)) :
    HasSum (fun i => ∫ t in a..b, F i t) (∫ t in a..b, f t) := by
  simp_rw [intervalIntegral.integral_of_le hab]
  refine hasSum_integral_of_dominated_convergence (F := F) (fun i =>
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hj i)).aestronglyMeasurable)
    (bound := fun i _ => D i) ?_ (.of_forall fun _ => hd) ?_ ?_
  · intro i
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (Real.norm_eq_abs _).trans_le (hn t ht i)
  · exact integrableOn_const.mpr (.inr (by simp))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact hs t ht

theorem triangle_absolute (ht : 0 < T) (hd : Summable D)
    (hj : ∀ i, IntervalIntegrable (F i) volume 0 (2*T))
    (hn : ∀ t ∈ Ioc 0 (2*T), ∀ i, |F i t| ≤ D i)
    (hs : ∀ t ∈ Ioc 0 (2*T), HasSum (fun i => F i t) (f t)) :
    HasSum (fun i => triangle (F i) T) (triangle f T) := by
  have hh : T ≤ 2*T := by linarith
  have h₁ := integrate_absolute ht.le hd (fun i => (subinterval ht (hj i)).1)
    (fun t hz => hn t ⟨hz.1,hz.2.trans hh⟩) (fun t hz => hs t ⟨hz.1,hz.2.trans hh⟩)
  have h₂ : HasSum (fun i => ∫ t in T..2*T, F i t * tilt T t)
      (∫ t in T..2*T, f t * tilt T t) := by
    refine integrate_absolute (F := fun i t => F i t * tilt T t) hh hd
      (fun i => (subinterval ht (hj i)).2) ?_ ?_
    · intro t h i
      obtain ⟨hp,hu⟩ := tilt_bounds ht (t := t) ⟨h.1.le,h.2⟩
      rw [abs_mul,abs_of_nonneg hp]
      exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans (hn t ⟨ht.trans h.1,h.2⟩ i)
    exact fun t h => (hs t ⟨ht.trans h.1,h.2⟩).mul_right _
  exact h₁.add h₂

end Critical.TwoLoop.Return
