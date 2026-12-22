import Critical.LoopTriangle

/-! Termwise time integration for positive spectral weights.
The bound used for domination is the measured return profile. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set
open scoped Topology
set_option maxHeartbeats 260000
variable {T U K D : ℝ} {f g : ℝ → ℝ}

variable {ι : Type*} [Countable ι] {F : ι → ℝ → ℝ} {a b : ℝ}

theorem integrate_series (hab : a ≤ b) (hi : IntervalIntegrable f volume a b)
    (hj : ∀ i, IntervalIntegrable (F i) volume a b)
    (hn : ∀ t ∈ Ioc a b, ∀ i, 0 ≤ F i t)
    (hs : ∀ t ∈ Ioc a b, HasSum (fun i => F i t) (f t)) :
    HasSum (fun i => ∫ t in a..b, F i t) (∫ t in a..b, f t) := by
  simp_rw [intervalIntegral.integral_of_le hab]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hi
  refine hasSum_integral_of_dominated_convergence F (fun i =>
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hj i)).aestronglyMeasurable)
    ?_ ?_ ?_ ?_
  · intro i
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (Real.norm_of_nonneg (hn t ht i)).le
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (hs t ht).summable
  · apply Integrable.congr hi
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (hs t ht).tsum_eq.symm
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact hs t ht

theorem triangle_series (ht : 0 < T) (hi : IntervalIntegrable f volume 0 (2*T))
    (hj : ∀ i, IntervalIntegrable (F i) volume 0 (2*T))
    (hn : ∀ t ∈ Ioc 0 (2*T), ∀ i, 0 ≤ F i t)
    (hs : ∀ t ∈ Ioc 0 (2*T), HasSum (fun i => F i t) (f t)) :
    HasSum (fun i => triangle (F i) T) (triangle f T) := by
  obtain ⟨hl,hu⟩ := subinterval ht hi
  have hh : T ≤ 2*T := by linarith
  have h₁ := integrate_series ht.le hl (fun i => (subinterval ht (hj i)).1)
    (fun t hz => hn t ⟨hz.1,hz.2.trans hh⟩) (fun t hz => hs t ⟨hz.1,hz.2.trans hh⟩)
  have h₂ : HasSum (fun i => ∫ t in T..2*T, F i t * tilt T t)
      (∫ t in T..2*T, f t * tilt T t) := by
    refine integrate_series (F := fun i t => F i t * tilt T t) hh hu
      (fun i => (subinterval ht (hj i)).2) ?_ ?_
    · intro t h i
      exact mul_nonneg (hn t ⟨ht.trans h.1,h.2⟩ i) (tilt_bounds ht ⟨h.1.le,h.2⟩).1
    exact fun t h => (hs t ⟨ht.trans h.1,h.2⟩).mul_right _
  exact h₁.add h₂

end Critical.TwoLoop.Return
