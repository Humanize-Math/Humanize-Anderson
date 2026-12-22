import Critical.ClockProfileArc

/-! The operator evolution only gives derivatives on open arcs. Extend
the two primitives by continuing their derivatives constantly at the
ends. This includes degenerate terminal arcs and does not differentiate
a change of scheme. -/
noncomputable section
namespace Critical.TwoLoop.Profile
open Set MeasureTheory
set_option maxHeartbeats 420000

variable {i C N K a d l r ω : ℝ} {B T J α U P : ℝ → ℝ}

theorem extend {f g : ℝ → ℝ} (ha : a ≤ d) (hf : ContinuousOn f (Icc a d))
    (hg : ContinuousOn g (Icc a d)) (h : ∀ t ∈ Ioo a d, HasDerivAt f (g t) t) :
    ∃ F : ℝ → ℝ, EqOn F f (Icc a d) ∧ ∀ t ∈ Icc a d, HasDerivAt F (g t) t := by
  let G (t : ℝ) := g (min d (max a t))
  have hc : Continuous G := by
    exact hg.comp_continuous (by fun_prop)
      (fun t => ⟨le_min ha (le_max_left _ _),min_le_left _ _⟩)
  have he : EqOn G g (Icc a d) := by
    intro t ht
    simp only [G,max_eq_right ht.1,min_eq_right ht.2]
  refine ⟨fun t => f a + ∫ s in a..t, G s,?_,?_⟩
  · intro t ht
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hf.mono (Icc_subset_Icc_right ht.2))
      (fun s hs => show HasDerivAt f (G s) s by
        rw [he ⟨hs.1.le,hs.2.le.trans ht.2⟩]
        exact h s ⟨hs.1,hs.2.trans_le ht.2⟩)
      (hc.intervalIntegrable (μ := volume) _ _)
    exact (congrArg (f a + ·) hh).trans (add_sub_cancel _ _)
  · intro t ht
    rw [← he ht]
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add _

theorem realize (ho : a ≤ d)
    (hb : ContinuousOn B (Icc a d)) (ht : ContinuousOn T (Icc a d))
    (hj : ContinuousOn J (Icc a d)) (hα : ContinuousOn α (Icc a d))
    (hu : ContinuousOn U (Icc a d)) (hp : ContinuousOn P (Icc a d))
    (hB : ∀ t ∈ Ioo a d, HasDerivAt B ((B t)^2 * (J t+8*α t)) t)
    (hT : ∀ t ∈ Ioo a d, HasDerivAt T (B t*(U t + B t*P t)) t)
    (hv : ∀ t ∈ Icc a d, 0 < B t)
    (hs : ∀ t ∈ Icc a d, B t ≤ C/N)
    (hk : ∀ t ∈ Icc a d, |T t| ≤ C * B t)
    (hf : ∀ t ∈ Icc a d, Fits i C (B t) (T t/B t) (price (B t) ω l r t)
      (J t) (α t) (U t) (P t)) :
    ∃ p : Branch i C N l r ω a d, EqOn p.B B (Icc a d) ∧ EqOn p.T T (Icc a d) := by
  obtain ⟨b,hb',h₁⟩ := extend (g := fun t => (B t)^2 * (J t+8*α t))
    ho hb (by fun_prop) hB
  obtain ⟨z,hz',h₂⟩ := extend (g := fun t => B t*(U t+B t*P t)) ho ht (by fun_prop) hT
  refine ⟨⟨b,z,J,α,U,P,ho,?_,?_,?_,?_,?_,hj,hα,hu,hp,?_⟩,hb',hz'⟩
  · intro t h; rw [hb' h]; exact hv t h
  · intro t h; rw [hb' h]; exact hs t h
  · intro t h; rw [hb' h,hz' h]; exact hk t h
  · intro t h; rw [hb' h]; exact h₁ t h
  · intro t h; rw [hb' h]; exact h₂ t h
  · intro t h; rw [hb' h,hz' h]; exact hf t h

end Critical.TwoLoop.Profile
