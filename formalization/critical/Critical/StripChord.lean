import Critical.ClockMotion

/-! A change bounded by a speed budget can be recorded by a secant.
This works even at a switch where the allotted time is zero. -/
noncomputable section
namespace Critical.Secant
open Set Filter MeasureTheory
open scoped NNReal Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem chord {x y : E} {C : ℝ} (h : ‖y-x‖ ≤ C) :
    ∃ f : ℝ → E, f 0 = x ∧ f 1 = y ∧ Piece f 0 C := by
  let f (t : ℝ) := x+t • (y-x)
  have hl : LipschitzWith ‖y-x‖₊ f := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    unfold f
    rw [dist_add_left,dist_eq_norm,← sub_smul,norm_smul,dist_eq_norm,mul_comm]
    rfl
  refine ⟨f,by simp [f],by simp [f],hl.continuous,⟨_,hl.lipschitzOnWith⟩,
    fun _ => y-x,Eventually.of_forall ?_,Eventually.of_forall ?_⟩
  · intro t
    simpa [f] using (((hasDerivAt_id' t).smul_const (y-x)).const_add x)
  · intro _ _
    rwa [sub_zero]

end Critical.Secant

namespace Critical.Trajectory.Chart.Partition

variable {K N δ c d x y : ℝ} {p : Partition K N δ c}

/-- Split each change in a coordinate into continuous variation, a
change of scheme and the cost of moving the measurement. -/
theorem of_changes {z w u : ℕ → ℝ} (hx : z 0 = x) (hy : z p.n = y)
    (hf : ∀ j < p.n, |w j-z j| ≤ p.θ j * fieldCost K N c)
    (hj : ∀ j < p.n, |u j-w j| ≤ fieldCost K N c)
    (hg : ∀ j < p.n, |z (j+1)-u j| ≤ sensitivity K N δ d * ‖p.anchor (j+1)-p.anchor j‖) :
    p.Track x y d := by
  refine ⟨z,hx,hy,?_⟩
  intro j hj'
  obtain ⟨f,h₀,h₁,hf'⟩ := Secant.chord ((Real.norm_eq_abs _).le.trans (hf j hj'))
  obtain ⟨g,g₀,g₁,hg'⟩ := Secant.chord ((Real.norm_eq_abs _).le.trans (hg j hj'))
  exact ⟨f,g,h₀,g₁,hf',by rw [g₀,h₁]; exact hj j hj',hg'⟩

theorem Track.swap (h : p.Track x y d) : p.Track y x d := by
  obtain ⟨z,hx,hy,hz⟩ := h
  have he (j) (hj : j < p.n) : ∃ w u : ℝ, |w-z j| ≤ p.θ j * fieldCost K N c ∧
      |u-w| ≤ fieldCost K N c ∧
      |z (j+1)-u| ≤ sensitivity K N δ d * ‖p.anchor (j+1)-p.anchor j‖ := by
    obtain ⟨f,g,h₀,h₁,hf,hj,hg⟩ := hz j hj
    refine ⟨f 1,g 0,?_,hj,?_⟩
    · simpa only [sub_zero,Real.norm_eq_abs,h₀] using hf.bound
    · simpa only [sub_zero,Real.norm_eq_abs,h₁] using hg.bound
  choose! w u hh using he
  let r (t) := x+y-t
  have hr (a b : ℝ) : |r a-r b| = |a-b| := by
    rw [show r a-r b = b-a by unfold r; ring,abs_sub_comm]
  apply of_changes (p := p) (z := r ∘ z) (w := r ∘ w) (u := r ∘ u)
  · simp [r,hx]
  · simp [r,hy]
  all_goals
    intro j hj
    simp only [Function.comp_apply,hr]
  · exact (hh j hj).1
  · exact (hh j hj).2.1
  · exact (hh j hj).2.2

end Critical.Trajectory.Chart.Partition
