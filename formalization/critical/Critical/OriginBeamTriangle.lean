import Critical.OriginBeamSize

noncomputable section
namespace Critical.Tangent.Origin
open MeasureTheory
set_option maxHeartbeats 320000
variable {Ω F G : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup F] [NormedAddCommGroup G]
  {x y : Ω → F} {u : Ω → G} {A B C : ℝ}

theorem SquareBound.relax (hx : SquareBound μ x A) (ha : A ≤ B) :
    SquareBound μ x B := ⟨hx.pos.trans ha,hx.int,hx.bound.trans (pow_le_pow_left₀ hx.pos ha 2)⟩

theorem SquareBound.measure (hx : SquareBound μ x A) (hu : Integrable u μ)
    (he : ∀ z, ‖u z‖ ≤ ‖x z‖) : SquareBound μ u A := by
  have hh (z) := pow_le_pow_left₀ (norm_nonneg _) (he z) 2
  have hi : Integrable (fun z => ‖u z‖^2) μ := by
    refine hx.int.mono' (hu.norm.aestronglyMeasurable.pow 2) (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hh z
  exact ⟨hx.pos,hi,(integral_mono hi hx.int hh).trans hx.bound⟩

theorem SquareBound.plus (hx : SquareBound μ x A) (hy : SquareBound μ y B)
    (hu : Integrable u μ) (he : ∀ z, ‖u z‖ ≤ ‖x z‖+‖y z‖) :
    SquareBound μ u (A+B) := by
  obtain ⟨hi,hb⟩ := hx.cross hy
  have hd := (hx.int.add hy.int).add (hi.const_mul 2)
  have hh (z) : ‖u z‖^2 ≤ ‖x z‖^2+‖y z‖^2+2*(‖x z‖*‖y z‖) :=
    (pow_le_pow_left₀ (norm_nonneg _) (he z) 2).trans_eq (by ring)
  have ht : Integrable (fun z => ‖u z‖^2) μ := by
    refine hd.mono' (hu.norm.aestronglyMeasurable.pow 2) (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hh z
  refine ⟨add_nonneg hx.pos hy.pos,ht,(integral_mono ht hd hh).trans ?_⟩
  simp only [Pi.add_apply]
  have hxy : Integrable (fun z => ‖x z‖^2+‖y z‖^2) μ := hx.int.add hy.int
  rw [integral_add hxy (hi.const_mul 2),integral_add hx.int hy.int,integral_const_mul]
  linarith only [hx.bound,hy.bound,hb]

variable {f g : Ω → ℝ}
theorem SquareBound.times (h : SquareBound μ f A) (r : ℝ) :
    SquareBound μ (fun z => r*f z) (|r| * A) := by
  refine ⟨mul_nonneg (abs_nonneg _) h.pos,?_,?_⟩
  · simp only [norm_mul,mul_pow,Real.norm_eq_abs,sq_abs]
    simpa only [Real.norm_eq_abs,sq_abs] using h.int.const_mul (r^2)
  simp_rw [norm_mul,mul_pow]
  rw [integral_const_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left h.bound (sq_nonneg _)

theorem SquareBound.multiply (hx : SquareBound μ f A) (hy : SquareBound μ g B)
    (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun z => f z * g z) μ ∧ |∫ z, f z * g z ∂μ| ≤ A*B := by
  obtain ⟨hi,hb⟩ := hx.cross hy
  refine ⟨hi.mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (.of_forall fun z => (norm_mul _ _).le),?_⟩
  simpa only [norm_mul,Real.norm_eq_abs] using
    le_trans (norm_integral_le_integral_norm (μ := μ) (fun z => f z * g z))
      (show (∫ z, ‖f z*g z‖ ∂μ) ≤ A*B by simp_rw [norm_mul];exact hb)

end Critical.Tangent.Origin

