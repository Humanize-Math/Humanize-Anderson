import Critical.Secant

/-!
# Changing the measurement matrix for a tangent estimate

The inner mean value inequality acts on the ten matrix entries, pointwise
in the physical curve parameter. It does not need a measurable choice of
the auxiliary matrices or their derivatives. The resulting Piece can then
be integrated in the physical parameter by Piece.bound.
-/

noncomputable section
namespace Critical.Secant
open Set Filter MeasureTheory
open scoped Interval NNReal

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f f' : ℝ → F} {v : F} {A B : ℝ}

/-- Compare the derivative with the anchored velocity on each regular
slice of the physical path. This includes coincident anchor matrices. -/
theorem Piece.of_anchor (hc : Continuous f)
    (hl : ∃ K : ℝ≥0, LipschitzOnWith K f (Icc (0-1) (1+1)))
    (hf : ∀ᵐ t : ℝ, HasDerivAt f (f' t) t)
    (hm : ∀ᵐ t : ℝ, t ∈ Ι (0 : ℝ) 1 →
      ∃ (g : Coordinates.Kinetic → F) (x y : Coordinates.Kinetic) (M r : ℝ),
        ‖g x - v‖ ≤ A ∧ g y = f' t ∧ ‖y-x‖ ≤ r ∧ 0 ≤ M ∧ M*r ≤ B ∧
        DifferentiableOn ℝ g (segment ℝ x y) ∧
        (∀ z ∈ segment ℝ x y, ‖fderivWithin ℝ g (segment ℝ x y) z‖ ≤ M)) :
    Piece f v (A+B) := by
  refine ⟨hc,hl,f',hf,?_⟩
  filter_upwards [hm] with t ht
  intro hi
  obtain ⟨g,x,y,M,r,hx,hy,hr,hM,hB,hg,hd⟩ := ht hi
  have he := (show Convex ℝ (segment ℝ x y) from convex_segment x y).norm_image_sub_le_of_norm_fderivWithin_le
    hg hd (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  have hxy := he.trans ((mul_le_mul_of_nonneg_left hr hM).trans hB)
  rw [← hy,add_comm]
  have hh := dist_triangle (g y) (g x) v
  simp only [dist_eq_norm] at hh
  exact hh.trans (add_le_add hxy hx)

/-- The power saving is uniform in the size W of the physical velocity. -/
theorem anchor_product {N ξ δ ε M r C W : ℝ} (hN : 1 ≤ N) (hs : 2*ξ+δ ≤ ε)
    (hm : 0 ≤ M) (hM : M ≤ C*N^(2*ξ)*W) (hr : r ≤ 2*N^(-ε)) :
    M*r ≤ 2*C*N^(-δ)*W := by
  have hp := zero_lt_one.trans_le hN
  have hcw : 0 ≤ C*W := by
    refine nonneg_of_mul_nonneg_left ?_ (Real.rpow_pos_of_pos hp (2*ξ))
    exact hm.trans (hM.trans_eq (by ring))
  have he : N^(2*ξ + -ε) ≤ N^(-δ) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hs])
  calc
    M*r ≤ M*(2*N^(-ε)) := mul_le_mul_of_nonneg_left hr hm
    _ ≤ C*N^(2*ξ)*W*(2*N^(-ε)) := mul_le_mul_of_nonneg_right hM (by positivity)
    _ = 2*(C*W)*N^(2*ξ + -ε) := by rw [Real.rpow_add hp]; ring
    _ ≤ 2*(C*W)*N^(-δ) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

/-- Scaled version used for the secant estimate. Each slice may use its
own segment and its own upper bounds on derivative and length. -/
theorem Piece.of_anchor_scale {N ξ δ ε C W : ℝ} (hN : 1 ≤ N) (hs : 2*ξ+δ ≤ ε)
    (hc : Continuous f)
    (hl : ∃ K : ℝ≥0, LipschitzOnWith K f (Icc (0-1) (1+1)))
    (hf : ∀ᵐ t : ℝ, HasDerivAt f (f' t) t)
    (hm : ∀ᵐ t : ℝ, t ∈ Ι (0 : ℝ) 1 →
      ∃ (g : Coordinates.Kinetic → F) (x y : Coordinates.Kinetic) (M r : ℝ),
        ‖g x - v‖ ≤ A ∧ g y = f' t ∧ ‖y-x‖ ≤ r ∧
        M ≤ C*N^(2*ξ)*W ∧ r ≤ 2*N^(-ε) ∧
        DifferentiableOn ℝ g (segment ℝ x y) ∧
        (∀ z ∈ segment ℝ x y, ‖fderivWithin ℝ g (segment ℝ x y) z‖ ≤ M)) :
    Piece f v (A+2*C*N^(-δ)*W) := by
  refine Piece.of_anchor hc hl hf ?_
  filter_upwards [hm] with t ht
  intro hi
  obtain ⟨g,x,y,M,r,hx,hy,hr,hM,hu,hg,hd⟩ := ht hi
  have hm' : 0 ≤ M := (norm_nonneg _).trans (hd x (left_mem_segment ℝ x y))
  exact ⟨g,x,y,M,r,hx,hy,hr,hm',anchor_product hN hs hm' hM hu,hg,hd⟩

end Critical.Secant

