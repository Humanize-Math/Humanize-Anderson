import PaperAlignment.ShapeBubbleSpeed
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A local estimate on each open piece. The reference may depend
on the point. In particular it need not agree across a reset. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart.Mixing
open Filter MeasureTheory Set Metric PAM4D FixedMass Modes
open scoped Topology ContDiff
set_option maxHeartbeats 480000
variable (m n : UnitTorusMollifier) {t a b : ℝ} {Q : Entries}


theorem piece_cost {u : ℝ → ℝ} {M : ℝ} (hab : a ≤ b) (hu : ContinuousOn u (Icc a b))
    (hd : ∀ t ∈ Ioo a b, ∃ d : ℝ, HasDerivAt u d t ∧ |d| ≤ M) :
    |u b - u a| ≤ M * (b-a) := by
  rcases hab.eq_or_lt with he|hl
  · rw [he,sub_self,abs_zero,sub_self,mul_zero]
  have hh : DifferentiableOn ℝ u (Ioo a b) := fun t ht =>
    (hd t ht).choose_spec.1.differentiableAt.differentiableWithinAt
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope u hl hu hh
  obtain ⟨d,hf,hb⟩ := hd t ht
  rw [← hf.deriv,he,abs_div,abs_of_pos (sub_pos.mpr hl),div_le_iff₀ (sub_pos.mpr hl)] at hb
  exact hb

structure Motion (L ℓ E a b : ℝ) (g : ℝ → KineticMatrix) (p : ℝ → ℝ) : Prop where
  left : a ∈ Icc (0:ℝ) 1
  right : b ∈ Icc (0:ℝ) 1
  ordered : a ≤ b
  kinetic : ContinuousOn g (Icc a b)
  scalar : ContinuousOn p (Icc a b)
  positive : ∀ t ∈ Icc a b, 0 < p t
  variation : ∀ t ∈ Ioo a b,
    ∃ (ht : t ∈ Icc (0:ℝ) 1) (Q : Entries) (H : KineticMatrix) (v : ℝ),
      matrixCube (g t) (1/ℓ^3) ∧ matrixCube (Matrix.of Q) (1/ℓ^3) ∧
      (∀ i j, HasDerivAt (fun s => g s i j) (H i j) t) ∧ HasDerivAt p v t ∧
      (∀ i j, |H i j + p t * angular m n ht Q i j| ≤ p t * E) ∧
      |v + (p t)^2 * gridSpeed m n L ℓ (Matrix.of Q) t| ≤ (p t)^2 * E

theorem piece_speed :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ ℓ : ℝ in atTop, ∀ L ≥ ℓ^2, ∀ (E a b : ℝ)
      (g : ℝ → KineticMatrix) (p : ℝ → ℝ), Motion m n L ℓ E a b g p →
      |(y (g b) (p b) + C (along m n b) origin) -
       (y (g a) (p a) + C (along m n a) origin)| ≤ (K/ℓ^2 + 10*E/d₀) * (b-a) := by
  obtain ⟨K,hK,h⟩ := speed_bound m n
  refine ⟨K,hK,?_⟩
  filter_upwards [h,eventually_ge_atTop (4:ℝ)] with ℓ hh hℓ L hL E a b g p hm
  let f (s : ℝ) := y (g s) (p s) + extend m n s origin
  have he (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : C (along m n s) origin = extend m n s origin := by
    rw [along_eq m n hs,agreement m n hs origin_mem]
  rw [he a hm.left,he b hm.right]
  have hdet : Continuous (fun G : KineticMatrix => G.det) := continuous_id'.matrix_det
  have hc : ContinuousOn f (Icc a b) := by
    refine ContinuousOn.add ?_ (smooth m n origin).continuous.continuousOn
    exact (hdet.comp_continuousOn hm.kinetic).sqrt.div (continuousOn_const.mul hm.scalar)
      (fun s hs => (mul_pos d₀_range.1 (hm.positive s hs)).ne')
  refine piece_cost hm.ordered hc ?_
  intro t ht
  obtain ⟨h₁,Q,H,v,hG,hQ,hH,hv,hg,hp⟩ := hm.variation t ht
  have ha : 1/ℓ^3 ≤ (1/32:ℝ) :=
    one_div_le_one_div_of_le (by norm_num)
      (le_trans (by norm_num : (32:ℝ) ≤ 4^3) (pow_le_pow_left₀ (by norm_num) hℓ 3))
  have hs := hm.positive t (Ioo_subset_Icc_self ht)
  have hd := y_deriv (g := g) (fun i j => (hG i j).trans ha) hs hv hH
  refine ⟨_,hd.add (correction_deriv m n origin t),?_⟩
  rw [neg_div,← sub_eq_add_neg,origin_factor]
  exact hh L hL Q hQ t h₁ (g t) H (p t) v E hG hs hg hp

end Critical.TwoLoop.Return.FinitePart.Mixing
end
