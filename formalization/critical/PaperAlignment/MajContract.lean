import PaperAlignment.MajMoments

/-! Conditional RMS is contractive at each real p ≥ 2. -/
noncomputable section
namespace Critical.Majorant
open MeasureTheory Filter Set Critical.Tangent.Even.Pieces
open scoped ENNReal Topology
set_option maxHeartbeats 920000

variable {α Λ Δ : Type} [MeasurableSpace α] [MeasurableSpace Λ] [MeasurableSpace Δ]
  {μ : Measure α} {π : Measure Λ} {ξ : Measure Δ}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ] {p : ℝ} {F : α × Δ → ℝ}

omit [IsProbabilityMeasure ξ] in
theorem moment_two {G : Δ → ℝ} (hn : ∀ t, 0 ≤ G t) :
    moment ξ 2 G = root ξ G := by
  simp only [moment,root,Real.rpow_two,Real.norm_of_nonneg (hn _),Real.sqrt_eq_rpow]

theorem square {G : Δ → ℝ} (hp : 2 ≤ p) (hm : Measurable G) (hn : ∀ t, 0 ≤ G t)
    (hi : Integrable (fun d => G d ^ p) ξ) :
    Integrable (fun d => ‖G d‖^2) ξ := by
  simpa only [Real.rpow_two,Real.norm_of_nonneg (hn _)] using
    (reduce (by norm_num : (0:ℝ) < 2) hp hm hn hi).1

theorem contract (hp : 2 ≤ p) (hm : Measurable F) (hn : ∀ x, 0 ≤ F x)
    (hi : Integrable (fun x => F x ^ p) (μ.prod ξ)) :
    let G x := root ξ (fun d => F (x,d))
    Integrable (fun x => G x ^ p) μ ∧ moment μ p G ≤ moment (μ.prod ξ) p F := by
  intro G
  have hp' : 0 < p := by linarith
  have hg : Measurable G := root_meas (Z := fun x d => F (x,d)) hm
  have hh : ∀ᵐ x ∂μ, G x ^ p ≤ ∫ d, F (x,d) ^ p ∂ξ := by
    filter_upwards [hi.prod_right_ae] with x hx
    have hu := (reduce (by norm_num : (0:ℝ) < 2) hp (F := fun d => F (x,d))
      (hm.comp measurable_prodMk_left) (fun d => hn _) hx).2
    rw [moment_two (fun _ => hn _)] at hu
    refine (Real.rpow_le_rpow (root_nn _) hu hp'.le).trans_eq ?_
    unfold moment
    rw [one_div,Real.rpow_inv_rpow (integral_nonneg (fun _ => Real.rpow_nonneg (hn _) _)) hp'.ne']
  have hi' : Integrable (fun x => G x ^ p) μ := by
    refine hi.integral_prod_left.mono' (hg.pow_const _).aestronglyMeasurable ?_
    filter_upwards [hh] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (root_nn _) _)]
    exact hx
  refine ⟨hi', Real.rpow_le_rpow (integral_nonneg
    (fun _ => Real.rpow_nonneg (root_nn _) _)) ?_ (by positivity)⟩
  exact (integral_mono_ae hi' hi.integral_prod_left hh).trans_eq (integral_prod _ hi).symm

theorem sections [SFinite π] {Y : Λ → α → ℝ} (hp : 1 ≤ p)
    (hm : Measurable (Function.uncurry Y)) (hn : ∀ t x, 0 ≤ Y t x)
    (hi : ∀ t, Integrable (fun x => Y t x ^ p) μ)
    (ha : Integrable (fun t => moment μ p (Y t)) π) :
    Integrable (Function.uncurry Y) (π.prod μ) := by
  have he (t : Λ) := moment_mean hp (F := Y t) (hm.comp measurable_prodMk_left)
    (hn t) (hi t)
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨.of_forall fun t => (he t).1,?_⟩
  refine ha.mono' hm.norm.aestronglyMeasurable.integral_prod_right' ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simpa only [Function.uncurry,Real.norm_of_nonneg (hn t _)] using (he t).2

end Critical.Majorant