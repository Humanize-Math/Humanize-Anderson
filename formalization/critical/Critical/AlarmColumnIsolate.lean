import Critical.AlarmColumnMix

/-! A single separated observation can be isolated from one or two
other observations. Conjugation of the isolated observation is allowed.
No independence between the two remaining observations is required. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory
open scoped ComplexConjugate
set_option maxHeartbeats 600000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {M A : ℝ} {X Y W U V T : Z → ℂ}

structure SeparatedPoint (μ : Measure Z) (X Y W : Z → ℂ) (M A : ℝ) : Prop where
  x : CBound X M
  y : CBound Y M
  w : CBound W M
  center : (∫ z, X z ∂μ) = 0
  cut : ∃ U V T : Z → ℂ, CBound U M ∧ CBound V M ∧ CBound T M ∧
    IndepFun U (fun z => (V z,T z)) μ ∧ (∀ z, ‖X z-U z‖ ≤ A) ∧
      (∀ z, ‖Y z-V z‖ ≤ A) ∧ (∀ z, ‖W z-T z‖ ≤ A)

namespace SeparatedPoint
variable (h : SeparatedPoint μ X Y W M A)
include h

theorem pair : ‖∫ z, X z * conj (Y z) ∂μ‖ ≤ 3*M*A := by
  obtain ⟨U,V,T,u,v,_,hi,hu,hv,_⟩ := h.cut
  have he : IndepFun U (fun z => conj (V z)) μ :=
    hi.comp measurable_id (continuous_star.measurable.comp measurable_fst)
  refine (h.x.centered_product h.y.conjugate h.center u v.conjugate he hu
    (B := A) ?_).trans_eq (by ring)
  intro z
  rw [← map_sub,Complex.norm_conj]
  exact hv z

theorem right : ‖∫ z, X z * (conj (Y z) * W z) ∂μ‖ ≤ 4*M^2*A := by
  obtain ⟨U,V,T,u,v,t,hi,hu,hv,ht⟩ := h.cut
  have he : IndepFun U (fun z => conj (V z) * T z) μ :=
    hi.comp measurable_id ((continuous_star.measurable.comp measurable_fst).mul measurable_snd)
  have hc : ∀ z, ‖conj (Y z) - conj (V z)‖ ≤ A := by
    intro z
    rw [← map_sub,Complex.norm_conj]
    exact hv z
  exact (h.x.centered_product (h.y.conjugate.product h.w) h.center u
    (v.conjugate.product t) he hu (h.w.product_error v.conjugate hc ht)).trans_eq (by ring)

theorem left : ‖∫ z, conj (X z) * (Y z * W z) ∂μ‖ ≤ 4*M^2*A := by
  obtain ⟨U,V,T,u,v,t,hi,hu,hv,ht⟩ := h.cut
  have he : IndepFun (fun z => conj (U z)) (fun z => V z * T z) μ :=
    hi.comp continuous_star.measurable (measurable_fst.mul measurable_snd)
  have hc : ∀ z, ‖conj (X z) - conj (U z)‖ ≤ A := by
    intro z
    rw [← map_sub,Complex.norm_conj]
    exact hu z
  have hz : (∫ z, conj (X z) ∂μ) = 0 := by rw [integral_conj,h.center,map_zero]
  exact (h.x.conjugate.centered_product (h.y.product h.w) hz u.conjugate
    (v.product t) he hc (h.w.product_error v hv ht)).trans_eq (by ring)

end SeparatedPoint

theorem isolate_three {E : Type*} [PseudoMetricSpace E] (p q r : E) {R : ℝ}
    (h : 4*R ≤ dist p q + dist r p) :
    (R ≤ dist p q ∧ R ≤ dist p r) ∨ (R ≤ dist q p ∧ R ≤ dist q r) ∨
      (R ≤ dist r p ∧ R ≤ dist r q) := by
  rcases le_or_gt R (dist p q) with h₁|h₁
  · rcases le_or_gt R (dist p r) with h₂|h₂
    · exact .inl ⟨h₁,h₂⟩
    · exact .inr (.inl ⟨by rwa [dist_comm],
        by linarith only [h,h₂,lt_of_le_of_lt dist_nonneg h₂,dist_triangle q r p,dist_comm p r,dist_comm q p]⟩)
  · exact .inr (.inr ⟨by linarith only [h,h₁,lt_of_le_of_lt dist_nonneg h₁],
      by linarith only [h,h₁,lt_of_le_of_lt dist_nonneg h₁,dist_triangle r q p,dist_comm p q]⟩)

end Critical.Shield.Alarm.Mass
