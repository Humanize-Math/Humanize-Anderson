import Critical.TransitArcSpanDual

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local notation "ν₁" => (volume : Measure UnitTorus)
local instance arcSpanTransferFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcSpanTransferSpace : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Shield.Alarm.Mass Tangent.Even Stay.Source
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Q : Ω → Op} {r t A B C : ℝ} {a : Coordinates.Kinetic}
  {x y : UnitTorus} {hr : 0 < r}


theorem span_fourth {Z : Type*} {F : Ω → E₀}
    {p : E₀ →L[ℂ] ℂ} {q : Z → E₀ →L[ℂ] ℂ} (ht : 0 < t) (ha : 0 ≤ A)
    (hm : StronglyMeasurable F) (hb : ∀ v, ‖F v‖ ≤ B)
    (hs : ∀ z, Bound μ 4 (fun v => q z (F v)) A)
    (h : ∀ u : E₀, ∀ b : ℝ, 0 ≤ b → (∀ z, ‖q z u‖ ≤ b) → ‖p u‖ ≤ t*b) :
    Bound μ 4 (fun v => p (F v)) (t*A) := by
  let f := fun v => p (F v)
  have he : StronglyMeasurable f := p.continuous.comp_stronglyMeasurable hm
  have hh (v) : ‖f v‖ ≤ ‖p‖ * B :=
    (p.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb v) (norm_nonneg _))
  have hi : Integrable (fun v => ‖f v‖^4) μ :=
    (integrable_const ((‖p‖*B)^4)).mono' (he.norm.pow 4).aestronglyMeasurable
      (.of_forall fun v => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hh v) _)
  let G := fun v => spanTest (f v) • F v
  have hc : Continuous spanTest := by
    unfold spanTest
    exact ((Complex.continuous_ofReal.comp continuous_id.norm).pow 2).mul Complex.continuous_conj
  have hg : Integrable G μ := by
    refine (integrable_const ((‖p‖*B)^3*B)).mono'
      (((hc.comp_stronglyMeasurable he).smul hm).aestronglyMeasurable) (.of_forall fun v => ?_)
    change ‖spanTest (f v) • F v‖ ≤ _
    rw [norm_smul,span_test_norm]
    have h₀ := (norm_nonneg _).trans (hh v)
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hh v) _) (hb v)
      (norm_nonneg _) (by positivity)
  have hw (l : E₀ →L[ℂ] ℂ) : l (∫ v, G v ∂μ) = ∫ v, spanTest (f v)*l (F v) ∂μ := by
    rw [← l.integral_comp_comm hg]
    simp only [G,map_smul,smul_eq_mul]
  let X := ∫ v, ‖f v‖^4 ∂μ
  have hx : 0 ≤ X := integral_nonneg fun _ => by positivity
  have h₀ := h (∫ v, G v ∂μ) (((3*X + (t*A)^4)/4)/t) (by positivity) (fun z => by
    rw [hw]
    apply span_pair_cost ht hi (hs z)
    simpa only [G,map_smul,smul_eq_mul,Function.comp_def] using (q z).integrable_comp hg)
  rw [hw, mul_div_cancel₀ _ ht.ne'] at h₀
  change ‖∫ v, spanTest (f v)*f v ∂μ‖ ≤ _ at h₀
  simp_rw [span_test_self] at h₀
  rw [integral_complex_ofReal,Complex.norm_real,Real.norm_of_nonneg hx] at h₀
  apply Bound.of_moment (by decide) (by positivity) he.aestronglyMeasurable hi
  change X ≤ _
  linarith only [h₀]

end Critical.LinearFlow.Meter
