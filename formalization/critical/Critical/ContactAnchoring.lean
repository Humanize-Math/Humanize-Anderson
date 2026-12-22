import Critical.ContactWeight

/-! The second and fourth moment inputs now use the same physical
density and ordinary Haar volume. Integrability and the effective
Fourier kernel representation follow from the contact construction. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Stay Filter
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

variable {Ω : Type*} [MeasurableSpace Ω] {δ : ℝ} (y : Contact Ω δ)
  (Q : ProbabilityMeasure Ω) (b : Source Q y.d y.S)

open Stay.Source.EndpointKernel
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {c g L D : ℝ} (hc : c ≤ 1/4) (ha : y.a = matrixHeat b.G b.cube)

private theorem fourth_mass {V : Ω → Edge → ℂ}
    (hm : Measurable (Function.uncurry V)) {B : ℝ} (_hb : 0 ≤ B)
    (hu : ∀ x z, ‖V x z‖ ≤ B) :
    Integrable (fun x => (mass endpointVolume V x)^4) (Q : Measure Ω) := by
  have hh : Measurable (mass endpointVolume V) :=
    hm.norm.stronglyMeasurable.integral_prod_right'.measurable
  refine (integrable_const (B^4)).mono' (hh.pow_const 4).aestronglyMeasurable ?_
  filter_upwards with x
  have hs : mass endpointVolume V x ≤ B := by
    refine le_trans (b := ∫ _ : Edge, B ∂endpointVolume) ?_ (by simp [endpointVolume])
    have hv : Measurable (V x) := hm.comp (measurable_const.prodMk measurable_id)
    have hi : Integrable (V x) endpointVolume :=
      (integrable_const B).mono' hv.aestronglyMeasurable (.of_forall (hu x))
    exact integral_mono hi.norm (integrable_const _) (hu x)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (mass endpointVolume V x)^4)]
  exact pow_le_pow_left₀ (integral_nonneg (fun _ => norm_nonneg _)) hs 4

include ha in
theorem anchored
    (h₂ : (∫ z, ‖cov Q (y.density Q b hc) z‖ ∂endpointVolume.prod endpointVolume) ≤ L*g^2*y.S^2)
    (h₄ : (∫ z, ‖truncated Q (y.density Q b hc) z‖
      ∂(endpointVolume.prod endpointVolume).prod (endpointVolume.prod endpointVolume)) ≤
      D*g^(63/16:ℝ)*y.S^6) :
    b.Anchored g c L D := by
  obtain ⟨B,hB,hb⟩ := y.density_bound Q b hc
  have hm := y.measured_density Q b hc
  refine ⟨endpointVolume,y.density Q b hc,inferInstance,hm,?_,fourth_mass Q hm hB hb,
    y.coefficient Q b hc ha,h₂,h₄⟩
  intro x
  exact (integrable_const B).mono'
    (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (.of_forall (hb x))

end Critical.Trajectory.FirstContact.Contact
