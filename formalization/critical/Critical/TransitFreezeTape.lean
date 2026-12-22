import Critical.TransitFreezeOrigin

noncomputable section
namespace Critical.Shield.Method.Vary.Lens
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open Trajectory.FirstContact RealAxis.HeatSymbol
open scoped FixedMass NNReal InnerProductSpace
local instance transitFreezeTapeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 820000


namespace Pin
variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {T : X → Y} {f : Z → X} {μ : Measure X} {ν : Measure Z} {β N : ℝ}

private theorem attained (y : Contact X β) (ha : Screen.Near y.a β) (hd : β ≤ 1) (b : Sample Y)
    (hg : ∀ x, b.A (T x) = y.b.A x) {σ : ℝ} (hσ : 0 < σ) :
    ∃ G : Set.range T → Operator, Measurable G ∧
      ∀ x, G (Set.rangeFactorization T x) = (endModel y ha hd).atDamping σ x := by
  have hv (x) : IsDomainInverse (Screen.iso.screened y.s (b.A (T x))) (y.fixedG x) := by
    rw [hg]
    exact (y.fixed_spec ha hd _).1
  obtain ⟨R,hm,hr⟩ := tape_inverse b (Screen.iso.L y.s) y.fixedG hv
  let c := restrictSample (measurable_subtype_coe (p := fun v => v ∈ Set.range T)) b
  have hi (z : Set.range T) : IsDomainInverse (Screen.iso.screened y.s (c.A z)) (R z) := by
    obtain ⟨x,hx⟩ := z.property
    obtain rfl : z = Set.rangeFactorization T x := Subtype.ext hx.symm
    rw [hr]
    exact hv x
  let d := Screen.iso.effective y.s c R hm hi free
  refine ⟨d.atDamping σ,d.atDamping_measurable σ,?_⟩
  intro x
  have he : d.A (Set.rangeFactorization T x) = (endModel y ha hd).A x := by
    change free.D + (-(Screen.iso.F y.s * (R (Set.rangeFactorization T x) - Screen.iso.shortGreen y.s) *
        Screen.iso.F y.s)).toLinearMap.comp UnitTorusDomain.subtype = _
    rw [hr]
    rfl
  have h := d.atDamping_spec σ hσ (Set.rangeFactorization T x)
  rw [he] at h
  exact h.unique ((endModel y ha hd).atDamping_spec σ hσ x)

theorem tape (ht : Measurable T) (hf : Measurable f) (he : ν.map (T ∘ f) = μ.map T)
    (y : Contact X β) (ha : Screen.Near y.a β) (hd : β ≤ 1) (b : Sample Y)
    (hg : ∀ x, b.A (T x) = y.b.A x) (g : Operator → ℝ) (hm : Measurable g)
    {σ : ℝ} (hσ : 0 < σ) :
    (∫ z, g ((endModel y ha hd).atDamping σ (f z)) ∂ν) = ∫ x, g ((endModel y ha hd).atDamping σ x) ∂μ := by
  obtain ⟨G,hG,hh⟩ := attained y ha hd b hg hσ
  simpa only [Function.comp_apply,hh] using ((image_law ht hf he).comp (hm.comp hG)).integral_eq


end Pin
end Critical.Shield.Method.Vary.Lens
