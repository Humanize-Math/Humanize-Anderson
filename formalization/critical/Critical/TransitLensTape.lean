import Critical.TransitSeedAverage
import Critical.RollingPull
import Critical.ContactFrozen

noncomputable section
namespace Critical.Shield.Method.Vary.Lens
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open Trajectory.FirstContact RealAxis.HeatSymbol
open scoped FixedMass NNReal InnerProductSpace
local instance transitLensTapeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 820000


variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {T : X → Y} {f : Z → X} {μ : Measure X} {ν : Measure Z} {β N : ℝ}

def dampRate (N : ℝ) := Real.exp (-5*(Critical.Budget.tau Critical.Budget.a*N))

private theorem fixed {A : Hamiltonian} {R : Operator} (h : IsDomainInverse A R) :
    resolved A = R := by
  have he : ∃ S, IsDomainInverse A S := ⟨R,h⟩
  rw [resolved,dif_pos he,he.choose_spec.unique h]

theorem observe (y : Contact X β) (hy : y.s = Critical.Budget.a*N) (z : X) :
    Seed.View.observed (y.b.A z) y.a N = y.d.atDamping (dampRate N) z := by
  unfold Seed.View.observed
  dsimp only
  have h := y.inverse z
  rw [Contact.T] at h
  rw [← hy,fixed h,← y.principal]
  exact fixed (y.d.atDamping_spec _ (Real.exp_pos _) z)

private theorem attained (y : Contact X β) (b : Sample Y)
    (hg : ∀ x, b.A (T x) = y.b.A x) {σ : ℝ} (hσ : 0 < σ) :
    ∃ G : Set.range T → Operator, Measurable G ∧
      ∀ x, G (Set.rangeFactorization T x) = y.d.atDamping σ x := by
  have hv (x) : IsDomainInverse (y.a.screened y.s (b.A (T x))) (y.G x) := by
    rw [hg]
    exact y.inverse _
  obtain ⟨R,hm,hr⟩ := tape_inverse b (y.a.L y.s) y.G hv
  let c := restrictSample (measurable_subtype_coe (p := fun v => v ∈ Set.range T)) b
  have hi (z : Set.range T) : IsDomainInverse (y.a.screened y.s (c.A z)) (R z) := by
    obtain ⟨x,hx⟩ := z.property
    obtain rfl : z = Set.rangeFactorization T x := Subtype.ext hx.symm
    rw [hr]
    exact hv x
  let d := y.a.effective y.s c R hm hi y.b.ref
  refine ⟨d.atDamping σ,d.atDamping_measurable σ,?_⟩
  intro x
  have he : d.A (Set.rangeFactorization T x) = y.d.A x := by
    change y.b.ref.D + (-(y.a.F y.s * (R (Set.rangeFactorization T x) - y.a.shortGreen y.s) *
        y.a.F y.s)).toLinearMap.comp UnitTorusDomain.subtype = _
    rw [hr]
    rfl
  have h := d.atDamping_spec σ hσ (Set.rangeFactorization T x)
  rw [he] at h
  exact h.unique (y.d.atDamping_spec σ hσ x)

theorem tape (ht : Measurable T) (hf : Measurable f) (he : ν.map (T ∘ f) = μ.map T)
    (y : Contact X β) (b : Sample Y)
    (hg : ∀ x, b.A (T x) = y.b.A x) (g : Operator → ℝ) (hm : Measurable g)
    {σ : ℝ} (hσ : 0 < σ) :
    (∫ z, g (y.d.atDamping σ (f z)) ∂ν) = ∫ x, g (y.d.atDamping σ x) ∂μ := by
  obtain ⟨G,hG,hh⟩ := attained y b hg hσ
  simpa only [Function.comp_apply,hh] using ((image_law ht hf he).comp (hm.comp hG)).integral_eq

theorem restrictDamp (ht : Measurable f) (y : Contact X β) (z : Contact Z β)
    (hs : z.s = y.s) (ha : z.a = y.a) (hb : z.b = restrictSample ht y.b)
    {σ : ℝ} (hσ : 0 < σ) (u : Z) :
    z.d.atDamping σ u = y.d.atDamping σ (f u) := by
  have h : z.G u = y.G (f u) := by
    have he := z.inverse u
    rw [Contact.T,ha,hs,hb] at he
    exact he.unique (y.inverse _)
  have he : z.d.A u = y.d.A (f u) := by
    change z.b.ref.D + (-(z.a.F z.s * (z.G u - z.a.shortGreen z.s) *
      z.a.F z.s)).toLinearMap.comp UnitTorusDomain.subtype = _
    rw [ha,hs,hb,h]
    rfl
  have h' := z.d.atDamping_spec σ hσ u
  rw [he] at h'
  exact h'.unique (y.d.atDamping_spec σ hσ _)

end Critical.Shield.Method.Vary.Lens
