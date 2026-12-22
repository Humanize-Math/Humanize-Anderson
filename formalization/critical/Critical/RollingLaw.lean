import Critical.RollingPhase

/-! Restore the constant mode on the image of the observed tape.
There is no need to assume that the tape map is onto, that its range
is Borel, or that its complement carries any spectral gap. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath

variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}

variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {T : X → Y} {f : Z → X} {μ : Measure X} {ν : Measure Z}

theorem image_law (ht : Measurable T) (hf : Measurable f)
    (he : ν.map (T ∘ f) = μ.map T) :
    IdentDistrib (Set.rangeFactorization T ∘ f) (Set.rangeFactorization T) ν μ := by
  have hm : Measurable (Set.rangeFactorization T) := ht.subtype_mk
  refine ⟨(hm.comp hf).aemeasurable,hm.aemeasurable,?_⟩
  apply Measure.ext
  rintro s ⟨v,hv,rfl⟩
  rw [Measure.map_apply (hm.comp hf) (measurable_subtype_coe hv),
    Measure.map_apply hm (measurable_subtype_coe hv)]
  have he' := congrArg (fun ρ : Measure Y => ρ v) he
  dsimp only at he'
  rw [Measure.map_apply (ht.comp hf) hv,Measure.map_apply ht hv] at he'
  exact he'

omit [MeasurableSpace X] in
theorem tape_inverse (b : Sample Y) (V : UnitTorusOperator)
    (g : X → UnitTorusOperator)
    (hg : ∀ x, IsDomainInverse (b.A (T x) + V.toLinearMap.comp UnitTorusDomain.subtype) (g x)) :
    ∃ G : Set.range T → UnitTorusOperator, Measurable G ∧
      ∀ x, G (Set.rangeFactorization T x) = g x := by
  let c := restrictSample (measurable_subtype_coe (p := fun y => y ∈ Set.range T)) b
  let G (z : Set.range T) := g (Classical.choose z.property)
  have he (z : Set.range T) :
      IsDomainInverse (c.A z + V.toLinearMap.comp UnitTorusDomain.subtype) (G z) := by
    have hh := hg (Classical.choose z.property)
    rw [Classical.choose_spec z.property] at hh
    exact hh
  exact ⟨G,c.inverse_measurable V he,fun x => (he (Set.rangeFactorization T x)).unique (hg x)⟩

theorem tape_integral (ht : Measurable T) (hf : Measurable f)
    (he : ν.map (T ∘ f) = μ.map T)
    (b : Sample Y) (V : UnitTorusOperator)
    (g : X → UnitTorusOperator)
    (hg : ∀ x, IsDomainInverse (b.A (T x) + V.toLinearMap.comp UnitTorusDomain.subtype) (g x))
    (e : UnitTorusL2) :
    (∫ z, (⟪e,g (f z) e⟫_ℂ).re ∂ν) = ∫ x, (⟪e,g x e⟫_ℂ).re ∂μ := by
  obtain ⟨G,hG,hh⟩ := tape_inverse b V g hg
  have hm : Measurable (fun z => (⟪e,G z e⟫_ℂ).re) :=
    Complex.continuous_re.measurable.comp
      ((innerSL ℂ e).measurable.comp (hG.apply_continuousLinearMap e))
  simpa only [Function.comp_apply,hh] using ((image_law ht hf he).comp hm).integral_eq

end Critical.Shield.Method.Vary
