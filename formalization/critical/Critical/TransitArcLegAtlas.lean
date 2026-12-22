import Critical.TransitArcLegProjection
import Critical.TransitArcLegPrimitive

noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance legAtlasFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Raw
open Channel

local instance legAtlasSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance legAtlasBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {Γ I : Type} [MeasurableSpace Γ] {a : Fin n → Channel} {A : ℝ}

variable [StandardBorelSpace Ω] [Nonempty Ω]

namespace Readings

variable (v : Readings a Γ I A) (d : Stencil Γ I n A)


open Shield.Alarm.OffBall LinearFlow.Meter

private theorem sum_info {Z H : Type} {m : MeasurableSpace Z} [MeasurableSpace Z] {μ : Measure Z}
    [NormedAddCommGroup H] {f : I → Z → H} (s : Finset I)
    (h : ∀ i ∈ s, AEStronglyMeasurable[m] (f i) μ) :
    AEStronglyMeasurable[m] (fun z => ∑ i ∈ s, f i z) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,stronglyMeasurable_const,.of_forall fun _ => Finset.sum_empty⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun l hl => h l (Finset.mem_insert_of_mem hl)))

theorem raw_info (t : Γ) :
    AEStronglyMeasurable[(rawInfo W univ).space] ((v.motion W d).raw t) ν₀ := by
  refine sum_info (f:=(v.motion W d).term t) d.active fun p _ => ?_
  have hf : Measurable (v.F W d p.1 t) :=
    (v.measured_F W d p.1).comp (measurable_const.prodMk measurable_id)
  have hy : AEStronglyMeasurable[(rawInfo W univ).space]
      ((v.realize W d).Y p.1 t) ν₀ := by
    obtain ⟨X,hx,he⟩ := local_info W a (d.region p.1 t)
    refine ⟨_,(hf.comp hx.measurable).stronglyMeasurable,?_⟩
    exact ((v.realize W d).local_test p.1 t).trans
      (he.mono fun _ hz => congrArg (v.F W d p.1 t) hz)
  have hu := (primitive_info W (a:=a) (j:=d.region p.1 t) hf (v.price W d p.1 t).1).congr
    ((v.realize W d).identity p.1 t).symm
  have hn : AEStronglyMeasurable[(rawInfo W univ).space]
      (scalarSample W (d.h p.2 t)) ν₀ :=
    ⟨_,(scalar_info W _).stronglyMeasurable,scalarSample_ae W _⟩
  have hh : AEStronglyMeasurable[(rawInfo W univ).space]
      (fun _ : ℕ → Ω => d.h p.2 t) ν₀ := ⟨_,stronglyMeasurable_const,.rfl⟩
  exact ((hy.smul hh).sub (hn.smul hu)).const_smul (-d.weight p.1 p.2/d.denom p.1)

variable {ρ : Measure Γ} [IsFiniteMeasure ρ]

theorem mean_reader (c : (v.motion W d).Charts ν₀ ρ) :
    ∃ U : localNoise univ → Directions n, StronglyMeasurable U ∧
      ∀ᵐ z ∂ν₀, U (rawRead W univ z) = (v.motion W d).average ρ z := by
  obtain ⟨Y,hy,he⟩ := c.average_info (rawInfo W univ).le (.of_forall (v.raw_info W d))
  change StronglyMeasurable[MeasurableSpace.comap (rawRead W univ) inferInstance] Y at hy
  obtain ⟨U,hu,h₀⟩ := hy.exists_eq_measurable_comp
  rw [h₀] at he
  exact ⟨U,hu,he.symm⟩

end Readings
end Raw
end Critical.Tangent.Cylindrical
