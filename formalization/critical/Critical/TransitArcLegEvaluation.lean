import Critical.TransitArcLegPoint

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 260000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegEvaluationSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2
local instance arcLegEvaluationFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcLegEvaluationProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

open Shield Shield.Alarm Shield.Alarm.Mass Seed ProbabilityTheory
local notation "ν₁" => (volume : Measure UnitTorus)
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {t w A B K D κ R r : ℝ} {b : Seed.Cover w} {x y : UnitTorus} {u v : E₀}
  {M : Op}

open Tangent.Even Trajectory.FirstContact.Outer.Modulation
variable {Q : Ω → Op}
local notation "μ₀" => (P : Measure Ω)


variable {i j : Fin b.n} {hr : 0 < r}

def kernelEval (hr : 0 < r) (p : UnitTorus × UnitTorus) : Op →L[ℝ] ℂ :=
  ((innerSL ℂ (physicalHeatVector hr p.1)).comp
    (ContinuousLinearMap.apply ℂ E₀ (physicalHeatVector hr p.2))).restrictScalars ℝ

theorem kernelEval_eq (hr : 0 < r) (p : UnitTorus × UnitTorus) (M : Op) :
    kernelEval hr p M = physicalHeatSmoothedKernel hr M p := rfl

theorem kernel_joint (hq : StronglyMeasurable Q) (hr : 0 < r) :
    Measurable (fun z : (UnitTorus × UnitTorus) × Ω => physicalHeatSmoothedKernel hr (Q z.2) z.1) := by
  let f := fun p z => physicalHeatSmoothedKernel hr (Q z) p
  change Measurable (Function.uncurry f)
  refine measurable_uncurry_of_continuous_of_measurable
    (fun z => continuous_physicalHeatSmoothedKernel hr (Q z)) ?_
  intro p
  exact ((kernelEval hr p).continuous.comp_stronglyMeasurable hq).measurable

theorem block_measurable (hq : StronglyMeasurable Q) (b : Seed.Cover w) (i j : Fin b.n)
    (hr : 0 < r) : Measurable (fun z => blockSample b i j hr (Q z)) := by
  have he : Continuous (fun M : Op => blockSample b i j hr M) := by
    unfold blockSample padded
    exact (slice_continuous b i).comp
      (((continuous_const.mul continuous_id).mul continuous_const).clm_apply continuous_const)
  exact (he.comp_stronglyMeasurable hq).measurable

end Critical.LinearFlow.Meter
