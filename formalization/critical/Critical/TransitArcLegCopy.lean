import Critical.TransitArcLegAverage

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 260000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegCopySeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2
local instance arcLegCopyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcLegCopyProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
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


variable {U : Ω × Ω → Op}


local notation "μ₂" => (Measure.prod μ₀ μ₀)

def SameKernel (P : ProbabilityMeasure Ω) (hr : 0 < r) (Q : Ω → Op) (U : Ω × Ω → Op) :=
  ∀ p : UnitTorus × UnitTorus,
    IdentDistrib (fun z => physicalHeatSmoothedKernel hr (Q z) p)
      (fun z => physicalHeatSmoothedKernel hr (U z) p) (P : Measure Ω)
        ((P : Measure Ω).prod (P : Measure Ω))

theorem KernelMoments.copy (h : KernelMoments P hr Q x y w 4 A)
    (hu : StronglyMeasurable U) (hd : SameKernel P hr Q U) :
    KernelMoments (twoCopies P) hr U x y w 4 A := by
  refine ⟨kernel_joint hu hr,?_⟩
  filter_upwards [h.2] with p hp
  exact ⟨hp.pos,(hd p).aemeasurable_snd.aestronglyMeasurable,
    ((hd p).eLpNorm_eq 4).symm.le.trans hp.upper⟩

theorem same_kernel_of_split {Γ Δ : Type} [MeasurableSpace Γ] [MeasurableSpace Δ]
    {X : Ω → Γ} {Y : Ω → Δ} {F : Γ × Δ → Op} (hr : 0 < r)
    (hx : Measurable X) (hy : Measurable Y) (hf : StronglyMeasurable F)
    (hi : IndepFun X Y μ₀) (he : ∀ᵐ z ∂μ₀, F (X z,Y z) = Q z) :
    SameKernel P hr Q (fun z => F (X z.1,Y z.2)) := by
  have hd : IdentDistrib (fun z => (X z,Y z)) (Prod.map X Y) μ₀ μ₂ := by
    refine ⟨(hx.prodMk hy).aemeasurable,(hx.prodMap hy).aemeasurable,?_⟩
    exact ((indepFun_iff_map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable).mp hi).trans
      (Measure.map_prod_map _ _ hx hy)
  intro p
  have hm := ((kernelEval hr p).continuous.comp_stronglyMeasurable hf).measurable
  have he' : (fun z => physicalHeatSmoothedKernel hr (Q z) p) =ᵐ[μ₀]
      ((kernelEval hr p) ∘ F) ∘ (fun z => (X z,Y z)) :=
    he.mono fun _ hz => congrArg (kernelEval hr p) hz.symm
  exact (IdentDistrib.of_ae_eq (hm.comp (hx.prodMk hy)).aemeasurable he'.symm).symm.trans (hd.comp hm)

end Critical.LinearFlow.Meter
