import Critical.TransitArcLegCopy

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 260000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegRebuildSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2
local instance arcLegRebuildFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcLegRebuildProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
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


variable {Γ Δ : Type} [MeasurableSpace Γ] [MeasurableSpace Δ]
    {X : Ω → Γ} {Y : Ω → Δ} {F : Γ × Δ → Op}

theorem split_integrable (hx : Measurable X) (hy : Measurable Y) (hf : StronglyMeasurable F)
    (hi : IndepFun X Y μ₀) (he : ∀ᵐ z ∂μ₀, F (X z,Y z) = Q z) (hq : Integrable Q μ₀) :
    Integrable (fun z => F (X z.1,Y z.2)) μ₂ := by
  have hd : IdentDistrib (fun z => (X z,Y z)) (Prod.map X Y) μ₀ μ₂ := by
    refine ⟨(hx.prodMk hy).aemeasurable,(hx.prodMap hy).aemeasurable,?_⟩
    exact ((indepFun_iff_map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable).mp hi).trans
      (Measure.map_prod_map _ _ hx hy)
  have hc : Integrable (fun z => F (X z,Y z)) μ₀ := hq.congr (he.mono fun _ hz => hz.symm)
  have hm := hf.comp_measurable (hx.prodMap hy)
  exact (integrable_norm_iff hm.aestronglyMeasurable).mp
    ((hd.comp hf.norm.measurable).integrable_iff.mp hc.norm)

theorem split_local {Ξ : Type} [MeasurableSpace Ξ] {X₀ : Ξ → Γ}
    (hx : Measurable X₀) (hy : Measurable Y) (hf : StronglyMeasurable F) :
    StronglyMeasurable (fun z : Ξ × Ω => F (X₀ z.1,Y z.2)) :=
  hf.comp_measurable (hx.prodMap hy)

end Critical.LinearFlow.Meter
