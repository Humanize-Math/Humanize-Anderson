import Critical.TangentFlowSpaceLift
import Critical.TangentFlowSpaceAppend
import Critical.AnnulusAtlasProjection

/-! Disjoint raw projections give independent Gaussian lines and the exact rotation. -/
noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance spaceRegionLiftFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


namespace Raw
open Channel



local instance spaceRegionLiftSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spaceRegionLiftBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩



variable {Γ I : Type} [MeasurableSpace Γ] {a : Fin n → Channel} {A : ℝ}


variable [StandardBorelSpace Ω] [Nonempty Ω]

namespace Readings

variable (v : Readings a Γ I A) (d : Stencil Γ I n A)


theorem regionLift {m : ℕ} (hl : n ≤ m) (b : Fin m → Channel)
    (J : Directions n →L[ℝ] Bundle b)
    (hj : ∀ u, Channel.inject b (appendNoise hl u) = J u)
    (L : Bundle a →L[ℝ] Bundle b)
    (hL : ∀ u, L (Channel.inject a u) = J u)
    (t : Γ) (p : I × I) (hp : p ∈ d.active) :
    ∃ c : (v.motion W d).chart ν₀ t p, c.Regular ∧
      Nonempty (Spin c (record W b) J (d.h p.2 t)) := by
  let k := d.region p.1 t
  let X := Raw.localField W a k
  let g := v.F W d p.1 t
  have ht := (Raw.local_test W a k).measured
  have hm : Measurable g :=
    (v.measured_F W d p.1).comp (measurable_const.prodMk measurable_id)
  have hs : Integrable (fun x => g x^2) ((ν₀).map X) :=
    (integrable_map_measure (hm.pow_const 2).aestronglyMeasurable
      ht.aemeasurable).mpr (v.price W d p.1 t).1
  have hc : (∫ x, g x ∂(ν₀).map X) = 0 := by
    rw [integral_map ht.aemeasurable hm.aestronglyMeasurable]
    exact (v.price W d p.1 t).2.1
  have hy : Measurable ((v.realize W d).Y p.1 t) :=
    ((v.realize W d).tested p.1).comp (measurable_const.prodMk measurable_id)
  have hn : Measurable (scalarSample W (d.h p.2 t)) :=
    (scalarSample_measurable W (d.measured p.2)).comp (measurable_const.prodMk measurable_id)
  obtain ⟨c,hc,_,he⟩ := Projection.extended_slot W (Raw.local_test W a k)
    (appendNoise hl) (appendNoise_read W hl)
    (Channel.test W b) hj
    (L.comp (ContinuousLinearMap.fst ℝ (Bundle a) (Raw.Source n)))
    (fun z => hL (k z))
    (d.unit t _ hp) (d.perpendicular t _ hp) (Raw.local_square W a k)
    hm hs hc hy hn ((v.realize W d).local_test p.1 t)
    (scalarSample_ae W _) ((v.realize W d).identity p.1 t)
  exact ⟨c,hc,he⟩

end Readings
end Raw
end Critical.Tangent.Cylindrical



