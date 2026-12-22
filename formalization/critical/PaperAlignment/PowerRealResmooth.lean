import PaperAlignment.PowerRealAverage
import FixedMass.PhysicalNonlinearPointResmoothing

noncomputable section
namespace Critical.Tangent.Even
open MeasureTheory ProbabilityTheory PAM4D FixedMass FreeSum.RealOrder
open scoped ENNReal FixedMass
local instance realSigmaHeatFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local fun_prop] continuous_physicalHeatVector
set_option maxHeartbeats 420000
set_option Elab.async false
local notation "Pair" => UnitTorus × UnitTorus

/-- Smoothing for a further positive time contracts all pointwise complex
moments. The operator itself only needs a strongly measurable version. -/
theorem real_resmooth {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {V : Ω → UnitTorusOperator}
    (hV : AEStronglyMeasurable V μ) {t u : ℝ} (ht : 0 < t) (hu : 0 < u) (htu : t < u)
    {C p : ℝ} (hc : 0 ≤ C) (hp : 4 ≤ p) (c : ℂ)
    (h : ∀ x : Pair, eLpNorm (fun z => c * physicalHeatSmoothedKernel ht (V z) x)
       (ENNReal.ofReal p) μ ≤ ENNReal.ofReal C) (x : Pair) :
    eLpNorm (fun z => c * physicalHeatSmoothedKernel hu (V z) x)
       (ENNReal.ofReal p) μ ≤ ENNReal.ofReal C := by
  have hs : 0 < u-t := sub_pos.mpr htu
  let X := physicalHeatProbeMeasure (u-t) x.1
  let Y := physicalHeatProbeMeasure (u-t) x.2
  letI : IsProbabilityMeasure X := physicalHeatProbeMeasure_isProbability hs _
  letI : IsProbabilityMeasure Y := physicalHeatProbeMeasure_isProbability hs _
  let f (z : UnitTorusOperator × Pair) := c * physicalHeatSmoothedKernel ht z.1 z.2
  let F (z : Ω × Pair) := f (V z.1,z.2)
  have he : order (p-4) = ENNReal.ofReal p := by
    rw [order,order_eq,abs_of_nonneg (sub_nonneg.mpr hp),sub_add_cancel]
  have hg : Continuous f := by unfold f physicalHeatSmoothedKernel;fun_prop
  have hm (ν : Measure Pair) [IsProbabilityMeasure ν] : AEStronglyMeasurable F (μ.prod ν) := by
    have hh := hV.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_fst (ν:=ν))
    exact hg.comp_aestronglyMeasurable (hh.prodMk measurable_snd.aestronglyMeasurable)
  have hc' (y : Pair) : MomentBound μ (p-4) (fun z => F (z,y)) C := by
    refine ⟨hc,?_,by rw [he];exact h y⟩
    exact hg.comp_aestronglyMeasurable (hV.prodMk aestronglyMeasurable_const)
  have hb := (MomentBound.sections (p:=p-4) (F:=F) (ρ:=X.prod Y) hc (hm _) hc').avg.upper
  rw [he] at hb
  have hi : (fun z => c * physicalHeatSmoothedKernel hu (V z) x) =
      fun z => ∫ y, F (z,y) ∂X.prod Y := by
    funext z
    change c * physicalHeatSmoothedKernel hu (V z) (x.1,x.2) = _
    rw [physicalHeatSmoothedKernel_congr_time hu (add_pos hs ht) (sub_add_cancel u t).symm (V z) x.1 x.2,
      physicalHeatSmoothedKernel_integral_probeMeasure hs ht (V z) x.1 x.2,←integral_const_mul]
  rw [hi]
  exact hb

end Critical.Tangent.Even
end


