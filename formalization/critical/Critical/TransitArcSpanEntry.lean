import Critical.TransitArcSpanMaximum
import Critical.TransitArcSpanTransfer
import Critical.TransitArcLegTailCap

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local notation "ν₁" => (volume : Measure UnitTorus)
local instance arcSpanEntryFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcSpanEntrySpace : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Shield.Alarm.Mass Tangent.Even Stay.Source
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Q : Ω → Op} {r t A B C : ℝ} {a : Coordinates.Kinetic}
  {x y : UnitTorus} {hr : 0 < r}


theorem span_left (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (hA : 0 ≤ A)
    (hm : ∀ f, Measurable (fun z => Q z f)) (hb : ∀ z, ‖Q z‖ ≤ B)
    (hh : ∀ z, EntryPrice μ hr Q z y A) (x : UnitTorus) :
    EntryPrice μ hr (fun v => greenColumn t a ha * Q v) x y (t*A) := by
  let l : UnitTorus → E₀ →L[ℂ] ℂ := fun x => innerSL ℂ (physicalHeatVector hr x)
  exact span_fourth (F:=fun v => Q v (physicalHeatVector hr y)) (B:=B*‖physicalHeatVector hr y‖) (p:=(l x).comp (greenColumn t a ha)) (q:=l)
    ht hA (hm (physicalHeatVector hr y)).stronglyMeasurable
    (fun z => ((Q z).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (hb z) (norm_nonneg _))) hh (fun u _ h h' => span_maximum ht ha hr u h h' x)

theorem span_right (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (hA : 0 ≤ A)
    (hm : ∀ f, Measurable (fun z => Q z f)) (hb : ∀ z, ‖Q z‖ ≤ B)
    (hs : ∀ z f g, ⟪Q z f,g⟫_ℂ = ⟪f,Q z g⟫_ℂ)
    (hh : ∀ z, EntryPrice μ hr Q z x A) (y : UnitTorus) :
    EntryPrice μ hr (fun v => Q v * greenColumn t a ha) x y (t*A) := by
  refine Bound.major (span_left ht ha hA hm hb hh y) ?_ (.of_forall fun v => ?_)
  · exact ((innerSL ℂ (physicalHeatVector hr x)).continuous.measurable.comp
      (hm (greenColumn t a ha (physicalHeatVector hr y)))).aestronglyMeasurable
  simp only [physicalHeatSmoothedKernel,ContinuousLinearMap.mul_apply]
  have he (f g : E₀) : ⟪greenColumn t a ha f,g⟫_ℂ = ⟪f,greenColumn t a ha g⟫_ℂ :=
    (Modes.matrixHeat _ (Trajectory.Body.cube (0,0,a) ha)).sym_short _ f g
  rw [← hs,← he,norm_inner_symm]

theorem span_two (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (hA : 0 ≤ A)
    (hm : ∀ f, Measurable (fun z => Q z f)) (hb : ∀ z, ‖Q z‖ ≤ B)
    (hs : ∀ z f g, ⟪Q z f,g⟫_ℂ = ⟪f,Q z g⟫_ℂ)
    (hh : ∀ x y, EntryPrice μ hr Q x y A) (x y : UnitTorus) :
    EntryPrice μ hr (fun v => greenColumn t a ha * Q v * greenColumn t a ha) x y (t*(t*A)) := by
  simp_rw [mul_assoc]
  exact span_left (Q:=fun v => Q v * greenColumn t a ha) (hr:=hr) (y:=y)
    (B:=B*‖greenColumn t a ha‖) ht ha (mul_nonneg ht.le hA) (fun f => hm (greenColumn t a ha f))
    (fun z => (norm_mul_le (Q z) (greenColumn t a ha)).trans (mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _)))
    (fun z => span_right ht ha hA hm hb hs (fun l => hh l z) y) x

end Critical.LinearFlow.Meter
