import Critical.TransitArcSpanEntry
import Critical.TransitArcSpanPrice

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local notation "ν₁" => (volume : Measure UnitTorus)
local instance arcSpanSandwichFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcSpanSandwichSpace : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Shield.Alarm.Mass Tangent.Even Stay.Source
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Q : Ω → Op} {r t A B C : ℝ} {a : Coordinates.Kinetic}
  {x y : UnitTorus} {hr : 0 < r}


open Shield.Alarm.OffBall.Source

theorem span_scaled (ht : 0 < t) (hu : t ≤ 1) (ha : ‖a‖ ≤ 1/8)
    (hA : 0 ≤ A) (hm : ∀ f, Measurable (fun z => Q z f)) (hb : ∀ z, ‖Q z‖ ≤ B)
    (hs : ∀ z f g, ⟪Q z f,g⟫_ℂ = ⟪f,Q z g⟫_ℂ)
    (hh : ∀ x y, EntryPrice μ hr Q x y A) (x y : UnitTorus) :
    EntryPrice μ hr (fun v => (refSum t a 0:ℂ) •
      (greenColumn t a ha * Q v * greenColumn t a ha)) x y (2*t*A) := by
  obtain ⟨hp,hp'⟩ := shape_zero ht hu ha
  have he := Bound.scale (span_two ht ha hA hm hb hs hh x y) (refSum t a 0)
  rw [Real.norm_of_nonneg hp.le] at he
  have hw : refSum t a 0*(t*(t*A)) ≤ 2*t*A := by
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by rw [mul_comm]; exact hp') ht.le) hA
  have hf := he.mono hw
  simp only [EntryPrice,physicalHeatSmoothedKernel,ContinuousLinearMap.smul_apply,
    inner_smul_right,Complex.real_smul] at hf ⊢
  exact hf

variable {w N M ξ : ℝ}

theorem span_priced (hw : 0 < w) (hu : w^2 ≤ 1) (ha : ‖a‖ ≤ 1/8)
    (hc : 0 ≤ C) (hn : 0 < N) (hm : 1 ≤ M) (he : SpanPrice C ξ N M)
    (hQ : ∀ f, Measurable (fun z => Q z f)) (hb : ∀ z, ‖Q z‖ ≤ B)
    (hs : ∀ z f g, ⟪Q z f,g⟫_ℂ = ⟪f,Q z g⟫_ℂ)
    (hh : ∀ x y, EntryPrice μ hr Q x y
      (Arc.weight w x y*(C*Arc.Scale.price M 4/w^6))) (x y : UnitTorus) :
    EntryPrice μ hr (fun v => (refSum (w^2) a 0:ℂ) •
      (greenColumn (w^2) a ha * Q v * greenColumn (w^2) a ha))
      x y (w^2*(Real.sqrt N)⁻¹/blockScale w*N^(ξ/256)) := by
  have hp := Arc.Scale.pos hm 4
  have h₀ : 0 ≤ C*Arc.Scale.price M 4/w^6 := by positivity
  refine Bound.mono (span_scaled (sq_pos_of_pos hw) hu ha h₀ hQ hb hs ?_ x y)
    (he.pay hw hn)
  intro p q
  refine Bound.mono (hh p q) (mul_le_of_le_one_left h₀ ?_)
  unfold Arc.weight physicalNonlinearWeight
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))

end Critical.LinearFlow.Meter
