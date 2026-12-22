import Critical.TransitArcLegKernel
import Critical.TransitArcSpreadHeat

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 260000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegFlatSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2
local instance arcLegFlatFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcLegFlatProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

open Shield Shield.Alarm Shield.Alarm.Mass Seed ProbabilityTheory
local notation "ν₁" => (volume : Measure UnitTorus)
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {t w A B K D κ R r : ℝ} {b : Seed.Cover w} {x y : UnitTorus} {u v : E₀}
  {M : Op}

open RealAxis
local notation "I" => Grid 4
variable {a L : Coordinates.Kinetic}

def flatLeg : HeatSymbol where
  ω := massiveFrequency 1
  lower k := by linarith only [massiveFrequency_pos zero_lt_one k]
  upper k := by
    have hh : 0 ≤ frequency k := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [show massiveFrequency 1 k = 1+frequency k from rfl]
    linarith only [hh]

theorem flat_rate (t : ℝ) (k : I) : stripRate flatLeg t k = t/512*frequency k := by
  have he : frequency 0 = 0 := by norm_num [frequency,gridPoint]
  have hf (l : I) : flatLeg.ω l = 1+frequency l := rfl
  rw [stripRate,hf,hf,he,add_zero,add_sub_cancel_left]

theorem flat_heat (ht : 0 < t) (hr : 0 < t/512) :
    stripHeat flatLeg t = torusFourierHeat (t/512) hr.le := by
  apply ContinuousLinearMap.ext
  intro f
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [strip_repr flatLeg ht,flat_rate,torusFourierHeat_repr,torusHeatSymbol,
    Complex.ofReal_exp,Complex.ofReal_neg]
  rfl

theorem flat_padded (ht : 0 < t) (hr : 0 < t/512) (M : Op) :
    stripHeat flatLeg t*M*stripHeat flatLeg t = padded hr M := by
  rw [flat_heat ht hr]
  rfl

theorem flat_commute (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (L : Coordinates.Kinetic) :
    stripJet flatLeg t a L*stripHeat flatLeg t =
      stripHeat flatLeg t*stripJet flatLeg t a L := by
  apply ContinuousLinearMap.ext
  intro f
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,stripJet,
    harmonics_repr (strip_sum flatLeg ht ha L),strip_repr flatLeg ht,strip_repr flatLeg ht,
    harmonics_repr (strip_sum flatLeg ht ha L),mul_left_comm]

end Critical.LinearFlow.Meter
