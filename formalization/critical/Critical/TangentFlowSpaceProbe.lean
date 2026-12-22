import Critical.TangentFlowSpaceRoom
import Critical.TangentFlowSpaceTrials


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowSpaceProbeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
set_option synthInstance.maxSize 1024
open ProbabilityTheory
open scoped NNReal
local notation "χ" => compactTorusCharacter 1

local notation "ν" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
variable {s : ℝ} {Q : Measure UnitTorus}
local instance ovSpaceProbeProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {r d b C A B g H : ℝ} {n : ℕ} {u : ℂ}
open scoped ENNReal

open Tangent.Even
local notation "H₀" => UnitTorusL2
local instance ovSpaceProbeTop : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

def waveTest (t : ℝ) (x : UnitTorus) : H₀ :=
  physicalHeatVector (div_pos (pos t) (by norm_num : (0:ℝ) < 16)) x

theorem wash_square (t : ℝ) (X : H₀) :
    ‖wash t X‖^2 = ∫ x, ‖⟪waveTest t x,X⟫_ℂ‖^2 ∂(volume : Measure UnitTorus) := by
  apply Complex.ofReal_injective
  rw [← (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (wash t X)).trans (Complex.ofReal_pow ‖wash t X‖ 2).symm,
    L2.inner_def,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [physicalHeat_apply_eventuallyEq_inner (div_pos (pos t)
    (by norm_num : (0:ℝ)<16)) X] with x hx
  change wash t X x = ⟪waveTest t x,X⟫_ℂ at hx
  rw [hx,(inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _).trans (Complex.ofReal_pow ‖⟪waveTest t x,X⟫_ℂ‖ 2).symm]

theorem wash_bound [IsFiniteMeasure μ] {X : Ω → H₀}
    (hm : AEStronglyMeasurable X μ)
    (ht : ∀ x : UnitTorus, Capped μ 2 (fun z => ⟪waveTest t x,X z⟫_ℂ) B) :
    Bound μ 2 (fun z => wash t (X z)) B := by
  let f (z : Ω × UnitTorus) := ‖⟪waveTest t z.2,X z.1⟫_ℂ‖^2
  have hh (x : UnitTorus) := (ht x).bound (aestronglyMeasurable_const.inner hm)
  have hc : Continuous (waveTest t) := continuous_physicalHeatVector _
  have hb : AEStronglyMeasurable f (μ.prod (volume : Measure UnitTorus)) :=
    ((hc.aestronglyMeasurable.snd.inner hm.fst).norm).pow _
  have hi : Integrable f (μ.prod (volume : Measure UnitTorus)) := by
    refine (integrable_prod_iff' hb).mpr ⟨.of_forall fun x => ?_,?_⟩
    · simpa only [f] using (hh x).mem.integrable_norm_pow (by decide)
    refine Integrable.mono' (integrable_const (B^2)) hb.norm.prod_swap.integral_prod_right' ?_
    refine .of_forall fun x => ?_
    simp only [f,Real.norm_of_nonneg (sq_nonneg _)]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    exact (hh x).moment (by decide)
  refine Bound.of_moment (by decide) (ht 0).pos
    (Continuous.comp_aestronglyMeasurable (show Continuous (wash t) from
      (torusFourierHeat (radiusTime t/16) (L:=1) (div_nonneg (pos _).le (by norm_num))).continuous) hm) ?_ ?_
  · simp_rw [wash_square]
    exact hi.integral_prod_left
  simp_rw [wash_square]
  rw [integral_integral_swap hi]
  refine (integral_mono hi.integral_prod_right (integrable_const (B^2))
    (fun x => (hh x).moment (by decide))).trans_eq ?_
  simp

end Warm

end Critical.Tangent.Cubic
