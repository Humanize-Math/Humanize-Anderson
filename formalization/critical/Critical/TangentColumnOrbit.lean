import Critical.TangentFlowSpaceProbe
import Critical.TangentThirdShift
import FixedMass.PhysicalHeatCumulantSymmetry

/-! Spatially integrated heat energy gives each translated test for a covariant column. -/
noncomputable section
namespace Critical.Tangent.Cubic.Warm
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 370000
local notation "I" => PAM4D.Grid 4
local notation "H" => UnitTorusL2
local notation "ν₀" => (volume : Measure UnitTorus)
local notation "χ₀" => torusOperatorModeFn 1

variable {Z D : Type} [MeasurableSpace Z] [MeasurableSpace D] {μ : Measure Z}
open Tangent.Even

theorem point_energy [IsFiniteMeasure μ] {X : Z → H} {t C B : ℝ} (hm : Measurable X)
    (hh : ∀ z, ‖X z‖ ≤ C) (h : Capped μ 2 (fun z => wash t (X z)) B)
    (he : ∀ p q : UnitTorus,
      (∫ z, ‖⟪waveTest t p,X z⟫_ℂ‖^2 ∂μ) = ∫ z, ‖⟪waveTest t q,X z⟫_ℂ‖^2 ∂μ)
    (p : UnitTorus) : Capped μ 2 (fun z => ⟪waveTest t p,X z⟫_ℂ) B := by
  let f (z : Z × UnitTorus) := ‖⟪waveTest t z.2,X z.1⟫_ℂ‖^2
  have hc : Continuous (waveTest t) := continuous_physicalHeatVector _
  have hb : AEStronglyMeasurable f (μ.prod ν₀) :=
    ((hc.aestronglyMeasurable.snd.inner hm.aestronglyMeasurable.fst).norm).pow _
  have hX : Continuous (wash t) := (torusFourierHeat _ _).continuous
  have hv := h.bound ((hX.measurable.comp hm).aestronglyMeasurable)
  have hi : Integrable f (μ.prod ν₀) := by
    refine (integrable_prod_iff hb).mpr ⟨.of_forall fun z => ?_,?_⟩
    · exact ((hc.inner (continuous_const (y := X z))).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simp only [f,Real.norm_of_nonneg (sq_nonneg _),← wash_square]
    exact hv.mem.integrable_norm_pow (by decide)
  refine Bound.capped (Bound.of_moment (by decide) h.pos
    ((innerSL ℂ (waveTest t p)).measurable.comp hm).aestronglyMeasurable ?_ ?_)
  · refine (integrable_const ((‖waveTest t p‖*C)^2)).mono'
      ((aestronglyMeasurable_const.inner hm.aestronglyMeasurable).norm.pow _) ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hh z) (norm_nonneg _))) 2
  have hq := hv.moment (by decide)
  simp_rw [wash_square] at hq
  rw [integral_integral_swap hi] at hq
  refine le_trans (le_of_eq ?_) hq
  have hu := integral_congr_ae (μ:=ν₀) (.of_forall fun x => he x p)
  simpa using hu.symm

end Critical.Tangent.Cubic.Warm
