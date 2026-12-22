import Critical.RadialVelocity
import FixedMass.PhysicalArityMassModels

/-! Read the scalar observable and its jump from the unweighted heat tensor. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 270000

variable {Z : Type} [MeasurableSpace Z] {V D : Z → UnitTorusOperator}
    {a : RealAxis.HeatSymbol} {μ : Measure Z} [IsProbabilityMeasure μ] {x : ℝ}

namespace Mean


local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

theorem scalar_re (μ : Measure Z) [IsProbabilityMeasure μ] (x : ℝ)
    (h : Limited (fun _ : Fin 1 => V)) :
    (∫ z, Kernel.constant V z ∂μ) = (physicalArityFullMass μ (peeling x) V 1).re := by
  obtain ⟨B,hB,hb⟩ := h.size
  rw [physicalArityFullMass_one_eq_testedMean μ (peeling x) hB V (h.meas 0) (hb 0)]
  simp only [kernelPair,torusOperatorFourierBasis_apply]
  have hi : Integrable (fun z => ⟪unitVector,V z unitVector⟫_ℂ) μ := by
    refine (integrable_const B).mono'
      (((continuous_const (y := unitVector)).inner (𝕜 := ℂ) continuous_id).measurable.comp
        (h.meas 0 unitVector)).aestronglyMeasurable ?_
    have he : ‖unitVector‖ = 1 := (torusOperatorMode_orthonormal 1).norm_eq_one _
    filter_upwards with z
    refine (norm_inner_le_norm _ _).trans ?_
    rw [he,one_mul]
    exact ((V z).le_opNorm _).trans (by rw [he,mul_one]; exact hb 0 z)
  exact integral_re (𝕜 := ℂ) hi

theorem change_le_range {U : Z → UnitTorusOperator} (μ : Measure Z) [IsProbabilityMeasure μ]
    (x : ℝ) (hv : Limited (fun _ : Fin 1 => V)) (hu : Limited (fun _ : Fin 1 => U)) :
    |(∫ z, Kernel.constant V z ∂μ) - ∫ z, Kernel.constant U z ∂μ| ≤ rangeAt μ V U 1 x := by
  letI : BorelSpace (Ends (Fin 1)) := ends_borel
  have hi := (hv.cont μ (peeling x)).integrable_of_hasCompactSupport
    (μ := volume) (HasCompactSupport.of_compactSpace _)
  have hj := (hu.cont μ (peeling x)).integrable_of_hasCompactSupport
    (μ := volume) (HasCompactSupport.of_compactSpace _)
  rw [scalar_re μ x hv,scalar_re μ x hu,← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  unfold physicalArityFullMass
  rw [← integral_sub hi hj]
  exact norm_integral_le_integral_norm _

theorem scalar_first (hl : Limited (fun _ : Fin 1 => V)) (hs : Stationary μ V x) :
    |∫ z, Kernel.constant V z ∂μ| ≤ ∫ y, ‖first μ V x y‖ := by
  let e := physicalMeanEndpointOrder
  let F := tensor (I := Fin 1) μ V x
  have hc : Continuous F := hl.cont μ (peeling x)
  have hm : (∫ z, first μ V x z) = physicalArityFullMass μ (peeling x) V 1 := by
    have he := wilsonEndpointRelativeMass_eq_global e.symm F hc (station hs)
    simpa only [one_pow,one_smul,F,physicalArityFullMass,wilsonEndpointRelativeProfile,
      first,physicalRelativeCumulant,Equiv.symm_symm,e,tensor] using he
  rw [scalar_re μ x hl,← hm]
  exact (Complex.abs_re_le_norm _).trans (norm_integral_le_integral_norm _)

theorem load_one (hl : Limited (fun _ : Fin 1 => V)) (hs : Stationary μ V x) :
    loadAt μ V 1 x = ∫ y, ‖first μ V x y‖ := by
  letI : BorelSpace (Ends (Fin 1)) := ends_borel
  have hi := (hl.cont μ (peeling x)).integrable_of_hasCompactSupport
    (μ := volume) (HasCompactSupport.of_compactSpace _)
  exact integral_norm_stationary_endpointKernel_eq_relative _ hi (station hs) physicalMeanEndpointOrder

theorem load_two (hl : Limited (fun _ : Fin 2 => V)) (hs : Stationary μ V x) :
    loadAt μ V 2 x = ∫ y, ‖second μ V x y‖ := by
  letI : BorelSpace (Ends (Fin 2)) := ends_borel
  have hi := (hl.cont μ (peeling x)).integrable_of_hasCompactSupport
    (μ := volume) (HasCompactSupport.of_compactSpace _)
  exact integral_norm_stationary_endpointKernel_eq_relative _ hi (station hs) coarseCovarianceOrder

end Mean
end Critical.Shield.Alarm.Mass.Force
