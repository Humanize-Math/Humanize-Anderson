import FixedMass.PhysicalCoarseHeatTests
import FixedMass.PhysicalNonlinearFlowKernel

/-! Exact residual heat tests for the nonlinear flow and jumps. The
zero-residual-time endpoint uses the original continuous test. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def unitCoarseResidualHeatTest (t : ℝ) (f : C(UnitTorus, ℝ)) : C(UnitTorus, ℝ) :=
  if ht : 0 < t then coarseRealHeatConvolution t ht f else f

theorem unitCoarseTestL2_residualHeatTest {t : ℝ} (ht : 0 ≤ t) (f : C(UnitTorus, ℝ)) :
    unitCoarseTestL2 (unitCoarseResidualHeatTest t f) = torusFourierHeat t ht (unitCoarseTestL2 f) := by
  by_cases h : 0 < t
  · rw [unitCoarseResidualHeatTest,dif_pos h,unitCoarseTestL2_heatConvolution]
  · have h₀ : t = 0 := le_antisymm (le_of_not_gt h) ht
    subst t
    rw [unitCoarseResidualHeatTest,dif_neg (not_lt.mpr le_rfl)]
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [torusFourierHeat_repr]
    simp [torusHeatSymbol]

set_option maxHeartbeats 850000 in
theorem measurable_unitCoarseResidualHeatTest_apply (f : C(UnitTorus, ℝ)) :
    Measurable (fun p : ℝ × UnitTorus ↦ unitCoarseResidualHeatTest p.1 f p.2) := by
  let E := ℝ × UnitTorus
  let Ξ := E × UnitTorus
  let G (p : Ξ) : ℝ × UnitTorus := (p.1.1,p.1.2-p.2)
  have hG : Measurable G := (measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).sub measurable_snd)
  let F (p : Ξ) := compactTorusHeat4 1 (G p).1 (G p).2 * f p.2
  have hF : Measurable F := ((compactTorusHeat4_joint_measurable 1).comp hG).mul
    (f.continuous.measurable.comp measurable_snd)
  let A (p : E) := ∫ y : UnitTorus, F (p,y)
  have hA : Measurable A := hF.stronglyMeasurable.integral_prod_right'.measurable
  let good : Set E := {p | 0 < p.1}
  have hGood : MeasurableSet good := measurableSet_lt measurable_const measurable_fst
  have hEq : (fun p : E ↦ unitCoarseResidualHeatTest p.1 f p.2) =
      (fun p ↦ if p ∈ good then A p else f p.2) := by
    funext p
    by_cases h : p ∈ good
    · have hp : 0 < p.1 := h
      rw [if_pos h,unitCoarseResidualHeatTest,dif_pos hp,coarseRealHeatConvolution_apply hp]
    · have hp : ¬ 0 < p.1 := h
      rw [if_neg h,unitCoarseResidualHeatTest,dif_neg hp]
  rw [hEq]
  exact hA.ite hGood (f.continuous.measurable.comp measurable_snd)

def physicalResidualTensorTest {I : Type*} [Fintype I] (a : I → ℝ)
    (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ) (r : ℝ) : C(UnitTorus × UnitTorus, ℝ) :=
  physicalCoarseTensorTest a (fun i ↦ unitCoarseResidualHeatTest (s i-r) (f i))
    (fun i ↦ unitCoarseResidualHeatTest (t i-r) (k i))

set_option maxHeartbeats 850000 in
theorem measurable_physicalResidualTensorTest_apply {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
    (a : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ) (r : Ω → ℝ) (hr : Measurable r) :
    Measurable (fun p : Ω × (UnitTorus × UnitTorus) ↦ physicalResidualTensorTest a f k s t (r p.1) p.2) := by
  let E := Ω × (UnitTorus × UnitTorus)
  have hL (i : I) : Measurable (fun p : E ↦ unitCoarseResidualHeatTest (s i-r p.1) (f i) p.2.1) :=
    (measurable_unitCoarseResidualHeatTest_apply (f i)).comp
      (((hr.comp measurable_fst).const_sub _).prodMk (measurable_fst.comp measurable_snd))
  have hR (i : I) : Measurable (fun p : E ↦ unitCoarseResidualHeatTest (t i-r p.1) (k i) p.2.2) :=
    (measurable_unitCoarseResidualHeatTest_apply (k i)).comp
      (((hr.comp measurable_fst).const_sub _).prodMk (measurable_snd.comp measurable_snd))
  change Measurable (fun p : E ↦ ∑ i, a i*unitCoarseResidualHeatTest (s i-r p.1) (f i) p.2.1*
    unitCoarseResidualHeatTest (t i-r p.1) (k i) p.2.2)
  exact Finset.measurable_sum _ fun i _ ↦ ((hL i).const_mul _).mul (hR i)

set_option maxHeartbeats 850000 in
theorem physicalFullKernelCellPairing_residualTensor_eq_operator
    {Ω I : Type*} [Fintype I] {r : ℝ} (hr : 0 < r)
    (V : Ω → UnitTorusOperator) (a : I → ℝ) (f k : I → C(UnitTorus, ℝ))
    (s t : I → ℝ) (hs : ∀ i, r ≤ s i) (ht : ∀ i, r ≤ t i) (p : Ω) :
    physicalFullKernelCellPairing hr V (physicalResidualTensorTest a f k s t r) univ p =
      ∑ i, a i*(⟪torusFourierHeat (s i) (hr.le.trans (hs i)) (unitCoarseTestL2 (f i)),
        V p (torusFourierHeat (t i) (hr.le.trans (ht i)) (unitCoarseTestL2 (k i)))⟫_ℂ).re := by
  rw [physicalResidualTensorTest,physicalFullKernelCellPairing_tensorTest_eq_heatPair]
  apply Finset.sum_congr rfl
  intro i _
  rw [unitCoarseTestL2_residualHeatTest (sub_nonneg.mpr (hs i)),
    unitCoarseTestL2_residualHeatTest (sub_nonneg.mpr (ht i)),
    unitCoarseTestL2_subtract_heat_times hr.le (hs i),unitCoarseTestL2_subtract_heat_times hr.le (ht i)]

end FixedMass
