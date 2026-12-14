import FixedMass.PhysicalNonlinearPointInterval
import FixedMass.PhysicalNonlinearPointTest
import FixedMass.PhysicalNonlinearScheduleGeometry

/-! The exact pointwise tested cutoff-flow primitive and its late
large-deviation estimate. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Interval

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem physicalNormalizedPointFlow_interval_eq_sub
    {Ω : Type*} [MeasurableSpace Ω] {m r₀ θ a b : ℝ}
    (hm : 0 < m) (hr₀ : 0 < r₀) (hθ : 0 < θ) (hab : a ≤ b)
    (U : ScreeningPotentialSection Ω) (R : ℝ) (x y : UnitTorus) (ω : Ω)
    (hUnit : ∀ v ∈ Icc a b, IsUnit (1-U.operator ω*cutoffGreenLog m hm r₀ v)) :
    let V (v : ℝ) := ordinaryEffectivePath hm r₀ U.operator v ω
    (∫ v in a..b, physicalNormalizedPointFlow hm hr₀ hθ U R x y ω v) =
      R^6*((physicalHeatSmoothedKernel hθ (V b) (x,y)).re-
        (physicalHeatSmoothedKernel hθ (V a) (x,y)).re) := by
  intro V
  have hτ : 0 < θ/2 := div_pos hθ (by norm_num)
  let F := physicalMixedHeatTensorFunctional (fun _ : Unit ↦ R^6)
    (fun _ ↦ unitTorusRealHeatBump hτ x) (fun _ ↦ unitTorusRealHeatBump hτ y)
    (fun _ ↦ θ/2) (fun _ ↦ θ/2) (fun _ ↦ hτ.le) (fun _ ↦ hτ.le)
  have hF (A : UnitTorusOperator) : F A = R^6*(physicalHeatSmoothedKernel hθ A (x,y)).re := by
    have h := physicalMixedHeatTensorFunctional_pointKernel hτ hτ R x y A
    have hEq : physicalHeatSmoothedKernel (add_pos hτ hτ) A (x,y) = physicalHeatSmoothedKernel hθ A (x,y) :=
      physicalHeatSmoothedKernel_congr_time (add_pos hτ hτ) hθ (by ring) A x y
    exact h.trans (congrArg (fun z : ℂ ↦ R^6*z.re) hEq)
  let D v := V v*cutoffHeatLog m hr₀ v*V v
  have hV (v : ℝ) (hv : v ∈ Icc a b) : HasDerivAt V (D v) v :=
    effective_potential_log_derivative hm hr₀ (hUnit v hv)
  have hCv : ContinuousOn V (Icc a b) := fun v hv ↦ (hV v hv).continuousAt.continuousWithinAt
  have hCd : ContinuousOn D (Icc a b) := (hCv.mul (continuousOn_cutoffHeatLog hm hr₀)).mul hCv
  have hI : IntervalIntegrable D volume a b := hCd.intervalIntegrable_of_Icc hab
  have hStep : V b-V a = ∫ v in a..b, D v :=
    effective_potential_log_sub_eq_integral hm hr₀ hab (U.operator ω) hUnit
  have hEq (v : ℝ) : physicalNormalizedPointFlow hm hr₀ hθ U R x y ω v = F (D v) := (hF (D v)).symm
  simp_rw [hEq]
  rw [F.intervalIntegral_comp_comm hI,← hStep,F.map_sub,hF,hF,mul_sub]

theorem nonlinear_comparable_scale_count_le
    {η δ : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1) (hδ : 0 < δ) (s : Finset ℕ)
    (hScale : ∀ j ∈ s, 1/2 ≤ η*Real.exp (-δ*(j:ℝ))) :
    (s.card:ℝ) ≤ 1+|Real.log (1/2)|/δ := by
  simpa only [Real.one_rpow,mul_one,Real.log_one,mul_zero,add_zero] using
    nonlinear_geometric_schedule_count_le (show (1:ℝ) ≤ 1 from le_rfl) hη hη₁ hδ (by norm_num : (0:ℝ) < 1/2) s
      (by simpa only [Real.one_rpow,mul_one] using hScale)

end FixedMass
