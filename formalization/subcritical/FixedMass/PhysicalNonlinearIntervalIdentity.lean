import FixedMass.PhysicalNonlinearTestPairing
import FixedMass.PhysicalNonlinearPrefix

/-! On a fixed screening interval the literal real tested nonlinear
time integral is the increment of the same operator pairing. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace Interval

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem monotone_cutoffTime (r₀ : ℝ) : Monotone (cutoffTime r₀) := by
  intro u v huv
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left huv (by norm_num))) (sq_nonneg _)

theorem physicalScreeningGapAt_isUnit_cutoffGreenLog
    {Ω : Type*} [MeasurableSpace Ω] {m δ r₀ : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hr₀ : 0 < r₀) (U : ScreeningPotentialSection Ω) (ω : Ω) (v : ℝ)
    (hGap : physicalScreeningGapAt m hm (mul_pos hr₀ (Real.exp_pos v)) δ (U.operator ω)) :
    IsUnit (1-U.operator ω*cutoffGreenLog m hm r₀ v) := by
  let ρ := r₀*Real.exp v
  have hρ : 0 < ρ := mul_pos hr₀ (Real.exp_pos _)
  rw [cutoffGreenLog,cutoffTime_eq_logRadius_sq,cutoffGreenPath_of_pos hm (sq_pos_of_pos hρ)]
  exact screenedFactor_isUnit_of_positive_gap hm (sq_pos_of_pos hρ)
    (div_pos hδ (sq_pos_of_pos hρ)) (U.operator ω) (U.operator_inner_symmetric ω) hGap

set_option maxHeartbeats 1300000 in
theorem physicalFrozenNonlinearPairing_residualTensor_interval_eq_sub
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {m r₀ α a b : ℝ}
    (hm : 0 < m) (hr₀ : 0 < r₀) (hα : 0 < α) (hα' : α < 1/2) (hab : a ≤ b)
    (U : ScreeningPotentialSection Ω) (ω : Ω)
    (hUnit : ∀ v ∈ Icc a b, IsUnit (1-U.operator ω*cutoffGreenLog m hm r₀ v))
    (c : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ)
    (hs : ∀ i, α*cutoffTime r₀ b ≤ s i) (ht : ∀ i, α*cutoffTime r₀ b ≤ t i) :
    let ψ (p : ℝ × (UnitTorus × UnitTorus)) := physicalResidualTensorTest c f k s t (α*cutoffTime r₀ p.1) p.2
    let V (v : ℝ) := ordinaryEffectivePath hm r₀ U.operator v ω
    let F := physicalMixedHeatTensorFunctional c f k s t
      (fun i ↦ (mul_pos hα (cutoffTime_pos hr₀ b)).le.trans (hs i))
      (fun i ↦ (mul_pos hα (cutoffTime_pos hr₀ b)).le.trans (ht i))
    (∫ v in a..b, physicalFrozenNonlinearPairing hm hr₀ hα U.operator ψ univ v ω) = F (V b)-F (V a) := by
  intro ψ V F
  let D (v : ℝ) := V v*cutoffHeatLog m hr₀ v*V v
  have hV (v : ℝ) (hv : v ∈ Icc a b) : HasDerivAt V (D v) v :=
    effective_potential_log_derivative hm hr₀ (hUnit v hv)
  have hcV : ContinuousOn V (Icc a b) := fun v hv ↦ (hV v hv).continuousAt.continuousWithinAt
  have hcD : ContinuousOn D (Icc a b) := (hcV.mul (continuousOn_cutoffHeatLog hm hr₀)).mul hcV
  have hD : IntervalIntegrable D volume a b := hcD.intervalIntegrable_of_Icc hab
  have hFTC : V b-V a = ∫ v in a..b, D v :=
    effective_potential_log_sub_eq_integral hm hr₀ hab (U.operator ω) hUnit
  have hEq : (∫ v in a..b, physicalFrozenNonlinearPairing hm hr₀ hα U.operator ψ univ v ω) =
      ∫ v in a..b, F (D v) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab]
    intro v hv
    have hθ : α*cutoffTime r₀ v ≤ α*cutoffTime r₀ b :=
      mul_le_mul_of_nonneg_left (monotone_cutoffTime r₀ hv.2) hα.le
    exact physicalFrozenNonlinearPairing_residualTensor_eq_tested_operator hm hr₀ hα hα'
      U ω v (hUnit v hv) c f k s t (fun i ↦ hθ.trans (hs i)) (fun i ↦ hθ.trans (ht i))
  rw [hEq,F.intervalIntegral_comp_comm hD,← hFTC,F.map_sub]

end FixedMass
