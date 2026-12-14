import FixedMass.PhysicalMarkedValidStationarity
import FixedMass.ScreeningMultiplication
import FixedMass.ScreenedInverse
import FixedMass.PhysicalValidPrefixGap

/-! Measurability, stationarity and a deterministic operator bound for
the marked tests on the valid geometric prefix law. -/

open Function MeasureTheory PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance physicalMarkedProjectedProbeDataUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem validMarked_operator_eq_at_schedule_prefix
    {Ω : Type*} [MeasurableSpace Ω] {m : ℝ} (hm : 0 < m)
    {n ℓ : ℕ} (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius) (h : ℓ ≤ n)
    (p : Ω × (Fin n → UnitTorusCandidate)) (hp : validScreeningSample p = p)
    (K : UnitTorusOperator) :
    effectiveMarked K ((physicalScreeningValidOnProduct hm U (q ∘ Fin.castLE h)).operator (screeningPrefixView h p)) =
      effectiveMarked K ((physicalScreeningOnSchedulePrefix m hm U q h).operator p) := by
  have hv : validScreeningSample (screeningPrefixView h p) = screeningPrefixView h p := by
    calc
      _ = screeningPrefixView h (validScreeningSample p) := rfl
      _ = _ := congrArg (screeningPrefixView h) hp
  rw [physicalScreeningValidOnProduct_operator,hv,physicalScreeningOnSchedulePrefix_operator]
  rfl

set_option maxHeartbeats 1300000 in
theorem exists_physical_validMarked_projected_probe_data
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m τ t ε B δ : ℝ} (hm : 0 < m) (hτ : 0 < τ) (ht : 0 < t) (hε : 0 < ε)
    (hB : 0 ≤ B) (hδ : 0 < δ)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (strength C L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius) :
    let μ := physicalScreeningProductLaw P L q
    let U := physicalScreeningValidOnProduct hm
      (clampedScreeningInitial hB strength ε C (φ.sample W ε) (φ.measurable_sample W ε)) q
    let K := cutoffGreen m τ hm hτ
    let J (p : Ω × (Fin n → UnitTorusCandidate)) := effectiveMarked K (U.operator p)
    (∀ p (v : UnitTorusDomain), (δ/τ)*‖(v : UnitTorusL2)‖^2 ≤
      (⟪(v : UnitTorusL2),screenedOperator m τ hm hτ (U.operator p) v⟫_ℂ).re) →
    ∃ M ≥ 0, (∀ f, Measurable (fun p => J p f)) ∧ (∀ p, ‖J p‖ ≤ M) ∧
      ∀ a z, (∫ p,physicalHeatSmoothedKernel ht (J p) (a+z.1,a+z.2) ∂μ) =
        ∫ p,physicalHeatSmoothedKernel ht (J p) z ∂μ := by
  intro μ U K J hGap
  let c := (δ/τ)⁻¹
  let M := (1+c*U.bound)^2
  have hc : 0 ≤ c := inv_nonneg.mpr (div_nonneg hδ.le hτ.le)
  have hC : 0 ≤ 1+c*U.bound := add_nonneg zero_le_one (mul_nonneg hc U.bound_nonneg)
  have hOne : ‖(1 : UnitTorusOperator)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by intro x; simp)
  have hInv (p : Ω × (Fin n → UnitTorusCandidate)) : IsUnit (1 - U.operator p*K) :=
    screenedFactor_isUnit_of_positive_gap hm hτ (div_pos hδ hτ) (U.operator p)
      (U.operator_inner_symmetric p) (hGap p)
  refine ⟨M,sq_nonneg _,measurable_effectiveMarked_apply U.operator U.bound_nonneg U.operator_norm_le
    U.operator_measurable hm hτ hInv,?_,?_⟩
  · intro p
    let R := screenedInverse m τ hm hτ (U.operator p)
    have hR : ‖R‖ ≤ c := (screenedInverse_of_positive_gap hm hτ (div_pos hδ hτ)
      (U.operator p) (U.operator_inner_symmetric p) (hGap p)).2
    have hL : ‖1+U.operator p*R‖ ≤ 1+c*U.bound := by
      refine (norm_add_le _ _).trans ?_
      exact add_le_add hOne (((norm_mul_le _ _).trans
        (mul_le_mul (U.operator_norm_le p) hR (norm_nonneg _) U.bound_nonneg)).trans_eq
          (mul_comm _ _))
    have hRight : ‖1+R*U.operator p‖ ≤ 1+c*U.bound := by
      refine (norm_add_le _ _).trans ?_
      exact add_le_add hOne ((norm_mul_le _ _).trans
        (mul_le_mul hR (U.operator_norm_le p) (norm_nonneg _) hc))
    change ‖effectiveMarked K (U.operator p)‖ ≤ _
    rw [show K = cutoffGreen m τ hm hτ from rfl, (effective_fields_eq_of_screenedInverse hm hτ (hInv p)).2]
    exact ((norm_mul_le _ _).trans (mul_le_mul hL hRight (norm_nonneg _) hC)).trans_eq
      ((pow_two (1+c*U.bound)).symm)
  · intro a z
    exact physicalMarkedValid_mean_translate hm hτ ht hε hB φ W strength C L q true a z

end FixedMass
