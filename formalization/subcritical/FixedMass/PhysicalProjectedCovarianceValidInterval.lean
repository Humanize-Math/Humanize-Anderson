import FixedMass.PhysicalValidProjectedGenerator
import FixedMass.PhysicalProjectedCumulantInterval
import FixedMass.PhysicalScreeningFlowGap
import FixedMass.PhysicalCovarianceAnchor

/-! The projected physical covariance on a fixed screened interval:
its actual source is integrated with a quadratic clock decay. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Classical InnerProductSpace

noncomputable section
namespace FixedMass

local instance physicalValidVariableCovarianceUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1500000 in
theorem exists_validProjectedCovarianceInterval_variable_le {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1/4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {m r₀ ε B : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hε : 0 < ε) (hB : 0 ≤ B)
      (strength counterterm L : ℝ) {n : ℕ} (Q : Fin n → ScreeningRadius)
      {a b T c : ℝ} (hab : a ≤ b) (hbT : b ≤ T) (hc : 0 < c) (D : ℝ → ℝ),
      let μ := physicalScreeningProductLaw P L Q
      let U := physicalScreeningValidOnProduct hm (clampedScreeningInitial hB strength ε counterterm
        (φ.sample W ε) (φ.measurable_sample W ε)) Q
      let r (s : ℝ) := Real.exp s*r₀
      let ht := mul_pos hα (sq_pos_of_pos (mul_pos (Real.exp_pos T) hr₀))
      let V := ordinaryEffectivePath hm r₀ U.operator
      let q (s : ℝ) := physicalArityProfile μ (mul_pos hα (cutoffTime_pos hr₀ s)) (V s) (r s) 8
      let F (s : ℝ) := physicalRelativeCumulant μ ht (fun _ : Fin 2 ↦ V s) coarseCovarianceOrder
      let Z (s : ℝ) := ordinaryCumulantNorm 2 (r T) (removeCumulantDiagonal (α*(r T)^2) (F s))
      r T ≤ 1 →
      (∀ s ∈ Icc a b, ∀ ω (f : UnitTorusDomain), c * ‖(f : UnitTorusL2)‖^2 ≤
        (⟪(f : UnitTorusL2), screenedOperator m (cutoffTime r₀ s) hm (cutoffTime_pos hr₀ s)
          (U.operator ω) f⟫_ℂ).re) →
      IntegrableOn (fun s ↦ C*D s*Real.exp (-2*(T-s))) (Ioc a b) →
      (∀ s ∈ Ioo a b, 0 ≤ D s ∧ (∑ i : Fin 2, ordinaryHierarchySlotSource i (q s)) ≤ ENNReal.ofReal (D s)) →
      Z b ≤ Z a + ∫ s in Ioc a b, C*D s*Real.exp (-2*(T-s)) := by
  obtain ⟨C,hC,h⟩ := exists_validOrdinaryProjectedGenerator_le hα hα₁ 2 coarseCovarianceOrder
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ φ W m r₀ ε B hm hr₀ hε hB strength counterterm L n Q a b T c hab hbT hc D
    μ U r ht V q F Z hR hGap hDI hSource
  obtain ⟨M,hM,hLocal⟩ := @ScreeningPotentialSection.exists_local_logScale_bounds
    _ _ U m r₀ a b c hm hr₀ hc hGap
  have hrT : 0 < r T := mul_pos (Real.exp_pos _) hr₀
  let G (s : ℝ) (x : Fin 3 → UnitTorus) := physicalFrozenCumulantGenerator μ hm hr₀ ht U.operator
    (Fin.cons 0 x ∘ coarseCovarianceOrder) s
  let N (E : (Fin 3 → UnitTorus) → ℂ) := ordinaryCumulantNorm 2 (r T) (removeCumulantDiagonal (α*(r T)^2) E)
  have hResult := @physicalProjectedCumulant_add_integral_norm_le
    (Ω × (Fin n → UnitTorusCandidate)) (Fin 2) _ _ μ _ m r₀ (r T) (α*(r T)^2) a b U.bound M hm hr₀ hrT ht
    hab U.bound_nonneg hM U.operator U.operator_norm_le U.operator_measurable hLocal 3 coarseCovarianceOrder
    (4-2*(2 : ℤ))
  have hI : IntegrableOn (fun s ↦ N (G s)) (Ioc a b) := by
    dsimp only [N,G,ordinaryCumulantNorm]
    simp only [Nat.cast_ofNat]
    with_reducible exact hResult.1
  have hBound : Z b ≤ Z a + ∫ s in Ioc a b, N (G s) := by
    dsimp only [Z,N,G,F,V,ordinaryCumulantNorm]
    simp only [Nat.cast_ofNat]
    with_reducible exact hResult.2
  refine hBound.trans (add_le_add_left ?_ _)
  refine integral_mono_ae (μ := (volume : Measure ℝ).restrict (Ioc a b)) hI hDI ?_
  rw [← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with s hs
  have hsT : s < T := hs.2.trans_le hbT
  have hsR : r s ≤ 1 := (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hsT.le) hr₀.le).trans hR
  obtain ⟨d,hd,hU,hV,hH⟩ := hLocal s ⟨hs.1.le,hs.2.le⟩
  have hh := @h Ω _ P _ φ W m r₀ ε B hm hr₀ hε hB strength counterterm L n Q s T d M
    hsT hd hM hsR hU hV hH
  change ENNReal.ofReal (N (G s)) ≤
    ENNReal.ofReal (C*Real.exp (-2*(T-s))*(Real.exp (T-s))^(4-2*(2 : ℤ))) *
      ∑ i : Fin 2, ordinaryHierarchySlotSource i (q s) at hh
  have hCd : 0 ≤ C*Real.exp (-2*(T-s)) := mul_nonneg hC (Real.exp_pos _).le
  obtain ⟨hD,hSrc⟩ := hSource s hs
  have hh' : ENNReal.ofReal (N (G s)) ≤ ENNReal.ofReal (C*Real.exp (-2*(T-s))) * ENNReal.ofReal (D s) := by
    refine hh.trans ?_
    norm_num only [zpow_zero, mul_one]
    exact mul_le_mul_left' hSrc _
  have hEq : C*Real.exp (-2*(T-s))*D s = C*D s*Real.exp (-2*(T-s)) := by ring
  rw [← ENNReal.ofReal_mul hCd,hEq] at hh'
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hC hD) (Real.exp_pos _).le)).1 hh'

end FixedMass



