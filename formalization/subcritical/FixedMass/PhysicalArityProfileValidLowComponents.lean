import FixedMass.PhysicalArityProfileDiagonal
import FixedMass.PhysicalCumulantValidMarks
import FixedMass.PhysicalMeanGeneratorSpatial

/-! The two low ordinary arities on the actual valid screened law,
with their diagonal and projected norms compared in both directions. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical ENNReal

noncomputable section
namespace FixedMass

local instance physicalArityProfileValidLowComponentsUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2300000 in
theorem exists_physicalArityProfile_valid_lowComponents {α : ℝ} (hα : 0 < α) :
    ∃ C₁ C₂ J₁ J₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ J₁ ∧ 0 ≤ J₂ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {m r δ ε B : ℝ} (hm : 0 < m) (hr : 0 < r) (hδ : 0 < δ) (hε : 0 < ε) (hB : 0 ≤ B)
        (strength counterterm L : ℝ) {n : ℕ} (Q : Fin n → ScreeningRadius),
      let μ := physicalScreeningProductLaw P L Q
      let U₀ := clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let U := physicalScreeningValidOnProduct hm U₀ Q
      let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let V := effectivePotential K ∘ U.operator
      let Y := ordinaryCumulantNorm 1 r (removeCumulantDiagonal (α*r^2)
        (physicalRelativeCumulant μ ht (fun _ : Fin 1 ↦ V) physicalMeanEndpointOrder))
      let Z := ordinaryCumulantNorm 2 r (removeCumulantDiagonal (α*r^2)
        (physicalRelativeCumulant μ ht (fun _ : Fin 2 ↦ V) coarseCovarianceOrder))
      let q := physicalArityProfile μ ht V r 8
      let a := r^2*‖physicalArityFullMass μ ht V 1‖
      let b := physicalArityFullMass μ ht V 2
      (∀ ω, physicalScreeningGapAt m hm hr δ (U.operator ω)) →
      q 1 ≤ ENNReal.ofReal (C₁*a+Y) ∧ q 2 ≤ ENNReal.ofReal (C₂*‖b‖+Z) ∧
        ENNReal.ofReal Y ≤ ENNReal.ofReal J₁*q 1 ∧ ENNReal.ofReal Z ≤ ENNReal.ofReal J₂*q 2 := by
  obtain ⟨C₁,hC₁,h₁⟩ := exists_physicalArityProfile_le_diagonal_add_projected hα 1 physicalMeanEndpointOrder
  obtain ⟨C₂,hC₂,h₂⟩ := exists_physicalArityProfile_le_diagonal_add_projected hα 2 coarseCovarianceOrder
  obtain ⟨J₁,hJ₁,h₃⟩ := exists_physicalArityProfile_projected_le hα 1 physicalMeanEndpointOrder
  obtain ⟨J₂,hJ₂,h₄⟩ := exists_physicalArityProfile_projected_le hα 2 coarseCovarianceOrder
  refine ⟨C₁,C₂,J₁,J₂,hC₁,hC₂,hJ₁,hJ₂,?_⟩
  intro Ω _ P _ φ W m r δ ε B hm hr hδ hε hB strength counterterm L n Q
    μ U₀ U K ht V Y Z q a b hGap
  let c := δ/r^2
  have hc : 0 < c := div_pos hδ (sq_pos_of_pos hr)
  let M := U.bound+U.bound^2*c⁻¹
  have hM : 0 ≤ M := add_nonneg U.bound_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hc.le))
  have hV (f : UnitTorusL2) : Measurable (fun ω ↦ V ω f) :=
    measurable_effectivePotential_total_apply U.operator U.bound_nonneg U.operator_norm_le U.operator_measurable
      m (r^2) hm (pow_pos hr 2) f
  have hVb (ω : Ω × (Fin n → UnitTorusCandidate)) : ‖V ω‖ ≤ M := by
    have h := (effective_fields_norm_le hm (pow_pos hr 2) hc (U.operator ω)
      (U.operator_inner_symmetric ω) (hGap ω)).1
    exact h.trans (add_le_add (U.operator_norm_le ω) (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (U.operator_norm_le ω) _) (inv_nonneg.mpr hc.le)))
  let Vraw := effectivePotential K ∘ (physicalScreeningOnProduct m hm U₀ Q).operator
  have hV' : V = Vraw ∘ validScreeningSample := by
    funext ω
    change effectivePotential K ((physicalScreeningValidOnProduct hm U₀ Q).operator ω) = _
    rw [physicalScreeningValidOnProduct_operator]
    rfl
  have hSta {I : Type} [Fintype I] (x : UnitTorus) (y : I × Bool → UnitTorus) :
      physicalHeatCumulant μ ht (fun _ : I ↦ V) ((x+·) ∘ y) =
        physicalHeatCumulant μ ht (fun _ : I ↦ V) y := by
    rw [hV',physicalHeatCumulant_comp_validScreeningSample P L Q ht (fun _ : I ↦ Vraw)]
    exact physicalEffectiveCumulant_translate ht φ W m (r^2) hm (pow_pos hr 2)
      hB hε strength counterterm L Q (fun _ : I ↦ false) y x
  have hQ₁ := h₁ μ hr hM V hV hVb hSta
  have hQ₂ := h₂ μ hr hM V hV hVb hSta
  have hY := h₃ μ hr hM V hV hVb hSta
  have hZ := h₄ μ hr hM V hV hVb hSta
  refine ⟨?_,?_,hY,hZ⟩
  · simpa only [a,show (4-2*(1:ℤ)) = 2 by decide,zpow_ofNat] using hQ₁
  · have hExp : (4-2*((2:ℕ):ℤ)) = 0 := by decide
    simpa only [hExp,zpow_zero,one_mul] using hQ₂

end FixedMass
