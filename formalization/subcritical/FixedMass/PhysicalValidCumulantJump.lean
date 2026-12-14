import FixedMass.PhysicalCumulantValidMarks
import FixedMass.PhysicalCumulantJumpTransport
import FixedMass.CumulantJumpRate
import FixedMass.PhysicalOrdinaryMarkedCrude
import FixedMass.PhysicalHeatCumulantSymmetry


/-! Weighted unprojected jump for the actual valid marked prefix. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Classical

noncomputable section
namespace FixedMass

universe u

local instance physicalPlainMarkedValidJumpUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 3800000 in
theorem exists_physicalValidCumulantJumpAtOutput_le {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m δ α A B c : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hA : 0 ≤ A) (hB : 16 ≤ B) (hc : 0 < c)
    {k : ℕ} (hk : 0 < k) (e : Fin k × Bool ≃ Fin ((2*k-1)+1)) (N : ℕ) (marked : Fin k → Bool) :
    ∃ C₁ L₀ : ℝ, 0 ≤ C₁ ∧ 1 ≤ L₀ ∧
      ∀ {n : ℕ} (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {Bclamp ε L R : ℝ} (hBclamp : 0 ≤ Bclamp) (hε : 0 < ε) (hR : 0 < R),
      L₀ ≤ L → ∀ (strength counterterm : ℝ) (q : Fin (n+1) → ScreeningRadius),
      let Q := q (Fin.last n)
      let r := Q.radius
      let hr := Q.radius_pos
      let t := mul_pos hα (sq_pos_of_pos hR)
      let q₀ := q ∘ Fin.castSucc
      let U := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let μ₀ := physicalScreeningProductLaw P L q₀
      let μ₁ := physicalScreeningProductLaw P L q
      let U₀ := physicalScreeningOnProduct m hm U q₀
      let U₁ := physicalScreeningOnProduct m hm U q
      r ≤ R → r ≤ 1 → 2*Real.pi*r ≤ 1 → 4*(α*r^2) ≤ 1 →
      Q.width = B*r → Q.width ≤ 8 → 0 < Q.delta →
      screeningScheduleInputReach q + ε*φ.radius ≤ A*r →
      μ₀ {p | screeningEnergy m hm Q U₀ p 0 < 5*Q.delta} ≤ ENNReal.ofReal (Real.exp (-(c*L))) →
      (∀ p, physicalScreeningGapAt m hm hr δ (U₀.operator (validScreeningSample p))) →
      (∀ p, physicalScreeningGapAt m hm hr δ (U₁.operator (validScreeningSample p))) →
      let V₀ := physicalScreenedCumulantOperatorSlots hm hr marked U₀
      let V₁ := physicalScreenedCumulantOperatorSlots hm hr marked U₁
      scaledCumulantNorm (cumulantScalePower (2*k-1) marked) R
        (fun x ↦ physicalRelativeCumulant μ₁ t V₁ e x - physicalRelativeCumulant μ₀ t V₀ e x) ≤
          C₁*(R/r)^(cumulantScalePower (2*k-1) marked)*L⁻¹^N := by
  obtain ⟨L₀,hL₀,hJump⟩ := exists_physicalScreenedCumulant_weighted_lastJump_inverse_pow
    (P := P) (I := Fin k) (ell := 2*k-1)
    hm hδ hα hA hB hc (by simpa only [Fintype.card_fin] using hk) e N
  obtain ⟨A,hA,hAll⟩ := physicalRelativeCumulant_jump_scaleTransport hα (2*k-1)
  let C₁ := max 1 A
  have hC₁ : 0 ≤ C₁ := zero_le_one.trans (le_max_left _ _)
  refine ⟨C₁,L₀,hC₁,hL₀,?_⟩
  intro n φ W Bclamp ε L R hBclamp hε hR hL strength counterterm q Q r hr t q₀ U μ₀ μ₁ U₀ U₁
    hrR hr₁ hπ hTime hWidth hSmall hΔ hReach hRare hGap₀ hGap₁ V₀ V₁
  let W₀ (i : Fin k) := V₀ i ∘ validScreeningSample
  let W₁ (i : Fin k) := V₁ i ∘ validScreeningSample
  have he₀ {t' : ℝ} (ht' : 0 < t') :
      physicalRelativeCumulant μ₀ ht' W₀ e = physicalRelativeCumulant μ₀ ht' V₀ e := by
    funext x
    exact congrFun (physicalHeatCumulant_comp_validScreeningSample P L q₀ ht' V₀) (Fin.cons 0 x ∘ e)
  have he₁ {t' : ℝ} (ht' : 0 < t') :
      physicalRelativeCumulant μ₁ ht' W₁ e = physicalRelativeCumulant μ₁ ht' V₁ e := by
    funext x
    exact congrFun (physicalHeatCumulant_comp_validScreeningSample P L q ht' V₁) (Fin.cons 0 x ∘ e)
  have hGapA₀ : ∀ᵐ p ∂μ₀, physicalScreeningGapAt m hm hr δ (U₀.operator p) := by
    filter_upwards [ae_validScreeningSample_eq P L q₀] with p hp
    simpa only [hp,id_eq] using hGap₀ p
  have hGapA₁ : ∀ᵐ p ∂μ₁, physicalScreeningGapAt m hm hr δ (U₁.operator p) := by
    filter_upwards [ae_validScreeningSample_eq P L q] with p hp
    simpa only [hp,id_eq] using hGap₁ p
  let c₀ := δ/r^2
  have hc₀ : 0 < c₀ := div_pos hδ (sq_pos_of_pos hr)
  let Ubound (U : ℝ) := U+U^2*c₀⁻¹+(1+U*c₀⁻¹)^2
  have hUbound {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Ubound x := by dsimp only [Ubound]; positivity
  let M₀ := Ubound U₀.bound
  let M₁ := Ubound U₁.bound
  let M := max M₀ M₁
  have hM : 0 ≤ M := (hUbound U₀.bound_nonneg).trans (le_max_left _ _)
  have hBound {Ξ : Type u} [MeasurableSpace Ξ] (S : ScreeningPotentialSection Ξ) (ω : Ξ)
      (hG : physicalScreeningGapAt m hm hr δ (S.operator ω)) (i : Fin k) :
      ‖physicalScreenedCumulantOperatorSlots hm hr marked S i ω‖ ≤ Ubound S.bound := by
    have hh := effective_fields_norm_le hm (sq_pos_of_pos hr) hc₀ _ (S.operator_inner_symmetric ω) hG
    have hB := S.operator_norm_le ω
    have hB₀ := S.bound_nonneg
    cases hi : marked i
    · simp only [physicalScreenedCumulantOperatorSlots,hi,Bool.false_eq_true,if_false]
      refine hh.1.trans ((add_le_add hB (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) hB 2) (inv_nonneg.mpr hc₀.le))).trans ?_)
      exact le_add_of_nonneg_right (sq_nonneg _)
    · simp only [physicalScreenedCumulantOperatorSlots,hi,if_true]
      refine hh.2.trans ((pow_le_pow_left₀ (by positivity)
        (add_le_add_left (mul_le_mul_of_nonneg_right hB (inv_nonneg.mpr hc₀.le)) _) 2).trans ?_)
      exact le_add_of_nonneg_left (by positivity)
  have hB₀ (i : Fin k) (ω : Ω × (Fin n → UnitTorusCandidate)) : ‖W₀ i ω‖ ≤ M :=
    (hBound U₀ (validScreeningSample ω) (hGap₀ ω) i).trans (le_max_left _ _)
  have hB₁ (i : Fin k) (ω : Ω × (Fin (n+1) → UnitTorusCandidate)) : ‖W₁ i ω‖ ≤ M :=
    (hBound U₁ (validScreeningSample ω) (hGap₁ ω) i).trans (le_max_right _ _)
  have hV₀ (i : Fin k) (f : UnitTorusL2) : Measurable (fun ω => W₀ i ω f) :=
    (measurable_physicalScreenedCumulantOperatorSlots_apply hm hr marked U₀ i f).comp measurable_validScreeningSample
  have hV₁ (i : Fin k) (f : UnitTorusL2) : Measurable (fun ω => W₁ i ω f) :=
    (measurable_physicalScreenedCumulantOperatorSlots_apply hm hr marked U₁ i f).comp measurable_validScreeningSample
  have hS₀ {t' : ℝ} (ht' : 0 < t') (a : UnitTorus) (x : Fin k × Bool → UnitTorus) :
      physicalHeatCumulant μ₀ ht' W₀ ((a+·) ∘ x) = physicalHeatCumulant μ₀ ht' W₀ x := by
    rw [show physicalHeatCumulant μ₀ ht' W₀ = physicalHeatCumulant μ₀ ht' V₀ from physicalHeatCumulant_comp_validScreeningSample P L q₀ ht' V₀]
    exact physicalEffectiveCumulant_translate ht' φ W m (r^2) hm (pow_pos hr 2) hBclamp hε strength counterterm L q₀
      marked x a
  have hS₁ {t' : ℝ} (ht' : 0 < t') (a : UnitTorus) (x : Fin k × Bool → UnitTorus) :
      physicalHeatCumulant μ₁ ht' W₁ ((a+·) ∘ x) = physicalHeatCumulant μ₁ ht' W₁ x := by
    rw [show physicalHeatCumulant μ₁ ht' W₁ = physicalHeatCumulant μ₁ ht' V₁ from
      physicalHeatCumulant_comp_validScreeningSample P L q ht' V₁]
    exact physicalEffectiveCumulant_translate ht' φ W m (r^2) hm (pow_pos hr 2) hBclamp hε strength counterterm L q
      marked x a
  let ta := mul_pos hα (sq_pos_of_pos hr)
  have hInit : scaledCumulantNorm (cumulantScalePower (2*k-1) marked) r (fun x ↦ physicalRelativeCumulant μ₁ ta W₁ e x -
      physicalRelativeCumulant μ₀ ta W₀ e x) ≤ L⁻¹^N := by
    have hh := hJump φ W hBclamp hε hL strength counterterm q hr₁ hπ hTime hWidth hSmall hΔ hReach hRare
      hGapA₀ hGapA₁ marked
    rw [he₀ ta,he₁ ta]
    exact hh
  have hLpow : 0 ≤ L⁻¹^N := pow_nonneg (inv_nonneg.mpr (zero_le_one.trans (hL₀.trans hL))) _
  rw [← he₀ t,← he₁ t]
  rcases hrR.lt_or_eq with hLt | hEq
  · have hJ : scaledCumulantNorm (cumulantScalePower (2*k-1) marked) R
        (fun x ↦ physicalRelativeCumulant μ₁ t W₁ e x - physicalRelativeCumulant μ₀ t W₀ e x) ≤
        A*(R/r)^(cumulantScalePower (2*k-1) marked)*scaledCumulantNorm (cumulantScalePower (2*k-1) marked) r
          (fun x ↦ physicalRelativeCumulant μ₁ ta W₁ e x - physicalRelativeCumulant μ₀ ta W₀ e x) :=
      hAll μ₀ μ₁ hr hLt hM W₀ W₁ hV₀ hV₁ hB₀ hB₁ e (cumulantScalePower (2*k-1) marked)
        (hS₀ ta) (hS₁ ta)
    have hRr := zpow_nonneg (div_nonneg hR.le hr.le) (cumulantScalePower (2*k-1) marked)
    exact hJ.trans ((mul_le_mul_of_nonneg_left hInit (mul_nonneg hA hRr)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hRr) hLpow))
  · subst R
    rw [div_self hr.ne',one_zpow,mul_one]
    exact hInit.trans (le_mul_of_one_le_left hLpow (le_max_left _ _))

end FixedMass

