import FixedMass.PhysicalCumulantJumpPointwise
import FixedMass.PhysicalCumulantWeightedOrder

/-! Weighted jump error in v9, §4.1. The near error is the coupled
prefix/last-step difference and the far error uses each actual law. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω} [IsProbabilityMeasure P]

def physicalScreenedCumulantOperatorSlots {m r : ℝ} (hm : 0 < m) (hr : 0 < r)
    (marked : I → Bool) (U : ScreeningPotentialSection Ω) : I → Ω → UnitTorusOperator :=
  fun j p ↦ if marked j then effectiveMarked (cutoffGreen m (r^2) hm (pow_pos hr 2)) (U.operator p)
    else effectivePotential (cutoffGreen m (r^2) hm (pow_pos hr 2)) (U.operator p)

theorem measurable_physicalScreenedCumulantOperatorSlots_apply {m r : ℝ} (hm : 0 < m) (hr : 0 < r)
    (marked : I → Bool) (U : ScreeningPotentialSection Ω) (j : I) (f : UnitTorusL2) :
    Measurable (fun p ↦ physicalScreenedCumulantOperatorSlots hm hr marked U j p f) := by
  cases h : marked j
  · simpa only [physicalScreenedCumulantOperatorSlots,h,Bool.false_eq_true,if_false] using
      measurable_effectivePotential_total_apply U.operator U.bound_nonneg U.operator_norm_le
        U.operator_measurable m (r^2) hm (pow_pos hr 2) f
  · simpa only [physicalScreenedCumulantOperatorSlots,h,if_true] using
      measurable_effectiveMarked_total_apply U.operator U.bound_nonneg U.operator_norm_le
        U.operator_measurable m (r^2) hm (pow_pos hr 2) f

theorem uvOrderedCumulant_scaledScreenedKernelSlot (P : Measure Ω) {m r α : ℝ} (hm : 0 < m)
    (hr : 0 < r) (hα : 0 < α) (marked : I → Bool) (U : ScreeningPotentialSection Ω) (x : I × Bool → UnitTorus) :
    uvOrderedCumulant P (fun j ↦ scaledScreenedKernelSlot hm hr hα (marked j) U (x (j,false)) (x (j,true))) =
      (↑(∏ j, if marked j then r^4 else r^6) : ℂ) *
        physicalHeatCumulant P (mul_pos hα (sq_pos_of_pos hr)) (physicalScreenedCumulantOperatorSlots hm hr marked U) x := by
  let c (j : I) := if marked j then r^4 else r^6
  have h : (fun j ↦ scaledScreenedKernelSlot hm hr hα (marked j) U (x (j,false)) (x (j,true))) =
      fun j p ↦ (c j : ℂ) * physicalHeatSmoothedKernel (mul_pos hα (sq_pos_of_pos hr))
        (physicalScreenedCumulantOperatorSlots hm hr marked U j p) (x (j,false),x (j,true)) := by
    funext j p
    cases h : marked j <;> simp [h,c,scaledScreenedKernelSlot,scaledMarkedKernelSlot,scaledEffectiveKernelSlot,
      physicalScreenedCumulantOperatorSlots]
  rw [h,uvOrderedCumulant_mul_slots,← Complex.ofReal_prod]
  rfl

set_option maxHeartbeats 1500000 in
theorem exists_physicalScreenedCumulant_weighted_lastJump {m δ α A : ℝ} {ell : ℕ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hA : 0 ≤ A) (hCard : 0 < Fintype.card I)
    (e : I × Bool ≃ Fin (ell+1)) :
    ∃ C D γ β : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ 0 < γ ∧ 0 < β ∧
      ∀ {n : ℕ} (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {Bclamp B ε H T a : ℝ} (hBclamp : 0 ≤ Bclamp) (hB : 16 ≤ B) (hε : 0 < ε),
      max 1 (32 * Real.pi) ≤ H → 0 ≤ T → 0 ≤ a →
      ∀ (strength counterterm L : ℝ) (q : Fin (n+1) → ScreeningRadius),
      let Q := q (Fin.last n)
      let r := Q.radius
      let hr := Q.radius_pos
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let q₀ := q ∘ Fin.castSucc
      let U := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let μ := physicalScreeningProductLaw P L q
      let μ₀ := physicalScreeningProductLaw P L q₀
      let U₀ := physicalScreeningOnProduct m hm U q₀
      let U₁ := physicalScreeningOnProduct m hm U q
      r ≤ 1 → 2 * Real.pi * r ≤ 1 → 4 * (α * r ^ 2) ≤ 1 →
      Q.width = B*r → Q.width ≤ 8 → 0 < Q.delta →
      screeningScheduleInputReach q + ε*φ.radius ≤ A*r →
      μ₀ {p | screeningEnergy m hm Q U₀ p 0 < 5 * Q.delta} ≤ ENNReal.ofReal a →
      (∀ᵐ p ∂μ₀, physicalScreeningGapAt m hm hr δ (U₀.operator p)) →
      (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hr δ (U₁.operator p)) →
      ∀ (marked : I → Bool),
      let F₀ := physicalRelativeCumulant μ₀ ht (physicalScreenedCumulantOperatorSlots hm hr marked U₀) e
      let F₁ := physicalRelativeCumulant μ ht (physicalScreenedCumulantOperatorSlots hm hr marked U₁) e
      scaledCumulantNorm (cumulantScalePower ell marked) r (fun x ↦ F₁ x - F₀ x) ≤
        (16 : ℝ)^ell * T^(4*ell) * (1+2*T)^8 *
          (C * (Real.exp (-γ*H) + (physicalJumpExceptionBound B L H a) ^ (1 / (Fintype.card I : ℝ)))) +
          D * Real.exp (-(β*T/4)) := by
  obtain ⟨C,γ,hC,hγ,hJump⟩ := exists_scaledPhysicalScreenedCumulant_lastJump (P := P) hm hδ hα hCard
  obtain ⟨B',β,hB',hβ,hFar⟩ := exists_physicalRelativeScreenedCumulant_global_decay (P := P) hm hδ hα hA e
  obtain ⟨D,hD,hIntegral⟩ := exists_weighted_cumulant_crude_integral_le hβ ell
  refine ⟨C,D*(2*B'),γ,β,hC,by positivity,hγ,hβ,?_⟩
  intro n φ W Bclamp B ε H T a hBclamp hB hε hH hT ha strength counterterm L q Q r hr ht q₀ U μ μ₀ U₀ U₁
    hr₁ hπr hTime hWidth hSmall hDelta hPad hRare hGap₀ hGap₁ marked F₀ F₁
  let d := ∏ j, if marked j then r^4 else r^6
  have hd : 0 < d := Finset.prod_pos fun i _ ↦ by split <;> positivity
  let M := C * (Real.exp (-γ*H) + (physicalJumpExceptionBound B L H a) ^ (1 / (Fintype.card I : ℝ)))
  have hM : 0 ≤ M := mul_nonneg hC (add_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg
    (physicalJumpExceptionBound_nonneg ha) _))
  let G (x : Fin ell → UnitTorus) := (d : ℂ) * (F₁ x - F₀ x)
  have hF₀ : Measurable F₀ := measurable_physicalRelativeCumulant μ₀ ht _ e
    (measurable_physicalScreenedCumulantOperatorSlots_apply hm hr marked U₀)
  have hF₁ : Measurable F₁ := measurable_physicalRelativeCumulant μ ht _ e
    (measurable_physicalScreenedCumulantOperatorSlots_apply hm hr marked U₁)
  have hG : Measurable G := measurable_const.mul (hF₁.sub hF₀)
  have hPad₀ : screeningScheduleInputReach q₀ + ε*φ.radius ≤ A*r := by
    refine le_trans (add_le_add_right ?_ _) hPad
    dsimp only [screeningScheduleInputReach,q₀,Function.comp_apply]
    rw [Fin.sum_univ_castSucc]
    exact le_add_of_nonneg_right Q.inputReach_nonneg
  have hNear (z : Fin ell → UnitTorus) : ‖G z‖ ≤ M := by
    have h := hJump φ W hBclamp hB hε hH ha strength counterterm L q hr₁ hπr hTime hWidth hSmall hDelta
      hRare hGap₀ hGap₁ marked (Fin.cons 0 z ∘ e)
    simpa only [G,F₁,F₀,d,M,physicalRelativeCumulant,uvOrderedCumulant_scaledScreenedKernelSlot,mul_sub] using h
  have hBnd (z : Fin ell → UnitTorus) (F : ℂ)
      (h : ‖F‖ ≤ (B' * Real.exp (-(β * (uvVertexDiameter (Fin.cons 0 z) / r)))) / d) :
      ‖(d : ℂ) * F‖ ≤ B' * Real.exp (-(β * (uvVertexDiameter (Fin.cons 0 z) / r))) := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hd.le,mul_comm]
    exact (le_div_iff₀ hd).mp h
  have hFar' (z : Fin ell → UnitTorus) : ‖G z‖ ≤
      (2*B') * Real.exp (-(β * (uvVertexDiameter (Fin.cons 0 z) / r))) := by
    have hh₀ := hFar φ W hBclamp hε hr hr₁ hπr hTime strength counterterm L q₀ hPad₀ marked z hGap₀
    have hh₁ := hFar φ W hBclamp hε hr hr₁ hπr hTime strength counterterm L q hPad marked z hGap₁
    have h₀ := hBnd z (F₀ z) (by simpa only [F₀,d,physicalScreenedCumulantOperatorSlots,neg_mul] using hh₀)
    have h₁ := hBnd z (F₁ z) (by simpa only [F₁,d,physicalScreenedCumulantOperatorSlots,neg_mul] using hh₁)
    dsimp only [G]
    rw [mul_sub]
    exact ((norm_sub_le _ _).trans (add_le_add h₁ h₀)).trans_eq (by ring)
  have h := hIntegral hr hT hM (by positivity : 0 ≤ 2*B') G hG hNear hFar'
  have hEq : (∫ z, uvScaledExteriorWeight r 8 z * ‖G z‖) =
      d * (∫ z, uvScaledExteriorWeight r 8 z * ‖F₁ z - F₀ z‖) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only [G]
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hd.le,mul_left_comm]
  rw [hEq] at h
  rw [scaledCumulantNorm,cumulantScalePower_eq_ratio hr,div_mul_eq_mul_div]
  exact (div_le_iff₀ (pow_pos hr _)).2 (h.trans_eq (mul_comm _ _))

end FixedMass
