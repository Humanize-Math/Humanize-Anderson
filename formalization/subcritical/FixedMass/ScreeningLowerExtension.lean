import FixedMass.ScreeningPhysicalScaleGap
import FixedMass.ScreeningPhysicalGap

/-! Lower extensions of a screened potential on a retained region
preserve the gap whenever they agree with the original on that region. -/

open Filter Function MeasureTheory PAM4D Set
open scoped Classical FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

def ScreeningPotentialSection.lowerOutside (U : ScreeningPotentialSection Ω)
    (E : Set UnitTorus) (hE : MeasurableSet E) (B : ℝ) :
    ScreeningPotentialSection Ω where
  value p := if p.2 ∈ E then U.value p else -(max U.bound B)
  measurable_value := U.measurable_value.ite (hE.preimage measurable_snd) measurable_const
  bound := max U.bound B
  bound_nonneg := U.bound_nonneg.trans (le_max_left _ _)
  abs_le_bound p := by
    change |(if p.2 ∈ E then U.value p else -(max U.bound B))| ≤ max U.bound B
    by_cases h : p.2 ∈ E
    · rw [if_pos h]
      exact (U.abs_le_bound p).trans (le_max_left _ _)
    · rw [if_neg h,abs_neg,abs_of_nonneg (U.bound_nonneg.trans (le_max_left _ _))]

theorem ScreeningPotentialSection.lowerOutside_eq_on (U : ScreeningPotentialSection Ω)
    {E : Set UnitTorus} (hE : MeasurableSet E) (B : ℝ) (ω : Ω) (x : UnitTorus) (hx : x ∈ E) :
    (U.lowerOutside E hE B).value (ω,x) = U.value (ω,x) := if_pos hx

theorem ScreeningPotentialSection.lowerOutside_le_of_eq_on
    (U : ScreeningPotentialSection Ω) (V : ScreeningPotentialSection Ξ) (ω : Ω) (η : Ξ)
    {E : Set UnitTorus} (hE : MeasurableSet E)
    (hAgree : ∀ x ∈ E, V.value (η,x) = U.value (ω,x)) (x : UnitTorus) :
    (V.lowerOutside E hE U.bound).value (η,x) ≤ U.value (ω,x) := by
  by_cases hx : x ∈ E
  · rw [V.lowerOutside_eq_on hE _ η x hx,hAgree x hx]
  · change (if x ∈ E then V.value (η,x) else -(max V.bound U.bound)) ≤ U.value (ω,x)
    rw [if_neg hx]
    exact (neg_le_neg (le_max_right _ _)).trans (abs_le.mp (U.abs_le_bound (ω,x))).1

set_option maxHeartbeats 850000

theorem physicalScreeningGapAt_of_section_value_le {m r δ : ℝ} (hm : 0 < m) (hr : 0 < r)
    (U : ScreeningPotentialSection Ω) (V : ScreeningPotentialSection Ξ) (ω : Ω) (η : Ξ)
    (hGap : physicalScreeningGapAt m hm hr δ (U.operator ω))
    (hLe : ∀ x, V.value (η,x) ≤ U.value (ω,x)) :
    physicalScreeningGapAt m hm hr δ (V.operator η) := by
  let D : ScreeningPotentialSection Unit :=
    { value := fun p ↦ U.value (ω,p.2) - V.value (η,p.2)
      measurable_value := (U.measurable_value.comp (measurable_const.prodMk measurable_snd)).sub
        (V.measurable_value.comp (measurable_const.prodMk measurable_snd))
      bound := U.bound + V.bound
      bound_nonneg := add_nonneg U.bound_nonneg V.bound_nonneg
      abs_le_bound := fun p ↦ (abs_sub _ _).trans (add_le_add
        (U.abs_le_bound (ω,p.2)) (V.abs_le_bound (η,p.2))) }
  have hD (f : UnitTorusL2) : D.operator () f = U.operator ω f - V.operator η f := by
    apply Lp.ext
    filter_upwards [D.operator_coe () f,U.operator_coe ω f,V.operator_coe η f,
      Lp.coeFn_sub (U.operator ω f) (V.operator η f)] with x h₁ h₂ h₃ h₄
    rw [h₁,h₄,Pi.sub_apply,h₂,h₃]
    change (↑(U.value (ω,x) - V.value (η,x)) : ℂ) * f x = _
    rw [Complex.ofReal_sub,sub_mul]
  intro f
  have h₀ := D.operator_inner_nonneg () (f : UnitTorusL2) (fun x ↦ sub_nonneg.mpr (hLe x))
  rw [hD,inner_sub_right,Complex.sub_re] at h₀
  refine (hGap f).trans ?_
  change (⟪(f : UnitTorusL2),regularizedFree m (r^2) hm (pow_pos hr 2) f - U.operator ω f⟫_ℂ).re ≤
    (⟪(f : UnitTorusL2),regularizedFree m (r^2) hm (pow_pos hr 2) f - V.operator η f⟫_ℂ).re
  rw [inner_sub_right,inner_sub_right,Complex.sub_re,Complex.sub_re]
  linarith only [h₀]

end FixedMass
