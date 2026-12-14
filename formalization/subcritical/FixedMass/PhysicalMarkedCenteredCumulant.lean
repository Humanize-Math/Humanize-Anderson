import FixedMass.PhysicalCumulantNear
import FixedMass.PhysicalMarkedPointPathState
import PAM4D.StochasticCumulantCentering

/-! The mixed cumulant gains one small moment from centering its
marked slot. The ordinary slots retain their rough moments. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem norm_uvOrderedCumulant_le_of_centered_slotLpBounds {Ω I : Type*}
    [MeasurableSpace Ω] [Fintype I] (P : Measure Ω) [IsProbabilityMeasure P]
    (hCard : 2 ≤ Fintype.card I) (X : I → Ω → ℂ) (hX : ∀ i, Measurable (X i))
    {D : ℝ} (hD : 0 ≤ D) (hBound : ∀ᵐ ω ∂P, ∀ i, ‖X i ω‖ ≤ D)
    (c : I → ℂ) (hc : ∀ i, ‖c i‖ ≤ D)
    (A : I → ℝ) (hA : ∀ i, 0 ≤ A i)
    (hMom : ∀ i, eLpNorm (fun ω => X i ω-c i) (Fintype.card I) P ≤ ENNReal.ofReal (A i)) :
    ‖uvOrderedCumulant P X‖ ≤ cumulantWeightSum I*∏ i,A i := by
  have hI (a : I → Bool) (p : Setoid I) (b : Quotient p) :
      Integrable (fun ω => ∏ i : UVDependentBlock p b, if a i.1 then X i.1 ω else -c i.1) P := by
    let F (i : UVDependentBlock p b) (ω : Ω) := if a i.1 then X i.1 ω else -c i.1
    have hF (i : UVDependentBlock p b) : Measurable (F i) := by
      cases h : a i.1 <;> simp only [F,h,Bool.false_eq_true,if_false,if_true]
      · exact measurable_const
      · exact hX i.1
    refine (integrable_const (D^Fintype.card (UVDependentBlock p b))).mono'
      (Finset.measurable_prod _ fun i _ => hF i).aestronglyMeasurable ?_
    refine hBound.mono fun ω hω => ?_
    change ‖∏ i : UVDependentBlock p b,F i ω‖ ≤ _
    rw [norm_prod,← Finset.card_univ,← Finset.prod_const]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => ?_)
    cases h : a i.1 <;> simp only [F,h,Bool.false_eq_true,if_false,if_true,norm_neg]
    · exact hc i.1
    · exact hω i.1
  rw [← uvOrderedCumulant_sub_const hCard X c hI]
  exact norm_uvOrderedCumulant_le_of_slotLpBounds (fun i ω => X i ω-c i) (fun i => (hX i).sub_const _) A hA hMom

set_option maxHeartbeats 1300000 in
theorem eLpNorm_scaledMarkedKernelSlot_centered_eq_real {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {m δ r α : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hr : 0 < r) (hα : 0 < α)
    (U : ScreeningPotentialSection Ω) (hGap : ∀ᵐ ω ∂P, physicalScreeningGapAt m hm hr δ (U.operator ω))
    (x y : UnitTorus) (p : ℕ) :
    let X := scaledMarkedKernelSlot hm hr hα U x y
    let Y (ω : Ω) := (X ω).re
    eLpNorm (fun ω => X ω-∫ v,X v ∂P) p P = eLpNorm (centeredKernelStatistic P Y) p P := by
  intro X Y
  let ht := mul_pos hα (sq_pos_of_pos hr)
  have hEq : X =ᵐ[P] fun ω => (Y ω : ℂ) := hGap.mono fun ω hω => by
    have h := physicalHeatSmoothedKernel_effectiveMarked_real hm hδ hr ht U ω hω x y
    dsimp only [X,Y,scaledMarkedKernelSlot]
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_mul,h]
  have hMean : (∫ v,X v ∂P) = ((∫ v,Y v ∂P : ℝ):ℂ) := (integral_congr_ae hEq).trans
    integral_complex_ofReal
  have hC : (fun ω => X ω-∫ v,X v ∂P) =ᵐ[P] fun ω => ((centeredKernelStatistic P Y ω:ℝ):ℂ) :=
    hEq.mono fun ω hω => by
      change X ω-∫ v,X v ∂P = ((Y ω-(∫ v,Y v ∂P):ℝ):ℂ)
      rw [hω,hMean,Complex.ofReal_sub]
  rw [eLpNorm_congr_ae hC]
  exact eLpNorm_congr_norm_ae (.of_forall fun ω => Complex.norm_real _)

end FixedMass
