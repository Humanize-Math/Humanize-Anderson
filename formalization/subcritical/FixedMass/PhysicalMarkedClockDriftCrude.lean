import FixedMass.PhysicalMarkedClockDriftBound
import FixedMass.PhysicalMarkedTreeClockBounds

/-! A current-radius bound on the marked zero-mode drift from the
unsubtracted mixed covariance, sufficient inside the defect source. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem exists_markedClockDrift_crude_of_defect_le {α B : ℝ} (hα : 0 < α) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ}, 0 < r → r ≤ 1 →
      ∀ (F : (Fin 3 → UnitTorus) → ℂ), Integrable F → ∀ (a b j dj : ℂ),
      let E := F-(b*j) • physicalMarkedMixedTreeProfile α r true
      ‖dj-2*(heatContractionConstant : ℂ)*b*j‖ ≤
        B*(scaledCumulantNorm (-2) r E+‖a+(heatContractionConstant:ℂ)*b‖*‖j‖+r^2*‖b‖*‖j‖) →
      ‖dj‖ ≤ C*(scaledCumulantNorm (-2) r F+‖a‖*‖j‖+‖b‖*‖j‖) := by
  obtain ⟨A,hA,hTree⟩ := exists_physicalMarkedTree_clockBounds hα
  let k := heatContractionConstant
  have hk : 0 ≤ k := heatContractionConstant_pos.le
  let C := B+B*(A+k+1)+2*k
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro r hr hr₁ F hFI a b j dj E hDefect
  let W := physicalMarkedMixedTreeProfile α r true
  have hWI : Integrable W := (continuous_physicalMarkedMixedTreeProfile hα hr true).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hWN : scaledCumulantNorm (-2) r W ≤ A := by
    have h := hTree hr le_rfl true
    rw [div_self hr.ne',one_pow,mul_one] at h
    exact (le_add_of_nonneg_right (scaledCumulantNorm_nonneg hr (-2)
      (physicalMarkedMixedTreeFixedHeatDerivative true (α*r^2) (r^2)))).trans h
  have hE : scaledCumulantNorm (-2) r E ≤ scaledCumulantNorm (-2) r F+A*‖b‖*‖j‖ := by
    have h := scaledCumulantNorm_add_le hr (-2) hFI (hWI.const_mul (-(b*j)))
    change scaledCumulantNorm (-2) r (fun z => F z+ (-(b*j))*W z) ≤ _ at h
    have hE : E = fun z => F z+ (-(b*j))*W z := by
      funext z
      simp only [E,W,Pi.sub_apply,sub_eq_add_neg,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,neg_mul]
    rw [hE]
    refine h.trans (add_le_add_left ?_ _)
    rw [scaledCumulantNorm_const_mul,norm_neg,norm_mul]
    exact (mul_le_mul_of_nonneg_left hWN (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)
  have ha : ‖a+(k:ℂ)*b‖*‖j‖ ≤ (‖a‖+k*‖b‖)*‖j‖ := by
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simpa only [norm_mul,Complex.norm_real,Real.norm_of_nonneg hk] using norm_add_le a ((k:ℂ)*b)
  have hr₂ : r^2 ≤ 1 := (pow_le_pow_left₀ hr.le hr₁ 2).trans_eq (by norm_num)
  have hR : r^2*‖b‖*‖j‖ ≤ ‖b‖*‖j‖ :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr₂ (norm_nonneg _)) (norm_nonneg _)).trans_eq (by ring)
  have hj : ‖2*(k:ℂ)*b*j‖ = 2*k*‖b‖*‖j‖ := by
    simp only [norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_of_nonneg hk]
  calc
    ‖dj‖ = ‖(dj-2*(k:ℂ)*b*j)+2*(k:ℂ)*b*j‖ := by rw [sub_add_cancel]
    _ ≤ ‖dj-2*(k:ℂ)*b*j‖+‖2*(k:ℂ)*b*j‖ := norm_add_le _ _
    _ ≤ B*(scaledCumulantNorm (-2) r F+A*‖b‖*‖j‖+(‖a‖+k*‖b‖)*‖j‖+‖b‖*‖j‖)+2*k*‖b‖*‖j‖ := by
      rw [hj]
      exact add_le_add_right ((show ‖dj-2*(k:ℂ)*b*j‖ ≤ _ from hDefect).trans
        (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hE ha) hR) hB)) _
    _ = B*scaledCumulantNorm (-2) r F+B*(‖a‖*‖j‖)+(B*(A+k+1)+2*k)*(‖b‖*‖j‖) := by ring
    _ ≤ C*(scaledCumulantNorm (-2) r F+‖a‖*‖j‖+‖b‖*‖j‖) := by
      have hPos : 0 ≤ B*(A+k+1) := by positivity
      have hCB : B ≤ C := by dsimp only [C]; linarith
      have hC₁ : B*(A+k+1)+2*k ≤ C := by dsimp only [C]; linarith
      calc
        _ ≤ C*scaledCumulantNorm (-2) r F+C*(‖a‖*‖j‖)+C*(‖b‖*‖j‖) :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_right hCB (scaledCumulantNorm_nonneg hr _ _))
            (mul_le_mul_of_nonneg_right hCB (by positivity))) (mul_le_mul_of_nonneg_right hC₁ (by positivity))
        _ = _ := by ring

end FixedMass
