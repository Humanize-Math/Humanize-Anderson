import FixedMass.PhysicalMarkedMixedTree
import FixedMass.PhysicalMarkedZeroModeDefect
import FixedMass.CumulantNormAlgebra

/-! Contracting the true mixed-covariance profile controls the marked
constant-mode error by its spatial tree defect. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem continuous_physicalMarkedMixedTreeProfile {α r : ℝ} (hα : 0 < α) (hr : 0 < r)
    (markedFirst : Bool) : Continuous (physicalMarkedMixedTreeProfile α r markedFirst) := by
  letI (flip : Bool) : IsFiniteMeasure (physicalMarkedMixedRaw (r^2) markedFirst flip) :=
    physicalMarkedMixedRaw_isFiniteMeasure (r^2) markedFirst flip
  exact (compactRelativeMeasureSmoothing4_continuous_constant (mul_pos hα (sq_pos_of_pos hr)) _).add
    (compactRelativeMeasureSmoothing4_continuous_constant (mul_pos hα (sq_pos_of_pos hr)) _)

set_option maxHeartbeats 1300000 in
theorem exists_physicalMarkedMixedUpwardMass_sub_tree_le {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1/4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m r : ℝ}, 0 ≤ m → 0 < r → r ≤ 1 →
      ∀ (markedFirst : Bool) (F : (Fin 3 → UnitTorus) → ℂ), Integrable F → ∀ (b j : ℂ),
        ‖physicalMarkedMixedUpwardMass m α r F-physicalMarkedMixedTreeMass m (r^2) b j‖ ≤
          C*scaledCumulantNorm (-2) r (F-(b*j) • physicalMarkedMixedTreeProfile α r markedFirst) := by
  obtain ⟨C,hC,hConn⟩ := exists_physicalConnectorMass_bound hα.le hα'
  refine ⟨C,hC,?_⟩
  intro m r hm hr hr₁ markedFirst F hF b j
  let W := physicalMarkedMixedTreeProfile α r markedFirst
  let K (z : Fin 3 → UnitTorus) := physicalResidualConnector m α (r^2) (z 0-z 1)
  have hK : Continuous K := continuous_const.mul (Complex.continuous_ofReal.comp
    ((uvCompactTorusHeat4_continuous (smoothingResidualTime_pos (by linarith only [hα']) (sq_pos_of_pos hr))).comp
      ((continuous_apply 0).sub (continuous_apply 1))))
  have hW : Continuous W := continuous_physicalMarkedMixedTreeProfile hα hr markedFirst
  have hWI : Integrable W := hW.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨D,hD⟩ := (isCompact_range hK.norm).bddAbove
  have hKF : Integrable (fun z => K z*F z) := (hF.norm.const_mul D).mono'
    (hK.measurable.aestronglyMeasurable.mul hF.aestronglyMeasurable) (.of_forall fun z => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hD (mem_range_self z)) (norm_nonneg _))
  have hKW : Integrable (fun z => K z*((b*j) • W) z) :=
    (hK.mul (continuous_const.mul hW)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hMass : (∫ z, K z*((b*j) • W) z) = physicalMarkedMixedTreeMass m (r^2) b j := by
    have hEq : (fun z => K z*((b*j) • W) z) = fun z => (b*j)*(K z*W z) := by
      funext z
      simp only [Pi.smul_apply,smul_eq_mul]
      ring
    rw [hEq,integral_const_mul]
    change (b*j)*physicalMarkedMixedUpwardMass m α r W = _
    rw [physicalMarkedMixedTreeProfile_mass hα (by linarith only [hα']) hr]
    unfold physicalMarkedMixedTreeMass
    push_cast
    ring
  have hEq : physicalMarkedMixedUpwardMass m α r F-physicalMarkedMixedTreeMass m (r^2) b j =
      ∫ z,K z*(F-(b*j) • W) z := by
    change (∫ z,K z*F z)-physicalMarkedMixedTreeMass m (r^2) b j = _
    simp only [Pi.sub_apply,mul_sub]
    rw [integral_sub hKF hKW,hMass]
  rw [hEq]
  exact hConn hm hr hr₁ 0 1 _ (hF.sub (hWI.smul (b*j)))

set_option maxHeartbeats 1300000 in
theorem exists_physicalMarkedZeroMode_profileDefect_le {m α : ℝ} (hm : 0 ≤ m)
    (hα : 0 < α) (hα' : α ≤ 1/4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ}, 0 < r → r ≤ 1 → r^2 ≤ 1/2 →
      ∀ (a b j : ℂ) (F₀ F₁ : (Fin 3 → UnitTorus) → ℂ), Integrable F₀ → Integrable F₁ →
      let E₀ := F₀-(b*j) • physicalMarkedMixedTreeProfile α r false
      let E₁ := F₁-(b*j) • physicalMarkedMixedTreeProfile α r true
      ‖4*(Real.exp (-(m*r^2)) : ℂ)*a*j+physicalMarkedMixedUpwardMass m α r F₀+
        physicalMarkedMixedUpwardMass m α r F₁-2*(heatContractionConstant : ℂ)*b*j‖ ≤
        C*(scaledCumulantNorm (-2) r E₀+scaledCumulantNorm (-2) r E₁+
          ‖a+(heatContractionConstant : ℂ)*b‖*‖j‖+r^2*‖b‖*‖j‖) := by
  obtain ⟨D,hD,hMass⟩ := exists_physicalMarkedMixedUpwardMass_sub_tree_le hα hα'
  obtain ⟨A,hA,hMode⟩ := exists_physicalMarkedZeroMode_defect_le hm
  let C := D+A+4
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro r hr hr₁ hr₂ a b j F₀ F₁ hF₀ hF₁ E₀ E₁
  have h := hMode (sq_pos_of_pos hr) hr₂ a b j
    (physicalMarkedMixedUpwardMass m α r F₀) (physicalMarkedMixedUpwardMass m α r F₁)
  have h₀ := hMass hm hr hr₁ false F₀ hF₀ b j
  have h₁ := hMass hm hr hr₁ true F₁ hF₁ b j
  have h₂ : D ≤ C := by dsimp only [C]; linarith only [hA]
  have h₃ : A ≤ C := by dsimp only [C]; linarith only [hD]
  have h₄ : 4 ≤ C := by dsimp only [C]; linarith only [hD,hA]
  have hN (E : (Fin 3 → UnitTorus) → ℂ) : 0 ≤ scaledCumulantNorm (-2) r E :=
    scaledCumulantNorm_nonneg hr _ _
  refine h.trans ((add_le_add (add_le_add (add_le_add h₀ h₁) le_rfl) le_rfl).trans ?_)
  rw [mul_add,mul_add,mul_add]
  refine add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_right h₂ (hN E₀))
    (mul_le_mul_of_nonneg_right h₂ (hN E₁))) ?_) ?_
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₄ (norm_nonneg _)) (norm_nonneg _)).trans_eq (by ring)
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₃ (sq_nonneg r)) (norm_nonneg _)) (norm_nonneg _)).trans_eq (by ring)

end FixedMass
