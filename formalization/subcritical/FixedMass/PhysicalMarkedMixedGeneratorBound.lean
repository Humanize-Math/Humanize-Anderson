import FixedMass.PhysicalMarkedMixedDefect
import FixedMass.PhysicalUniformCumulantBound

/-! Boundedness at the common observation heat time for the three exact
frozen mixed insertions. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance (priority := 2000) markedMixedBoundFinDecEq : DecidableEq (Fin 2) := Classical.decEq _

set_option maxHeartbeats 1500000 in
theorem exists_physicalMarkedMixedSourceAtHeat_uniform_bound {t D : ℝ}
    (ht : 0 < t) (hD : 0 ≤ D) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (V J : Ω → UnitTorusOperator) (H : UnitTorusOperator),
      (∀ f, Measurable (fun ω => V ω f)) → (∀ f, Measurable (fun ω => J ω f)) →
      (∀ ω, ‖V ω‖ ≤ D) → (∀ ω, ‖J ω‖ ≤ D) → ‖H‖ ≤ D →
      ∀ z, ‖physicalMarkedMixedSourceAtHeat P ht V J H z‖ ≤ B := by
  obtain ⟨C,hC,h⟩ := exists_physicalHeatCumulant_uniform_bound (Fin 2) ht
    (show 0 ≤ D+D^3 by positivity)
  refine ⟨3*C,by positivity,?_⟩
  intro Ω _ P _ V J H hV hJ hVb hJb hH z
  letI : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
  have hI (L R : Ω → UnitTorusOperator) (i : Fin 2)
      (hL : ∀ f, Measurable (fun ω => L ω f)) (hR : ∀ f, Measurable (fun ω => R ω f))
      (hLb : ∀ ω, ‖L ω‖ ≤ D) (hRb : ∀ ω, ‖R ω‖ ≤ D) :
      ‖physicalMarkedMixedInsertion P ht V J L R H i z‖ ≤ C := by
    let A : Fin 2 → Ω → UnitTorusOperator :=
      Function.update (![J,V] : Fin 2 → _) i (fun ω => L ω*H*R ω)
    have hM (j : Fin 2) (f : UnitTorusL2) : Measurable (fun ω => A j ω f) := by
      by_cases hj : j=i
      · subst j
        simp only [A,Function.update_self,ContinuousLinearMap.mul_apply]
        exact measurable_operator_apply_random L hL (H.continuous.measurable.comp (hR f))
      · simp only [A,Function.update_of_ne hj]
        fin_cases j
        · exact hJ f
        · exact hV f
    have hB (j : Fin 2) (ω : Ω) : ‖A j ω‖ ≤ D+D^3 := by
      by_cases hj : j=i
      · subst j
        simp only [A,Function.update_self]
        have hP : ‖L ω*H*R ω‖ ≤ D^3 :=
          ((norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
            (mul_le_mul (hLb ω) hH (norm_nonneg _) hD)) (hRb ω) (norm_nonneg _) (mul_nonneg hD hD))).trans_eq
            (by ring)
        exact hP.trans (le_add_of_nonneg_left hD)
      · simp only [A,Function.update_of_ne hj]
        fin_cases j
        · exact (hJb ω).trans (le_add_of_nonneg_right (pow_nonneg hD _))
        · exact (hVb ω).trans (le_add_of_nonneg_right (pow_nonneg hD _))
    exact h P A hM hB (Fin.cons (α := fun _ => UnitTorus) 0 z ∘ coarseCovarianceOrder)
  unfold physicalMarkedMixedSourceAtHeat
  exact ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add (hI J V 0 hJ hV hJb hVb)
      (hI V J 0 hV hJ hVb hJb))) (hI V V 1 hV hV hVb hVb))).trans_eq (by ring)

end FixedMass
