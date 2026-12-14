import FixedMass.PhysicalGeneratorRelativeSmoothing
import FixedMass.ProjectedCumulantJumpDecay

/-! Quadratic gain for the projected ordinary generator. The source is
the sum of the actual differentiated slots taken at the input scale. -/

open Filter Function MeasureTheory PAM4D
open scoped ENNReal FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem physicalGenerator_projected_scaleTransport {α : ℝ} (hα : 0 < α) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] (P : Measure Ω)
      [IsFiniteMeasure P] {r R M : ℝ} (hr : 0 < r) (hrR : r < R), 0 ≤ M →
      ∀ (e : I × Bool ≃ Fin (n+1)) (p : ℤ)
        (V : Ω → UnitTorusOperator) (H : UnitTorusOperator),
      (∀ f, Measurable (fun ω ↦ V ω f)) → (∀ ω, ‖V ω‖ ≤ M) →
      let ta := mul_pos hα (sq_pos_of_pos hr)
      let tb := mul_pos hα (sq_pos_of_pos (hr.trans hrR))
      let F (z : Fin n → UnitTorus) := ∑ i, physicalRelativeCumulant P ta (ordinaryGeneratorSlots V H i) e z
      let G (z : Fin n → UnitTorus) := ∑ i, physicalRelativeCumulant P tb (ordinaryGeneratorSlots V H i) e z
      (∀ (i : I) a x, physicalHeatCumulant P ta (ordinaryGeneratorSlots V H i) ((a+·) ∘ x) =
        physicalHeatCumulant P ta (ordinaryGeneratorSlots V H i) x) →
      (∀ x, F (-x) = F x) →
      scaledCumulantNorm p R (removeCumulantDiagonal (α*R^2) G) ≤
        (C*(r/R)^2)*(R/r)^p*scaledCumulantNorm p r F := by
  obtain ⟨A,hA,hT⟩ := projectedCumulant_scaleTransport_of_exact hα n
  obtain ⟨B,hB,hProj⟩ := scaledCumulantNorm_removeDiagonal_le (n := n) (L := 1) hα
  refine ⟨A*B,mul_nonneg hA hB,?_⟩
  intro Ω I _ _ P _ r R M hr hrR hM e p V H hV hVB ta tb F G hS hEven
  let d := α*(R^2-r^2)
  have hd : 0 < d := mul_pos hα (sub_pos.mpr (pow_lt_pow_left₀ hrR hr.le (by decide)))
  have htEq : α*R^2 = d+α*r^2 := by dsimp only [d]; ring
  have he (i : I) : physicalRelativeCumulant P tb (ordinaryGeneratorSlots V H i) e =
      physicalRelativeCumulant P (add_pos hd ta) (ordinaryGeneratorSlots V H i) e :=
    congrArg (fun K ↦ fun x ↦ K (Fin.cons 0 x ∘ e)) (physicalHeatCumulant_eq_of_time_eq
      P tb (add_pos hd ta) htEq (ordinaryGeneratorSlots V H i))
  have hG : G = compactRelativeSmoothing4 1 d F := by
    dsimp only [G,F]
    simp_rw [he]
    exact physicalGenerator_relative_resmooth P ta hd hM e V H hV hVB hS
  obtain ⟨hF,K,hK⟩ := physicalGenerator_relative_measurable_bounded P ta hM e V H hV hVB
  have hFI : Integrable F := (integrable_const K).mono' hF.aestronglyMeasurable (.of_forall hK)
  refine (hT hr hrR p F G hF hK hEven hG).trans ?_
  have hCoeff : 0 ≤ (A*(r/R)^2)*(R/r)^p :=
    mul_nonneg (mul_nonneg hA (sq_nonneg _)) (zpow_nonneg (div_nonneg (hr.trans hrR).le hr.le) _)
  refine (mul_le_mul_of_nonneg_left (hProj hr p F hFI) hCoeff).trans_eq ?_
  ring

end FixedMass

