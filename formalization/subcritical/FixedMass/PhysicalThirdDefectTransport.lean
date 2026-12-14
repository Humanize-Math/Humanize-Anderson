import FixedMass.PhysicalGeneratorRelativeSmoothing
import FixedMass.PhysicalThirdTreeTransport
import FixedMass.PhysicalThirdDiagonalChannel

/-! A fixed current-clock third-generator defect commutes with the
additional endpoint heat transport to its output radius. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem compactRelativeSmoothing4_sub_const_mul {n : ℕ} {d : ℝ} (hd : 0 < d)
    {F G : (Fin n → UnitTorus) → ℂ} (hF : Integrable F) (hG : Integrable G) (c : ℂ) :
    compactRelativeSmoothing4 1 d (fun z ↦ F z-c*G z) = fun z ↦
      compactRelativeSmoothing4 1 d F z-c*compactRelativeSmoothing4 1 d G z := by
  funext z
  let K (x : Fin n → UnitTorus) := (compactDiagonalProfile4 1 d (z-x) : ℂ)
  have hK : Measurable K := (Complex.continuous_ofReal.measurable.comp
    (compactDiagonalProfile4_measurable 1 d)).comp (measurable_const.sub measurable_id)
  obtain ⟨B,hB⟩ := compactDiagonalProfile4_bounded (n := n) 1 hd
  have hI {H : (Fin n → UnitTorus) → ℂ} (hH : Integrable H) :
      Integrable (fun x ↦ K x*H x) :=
    (hH.norm.const_mul B).mono' (hK.aestronglyMeasurable.mul hH.aestronglyMeasurable)
      (.of_forall fun x ↦ by
        change ‖K x*H x‖ ≤ B*‖H x‖
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hB (z-x)) (norm_nonneg _))
  change (∫ x,K x*(F x-c*G x)) = (∫ x,K x*F x)-c*(∫ x,K x*G x)
  simp_rw [mul_sub,mul_left_comm (K _) c]
  rw [integral_sub (hI hF) ((hI hG).const_mul c),integral_const_mul]

set_option maxHeartbeats 850000 in
theorem physicalThirdGeneratorDefect_resmooth {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {t d τ M : ℝ} (ht : 0 < t) (hd : 0 < d)
    (hτ : 0 < τ) (hM : 0 ≤ M)
    (V : Ω → UnitTorusOperator) (H : UnitTorusOperator)
    (hV : ∀ f, Measurable (fun ω ↦ V ω f)) (hB : ∀ ω, ‖V ω‖ ≤ M)
    (hS : ∀ (i : Fin 3) a x, physicalHeatCumulant P ht (ordinaryGeneratorSlots V H i) ((a+·) ∘ x) =
      physicalHeatCumulant P ht (ordinaryGeneratorSlots V H i) x) (c : ℂ) :
    let e := taggedThirdCompleteEndpointOrder4.symm
    let E (u : ℝ) (hu : 0 < u) (z : Fin 5 → UnitTorus) :=
      (∑ i : Fin 3, physicalRelativeCumulant P hu (ordinaryGeneratorSlots V H i) e z) -
        c*physicalThirdTreeDerivativeAtHeat u τ z
    compactRelativeSmoothing4 1 d (E t ht) = E (d+t) (add_pos hd ht) := by
  intro e E
  let F (z : Fin 5 → UnitTorus) := ∑ q : Fin 3, physicalRelativeCumulant P ht (ordinaryGeneratorSlots V H q) e z
  let G := physicalThirdTreeDerivativeAtHeat t τ
  obtain ⟨hF,B,hB'⟩ := physicalGenerator_relative_measurable_bounded P ht hM e V H hV hB
  have hFI : Integrable F := (integrable_const B).mono' hF.aestronglyMeasurable (.of_forall hB')
  have hG : Continuous G := by
    unfold G physicalThirdTreeDerivativeAtHeat
    apply continuous_finset_sum
    intro q hq
    letI (flip : Bool) : IsFiniteMeasure (taggedFreeThirdRawDerivative4 (L := 1) τ q flip) :=
      taggedFreeThirdRawDerivative4_isFiniteMeasure hτ q flip
    exact (compactRelativeMeasureSmoothing4_continuous_constant ht _).add
      (compactRelativeMeasureSmoothing4_continuous_constant ht _)
  have hGI : Integrable G := hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change compactRelativeSmoothing4 1 d (fun z ↦ F z-c*G z) = _
  rw [compactRelativeSmoothing4_sub_const_mul hd hFI hGI]
  have hFR := physicalGenerator_relative_resmooth P ht hd hM e V H hV hB hS
  rw [← hFR,physicalThirdTreeDerivativeAtHeat_transport ht hd hτ]

end FixedMass
