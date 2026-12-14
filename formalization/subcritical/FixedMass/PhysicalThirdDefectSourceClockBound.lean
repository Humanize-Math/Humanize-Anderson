import FixedMass.PhysicalThirdDefectSourceBound
import FixedMass.PhysicalArityMassHeatInvariant

/-! Weighted bound for the full derivative of the third defect at an
arbitrary later observation radius. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical ENNReal

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem integrable_physicalThirdTree_clock {r₀ t : ℝ} (hr : 0 < r₀) (ht : 0 < t) (s : ℝ) :
    Integrable (physicalThirdTreeAtHeat t (cutoffTime r₀ s)) ∧
      Integrable (physicalThirdTreeDerivativeAtHeat t (cutoffTime r₀ s)) := by
  let Z := Fin 5 → UnitTorus
  let W (p : ℝ × Z) := physicalThirdTreeAtHeat t (cutoffTime r₀ p.1) p.2
  let dW (p : ℝ × Z) := physicalThirdTreeDerivativeAtHeat t (cutoffTime r₀ p.1) p.2
  let arg (z : Z) := (s,z)
  have hArg : Continuous (fun z : Z ↦ (s,z)) := (continuous_const (y := s)).prodMk continuous_id
  have hW : Continuous W := (physicalThirdTree_joint_continuous hr ht).1
  have hdW : Continuous dW := (physicalThirdTree_joint_continuous hr ht).2
  have h₁ : Continuous (W ∘ arg) := hW.comp hArg
  have h₂ : Continuous (dW ∘ arg) := hdW.comp hArg
  change Integrable (W ∘ arg) ∧ Integrable (dW ∘ arg)
  exact ⟨h₁.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    h₂.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)⟩

private theorem integrable_physicalThirdGenerator_slots {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {t M : ℝ} (ht : 0 < t) (hM : 0 ≤ M)
    (V : Ω → UnitTorusOperator) (H : UnitTorusOperator)
    (hV : ∀ f, Measurable (fun ω ↦ V ω f)) (hVB : ∀ ω, ‖V ω‖ ≤ M) :
    Integrable (fun z : Fin 5 → UnitTorus ↦ ∑ i : Fin 3,
      physicalRelativeCumulant P ht (ordinaryGeneratorSlots V H i) taggedThirdCompleteEndpointOrder4.symm z) := by
  obtain ⟨hFm,A',hFA'⟩ := physicalGenerator_relative_measurable_bounded P ht hM
    taggedThirdCompleteEndpointOrder4.symm V H hV hVB
  exact (integrable_const A').mono' hFm.aestronglyMeasurable (.of_forall hFA')

set_option maxHeartbeats 2700000 in
theorem exists_physicalThirdDefectSource_clockNorm_le {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {m r₀ M : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) {s T : ℝ}, s < T → 0 ≤ M →
      ∀ (U : Ω → UnitTorusOperator),
      let r := Real.exp s*r₀
      let R := Real.exp T*r₀
      let τ := cutoffTime r₀ s
      let t := α*τ
      let ht := mul_pos hα (cutoffTime_pos hr₀ s)
      let hT := mul_pos hα (cutoffTime_pos hr₀ T)
      let V := ordinaryEffectivePath hm r₀ U s
      let H := cutoffHeatLog m hr₀ s
      let b := physicalArityFullMass P hT V 2
      let db := ∫ x : Fin 2 × Bool → UnitTorus,physicalFrozenCumulantGenerator P hm hr₀ hT U x s
      let Q := physicalArityProfile P ht V r 8
      let Z := ENNReal.ofReal (ordinaryCumulantNorm 2 r (removeCumulantDiagonal t
        (physicalRelativeCumulant P ht (fun _ : Fin 2 ↦ V) coarseCovarianceOrder)))
      (∀ f, Measurable (fun ω ↦ V ω f)) → (∀ ω, ‖V ω‖ ≤ M) → r ≤ 1 →
      (∀ {J : Type} [Fintype J] a x, physicalHeatCumulant P ht (fun _ : J ↦ V) ((a+·) ∘ x) =
        physicalHeatCumulant P ht (fun _ : J ↦ V) x) →
      (∀ (q : Fin 3) a x, physicalHeatCumulant P ht (ordinaryGeneratorSlots V H q) ((a+·) ∘ x) =
        physicalHeatCumulant P ht (ordinaryGeneratorSlots V H q) x) →
      ENNReal.ofReal (ordinaryCumulantNorm 3 R (physicalThirdDefectSourceAtHeat P hm hr₀ hT U s)) ≤
      ENNReal.ofReal (C*Real.exp (-2*(T-s))) *
        (Q 4+Q 1*Q 3+Z*(2*Q 2+Z)+ENNReal.ofReal (m*τ*‖b‖^2+2*‖b‖*‖db‖)) := by
  obtain ⟨A,hA,hSource⟩ := exists_physicalThirdGenerator_relativeRemainder_atOutput_le hα hα'
  obtain ⟨B,hB,hTree⟩ := exists_physicalThirdTree_clockBounds hα
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  intro Ω _ P _ m r₀ M hm hr₀ s T hsT hM U r R τ t ht hT V H b db Q Z hV hVB hr₁ hSta hGenS
  have hR : 0 < R := mul_pos (Real.exp_pos _) hr₀
  let e := taggedThirdCompleteEndpointOrder4.symm
  let W := physicalThirdTreeAtHeat (α*cutoffTime r₀ T) τ
  let dW := physicalThirdTreeDerivativeAtHeat (α*cutoffTime r₀ T) τ
  let F (z : Fin 5 → UnitTorus) := ∑ i : Fin 3,physicalRelativeCumulant P hT (ordinaryGeneratorSlots V H i) e z
  let E (z : Fin 5 → UnitTorus) := F z-(Real.exp (-(m*τ)) : ℂ)*b^2*dW z
  have hWi : Integrable W := (integrable_physicalThirdTree_clock hr₀ hT s).1
  have hdWi : Integrable dW := (integrable_physicalThirdTree_clock hr₀ hT s).2
  have hFi : Integrable F := integrable_physicalThirdGenerator_slots P hT hM V H hV hVB
  have hiE : Integrable E := hFi.sub (hdWi.const_mul _)
  have hEq : physicalThirdDefectSourceAtHeat P hm hr₀ hT U s = fun z ↦
      E z+((Real.exp (-(m*τ)) : ℂ)-1)*b^2*dW z-2*b*db*W z := by
    funext z
    change physicalFrozenCumulantGenerator P hm hr₀ hT U (Fin.cons 0 z ∘ e) s -
      b^2*dW z-2*b*db*W z = _
    rw [physicalFrozenCumulantGenerator_eq_sum_generatorSlots]
    change F z-b^2*dW z-2*b*db*W z = _
    dsimp only [E]
    ring
  let p := m*τ*‖b‖^2+2*‖b‖*‖db‖
  have hp : 0 ≤ p := add_nonneg (mul_nonneg (mul_nonneg hm.le (cutoffTime_pos hr₀ s).le) (sq_nonneg _))
    (by positivity)
  have hE := hSource (m := m) P hm.le hr₀ hsT hM V hV hVB hr₁ hSta hGenS
  have hτ : τ = r^2 := cutoffTime_eq_clockRadius_sq r₀ s
  have hb : physicalArityFullMass P ht V 2 = b := physicalArityFullMass_two_eq_of_heat P ht hT hM V hV hVB
  have hE' : ENNReal.ofReal (ordinaryCumulantNorm 3 R E) ≤
      ENNReal.ofReal (A*Real.exp (-2*(T-s)))*(Q 4+Q 1*Q 3+Z*(2*Q 2+Z)) := by
    change ENNReal.ofReal (ordinaryCumulantNorm 3 R (fun z ↦ F z -
      (Real.exp (-(m*r^2)) : ℂ)*(physicalArityFullMass P ht V 2)^2*dW z)) ≤ _ at hE
    have hPhase : Real.exp (-(m*r^2)) = Real.exp (-(m*τ)) :=
      congrArg (fun u ↦ Real.exp (-(m*u))) hτ.symm
    rw [hb,hPhase] at hE
    exact hE
  have h := ordinaryThirdDefect_extraSources_norm_le hR hm.le (cutoffTime_pos hr₀ s).le b db hiE hWi hdWi
  rw [hEq]
  refine (ENNReal.ofReal_le_ofReal (h.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (hTree hr₀ hsT) hp) _))).trans ?_
  let w := Real.exp (-2*(T-s))
  have hw : 0 ≤ w := (Real.exp_pos _).le
  have hEN : 0 ≤ ordinaryCumulantNorm 3 R E := scaledCumulantNorm_nonneg hR (4-2*(3:ℤ)) E
  have hL : ENNReal.ofReal (A*w) ≤ ENNReal.ofReal ((A+B)*w) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) hw)
  have hR' : ENNReal.ofReal (B*w) ≤ ENNReal.ofReal ((A+B)*w) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) hw)
  change ENNReal.ofReal (ordinaryCumulantNorm 3 R E+p*(B*w)) ≤ _
  rw [ENNReal.ofReal_add hEN (mul_nonneg hp (mul_nonneg hB hw)),ENNReal.ofReal_mul hp]
  calc
    _ ≤ ENNReal.ofReal ((A+B)*w)*(Q 4+Q 1*Q 3+Z*(2*Q 2+Z)) +
        ENNReal.ofReal ((A+B)*w)*ENNReal.ofReal p :=
      add_le_add (hE'.trans (mul_le_mul_right' hL _)) ((mul_comm _ _).le.trans (mul_le_mul_right' hR' _))
    _ = _ := (mul_add _ _ _).symm

end FixedMass
