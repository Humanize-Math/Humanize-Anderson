import FixedMass.PhysicalMarkedClockFields
import FixedMass.PhysicalMarkedClockDriftCrude
import FixedMass.PhysicalMarkedClockValidDrift

/-! The marked arity evaluated at the current clock radius controls
either order of the mixed covariance and the exact marked generator. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Classical

noncomputable section
namespace FixedMass

local instance physicalMarkedClockReadoutUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem physicalMarkedArityProfile_clock_eq_anchored {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m r₀ t δ ε B : ℝ}
    (hm : 0 < m) (hr₀ : 0 < r₀) (ht : 0 < t) (hδ : 0 < δ) (hε : 0 < ε) (hB : 0 ≤ B)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (strength C L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius) (s : ℝ)
    {k d : ℕ} (i : Fin k) (e : Fin k × Bool ≃ Fin (d+1)) :
    let μ := physicalScreeningProductLaw P L q
    let U₀ := clampedScreeningInitial hB strength ε C (φ.sample W ε) (φ.measurable_sample W ε)
    let U := physicalScreeningValidOnProduct hm U₀ q
    let r := r₀*Real.exp s
    let hr := mul_pos hr₀ (Real.exp_pos s)
    let K := cutoffGreenLog m hm r₀ s
    let V := ordinaryEffectivePath hm r₀ U.operator s
    let J := effectiveMarked K ∘ U.operator
    (∀ p, physicalScreeningGapAt m hm hr δ (U.operator p)) →
    physicalMarkedArityProfile μ ht V J r 8 k =
      ENNReal.ofReal (scaledCumulantNorm (2-2*(k:ℤ)) r
        (physicalRelativeCumulant μ ht (physicalOneMarkedSlots V J i) e)) := by
  intro μ U₀ U r hr K V J hGap
  have hK : K = cutoffGreen m (r^2) hm (pow_pos hr 2) := cutoffGreenLog_eq_of_radius hm hr₀ hr rfl
  have hV : V = effectivePotential (cutoffGreen m (r^2) hm (pow_pos hr 2)) ∘ U.operator :=
    ordinaryEffectivePath_eq_at_logRadius hm hr₀ U.operator s
  have hJ : J = effectiveMarked (cutoffGreen m (r^2) hm (pow_pos hr 2)) ∘ U.operator := by
    change effectiveMarked K ∘ U.operator = _
    rw [hK]
  rw [hV,hJ]
  exact physicalMarkedArityProfile_valid_eq_anchored hm hr ht hδ hε hB φ W strength C L q i e hGap

set_option maxHeartbeats 1900000 in
theorem physicalMarkedClock_covariances_le_of_arity {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m r₀ t δ ε B : ℝ}
    (hm : 0 < m) (hr₀ : 0 < r₀) (ht : 0 < t) (hδ : 0 < δ) (hε : 0 < ε) (hB : 0 ≤ B)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (strength C L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius) (s : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    let μ := physicalScreeningProductLaw P L q
    let U₀ := clampedScreeningInitial hB strength ε C (φ.sample W ε) (φ.measurable_sample W ε)
    let U := physicalScreeningValidOnProduct hm U₀ q
    let r := r₀*Real.exp s
    let hr := mul_pos hr₀ (Real.exp_pos s)
    let K := cutoffGreenLog m hm r₀ s
    let V := ordinaryEffectivePath hm r₀ U.operator s
    let J := effectiveMarked K ∘ U.operator
    let F (A B : (Ω × (Fin n → UnitTorusCandidate)) → UnitTorusOperator) :=
      physicalRelativeCumulant μ ht (![A,B] : Fin 2 → _) coarseCovarianceOrder
    (∀ p, physicalScreeningGapAt m hm hr δ (U.operator p)) →
    physicalMarkedArityProfile μ ht V J r 8 2 ≤ ENNReal.ofReal M →
    Integrable (F J V) ∧ scaledCumulantNorm (-2) r (F J V) ≤ M ∧ scaledCumulantNorm (-2) r (F V J) ≤ M := by
  intro μ U₀ U r hr K V J F hGap hProfile
  have hN (i : Fin 2) : scaledCumulantNorm (-2) r
      (physicalRelativeCumulant μ ht (physicalOneMarkedSlots V J i) coarseCovarianceOrder) ≤ M := by
    have h := physicalMarkedArityProfile_clock_eq_anchored hm hr₀ ht hδ hε hB φ W strength C L q s
      i coarseCovarianceOrder hGap
    rw [show (2-2*((2:ℕ):ℤ)) = -2 by norm_num] at h
    exact (ENNReal.ofReal_le_ofReal_iff hM).mp (h.symm ▸ hProfile)
  have h₀ : physicalOneMarkedSlots V J (0:Fin 2) = (![J,V] : Fin 2 → _) := by
    funext j
    fin_cases j <;> simp [physicalOneMarkedSlots]
  have h₁ : physicalOneMarkedSlots V J (1:Fin 2) = (![V,J] : Fin 2 → _) := by
    funext j
    fin_cases j <;> simp [physicalOneMarkedSlots]
  have hI : Integrable (F J V) := by
    let A : Fin 2 → (Ω × (Fin n → UnitTorusCandidate)) → UnitTorusOperator := ![J,V]
    obtain ⟨D,hD,hI,hV,hJ,hVm,hJm⟩ := U.exists_clockEffectiveFields_bounds hm hr₀ hδ s hGap
    have hA (i : Fin 2) (f : UnitTorusL2) : Measurable (fun ω => A i ω f) := by
      fin_cases i
      · exact hJm f
      · exact hVm f
    have hB (i : Fin 2) (ω) : ‖A i ω‖ ≤ D := by
      fin_cases i
      · exact hJ ω
      · exact hV ω
    obtain ⟨hF,E,hE⟩ := physicalRelativeCumulant_measurable_bounded μ ht hD A coarseCovarianceOrder hA hB
    exact (integrable_const E).mono' hF.aestronglyMeasurable (.of_forall hE)
  exact ⟨hI,by simpa only [h₀] using hN 0,by simpa only [h₁] using hN 1⟩

set_option maxHeartbeats 2300000 in
theorem exists_physicalMarkedClock_derivative_le_of_arity {m α : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hα' : α ≤ 1/4) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {r₀ ε B δ : ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε) (hB : 0 ≤ B) (hδ : 0 < δ)
      (strength C L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius) (s : ℝ) {M : ℝ} (hM : 0 ≤ M),
      let μ := physicalScreeningProductLaw P L q
      let U₀ := clampedScreeningInitial hB strength ε C (φ.sample W ε) (φ.measurable_sample W ε)
      let U := physicalScreeningValidOnProduct hm U₀ q
      let r := r₀*Real.exp s
      let hr := mul_pos hr₀ (Real.exp_pos s)
      let ht := mul_pos hα (cutoffTime_pos hr₀ s)
      let K := cutoffGreenLog m hm r₀ s
      let V := ordinaryEffectivePath hm r₀ U.operator s
      let J := effectiveMarked K ∘ U.operator
      let a := (r^2 : ℝ)*‖physicalArityFullMass μ ht V 1‖
      let b := physicalArityFullMass μ ht V 2
      let j := physicalMarkedClockMass μ (r₀ := r₀) hm U.operator s
      (∀ ω, physicalScreeningGapAt m hm hr δ (U.operator ω)) → r ≤ 1 → r^2 ≤ 1/2 →
      physicalMarkedArityProfile μ ht V J r 8 2 ≤ ENNReal.ofReal M →
      ‖physicalMarkedClockMassDerivative μ hm hr₀ U.operator s‖ ≤ B₀*(M+a*‖j‖+‖b‖*‖j‖) := by
  obtain ⟨B,hB',hDefect⟩ := exists_physicalMarkedClockValidDrift_defect_le hm hα hα'
  obtain ⟨D,hD,hCrude⟩ := exists_markedClockDrift_crude_of_defect_le hα hB'
  refine ⟨D,hD,?_⟩
  intro Ω _ P _ φ W r₀ ε Bclamp δ hr₀ hε hCl hδ strength C L n q s M hM μ U₀ U r hr ht K V J a b j
    hGap hr₁ hr₂ hArity
  let e := torusOperatorMode 1 (0:Grid 4)
  let a' := ((cutoffTime r₀ s:ℝ):ℂ)*(∫ ω,kernelPair (V ω) e e ∂μ)
  let F := physicalRelativeCumulant μ ht (![J,V] : Fin 2 → _) coarseCovarianceOrder
  let dj := physicalMarkedClockMassDerivative μ hm hr₀ U.operator s
  obtain ⟨D₀,hD₀,hI,hV,hJ,hVm,hJm⟩ := U.exists_clockEffectiveFields_bounds hm hr₀ hδ s hGap
  obtain ⟨hFI,hFN,_⟩ := physicalMarkedClock_covariances_le_of_arity hm hr₀ ht hδ hε hCl φ W strength C L q s
    hM hGap hArity
  have hτ : cutoffTime r₀ s = r^2 := cutoffTime_eq_logRadius_sq _ _
  have hE : physicalMarkedMixedClockDefect (r₀ := r₀) μ hm ht U.operator s =
      F-(b*j) • physicalMarkedMixedTreeProfile α r true := by
    have hS : physicalMarkedEffectiveSlots (0:Fin 2) hm r₀ U.operator s = (![J,V] : Fin 2 → _) := by
      funext i ω
      fin_cases i <;> simp [physicalMarkedEffectiveSlots,J,V,K]
    funext z
    unfold physicalMarkedMixedClockDefect physicalMarkedMixedDefectAtHeat
    simp only [hS,ht,hτ,physicalMarkedMixedTreeProfile,physicalMarkedMixedTreeFixedHeat,Pi.sub_apply,
      Pi.smul_apply,smul_eq_mul,F,b,j]
    rfl
  have hDf := hDefect φ W hr₀ hε hCl strength C L q hD₀ hr₁ hr₂ hI hV hJ
  have hDf' : ‖dj-2*(heatContractionConstant:ℂ)*b*j‖ ≤ B*(scaledCumulantNorm (-2) r
      (F-(b*j) • physicalMarkedMixedTreeProfile α r true)+‖a'+(heatContractionConstant:ℂ)*b‖*‖j‖+
      r^2*‖b‖*‖j‖) := by
    rw [← hE]
    exact hDf
  have ha : ‖a'‖ = a := by
    letI : IsProbabilityMeasure μ := physicalScreeningProductLaw_isProbabilityMeasure P L q
    have hh := physicalArityFullMass_one_eq_testedMean μ ht hD₀ V hVm hV
    have hMean : physicalArityFullMass μ ht V 1 = ∫ ω,kernelPair (V ω) e e ∂μ := by
      simpa only [torusOperatorFourierBasis_apply,e] using hh
    have hAbs : ‖a'‖ = r^2*‖∫ ω,kernelPair (V ω) e e ∂μ‖ := by
      simp only [a',norm_mul,Complex.norm_real,hτ,Real.norm_of_nonneg (sq_nonneg r)]
    exact hAbs.trans (congrArg (fun u : ℂ => r^2*‖u‖) hMean.symm)
  have h := hCrude hr hr₁ F hFI a' b j dj hDf'
  rw [ha] at h
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add_right (add_le_add_right hFN _) _) hD)

end FixedMass
