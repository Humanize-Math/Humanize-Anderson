import FixedMass.PhysicalMarkedMixedDefectInitialTransport
import FixedMass.PhysicalMarkedClockArityReadout
import FixedMass.PhysicalArityMassHeatInvariant

/-! Transporting the mixed defect from the starting clock radius to a
fixed observation radius, with its actual initial arity and zero modes. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Classical

noncomputable section
namespace FixedMass

local instance physicalMarkedMixedInitialClockUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
theorem exists_physicalMarkedMixedDefect_clockStart_le {α : ℝ} (hα : 0 < α) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {m r₀ ε B δ : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hε : 0 < ε) (hB : 0 ≤ B) (hδ : 0 < δ)
      (strength C L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius) (s : ℝ) {R M : ℝ}
      (hR : r₀*Real.exp s ≤ R) (hM : 0 ≤ M),
      let μ := physicalScreeningProductLaw P L q
      let U₀ := clampedScreeningInitial hB strength ε C (φ.sample W ε) (φ.measurable_sample W ε)
      let U := physicalScreeningValidOnProduct hm U₀ q
      let r := r₀*Real.exp s
      let hr := mul_pos hr₀ (Real.exp_pos s)
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let hT := mul_pos hα (sq_pos_of_pos (hr.trans_le hR))
      let K := cutoffGreenLog m hm r₀ s
      let V := ordinaryEffectivePath hm r₀ U.operator s
      let J := effectiveMarked K ∘ U.operator
      let b := physicalArityFullMass μ hT V 2
      let j := physicalMarkedClockMass μ (r₀ := r₀) hm U.operator s
      (∀ ω, physicalScreeningGapAt m hm hr δ (U.operator ω)) →
      physicalMarkedArityProfile μ ht V J r 8 2 ≤ ENNReal.ofReal M →
      scaledCumulantNorm (-2) R (physicalMarkedMixedClockDefect (r₀ := r₀) μ hm hT U.operator s) ≤
        B₀*(r/R)^2*(M+‖b‖*‖j‖) := by
  obtain ⟨D,hD,hTransport⟩ := exists_physicalMarkedMixedDefect_atObservation_le hα
  refine ⟨D,hD,?_⟩
  intro Ω _ P _ φ W m r₀ ε B δ hm hr₀ hε hB hδ strength C L n q s R M hR hM
    μ U₀ U r hr ht hT K V J b j hGap hProfile
  let A : Fin 2 → (Ω × (Fin n → UnitTorusCandidate)) → UnitTorusOperator := ![J,V]
  obtain ⟨D₀,hD₀,hI,hV,hJ,hVm,hJm⟩ := U.exists_clockEffectiveFields_bounds hm hr₀ hδ s hGap
  have hAm (i : Fin 2) (f : UnitTorusL2) : Measurable (fun ω => A i ω f) := by
    fin_cases i
    · exact hJm f
    · exact hVm f
  have hAb (i : Fin 2) (ω) : ‖A i ω‖ ≤ D₀ := by
    fin_cases i
    · exact hJ ω
    · exact hV ω
  have hK : K = cutoffGreen m (r^2) hm (pow_pos hr 2) := cutoffGreenLog_eq_of_radius hm hr₀ hr rfl
  have hS (y : UnitTorus) (x : Fin 2 × Bool → UnitTorus) :
      physicalHeatCumulant μ ht A ((y+·) ∘ x) = physicalHeatCumulant μ ht A x := by
    let f (i : Fin 2) : Bool := decide (i=0)
    have hEq : A = fun i ω => markedEffectiveChoice (cutoffGreen m (r^2) hm (pow_pos hr 2)) (U.operator ω) (f i) := by
      funext i ω
      fin_cases i <;> simp [A,f,J,K,hK,ordinaryEffectivePath,V,markedEffectiveChoice]
    rw [hEq]
    exact physicalMarkedValid_slots_translate hm (pow_pos hr 2) ht hε hB φ W strength C L q f y x
  have hF : physicalMarkedEffectiveSlots (0:Fin 2) hm r₀ U.operator s = A := by
    funext i ω
    fin_cases i <;> simp [physicalMarkedEffectiveSlots,A,J,V,K]
  have hτ : cutoffTime r₀ s = r^2 := cutoffTime_eq_logRadius_sq _ _
  have hE : physicalMarkedMixedClockDefect (r₀ := r₀) μ hm hT U.operator s = fun x =>
      physicalRelativeCumulant μ hT A coarseCovarianceOrder x-
        b*j*physicalMarkedMixedTreeFixedHeat true (α*R^2) (r^2) x := by
    funext x
    unfold physicalMarkedMixedClockDefect physicalMarkedMixedDefectAtHeat
    simp only [hF,hτ,hT,b,j,V]
  have hFN := (physicalMarkedClock_covariances_le_of_arity hm hr₀ ht hδ hε hB φ W strength C L q s
    hM hGap hProfile).2.1
  rw [hE]
  refine (hTransport μ hr hR hD₀ A hAm hAb hS b j).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add_right hFN _) (mul_nonneg hD (sq_nonneg _))

end FixedMass
