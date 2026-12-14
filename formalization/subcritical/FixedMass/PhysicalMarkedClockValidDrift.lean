import FixedMass.PhysicalMarkedClockDriftBound

/-! The marked response drift along the actual valid prefix law. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2300000 in
theorem exists_physicalMarkedClockValidDrift_defect_le {m α : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hα' : α ≤ 1/4) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {r₀ ε Bclamp : ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε) (hCl : 0 ≤ Bclamp)
      (strength counterterm L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius)
      {s M : ℝ} (hM : 0 ≤ M),
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningValidOnProduct hm (clampedScreeningInitial hCl strength ε counterterm
        (φ.sample W ε) (φ.measurable_sample W ε)) q
      let r := r₀*Real.exp s
      let τ := cutoffTime r₀ s
      let ht := mul_pos hα (cutoffTime_pos hr₀ s)
      let V := ordinaryEffectivePath hm r₀ U.operator s
      let J (ω : Ω × (Fin n → UnitTorusCandidate)) := effectiveMarked (cutoffGreenLog m hm r₀ s) (U.operator ω)
      let e := torusOperatorMode 1 (0:Grid 4)
      let a := (τ:ℂ)*(∫ ω,kernelPair (V ω) e e ∂μ)
      let b := physicalArityFullMass μ ht V 2
      let j := physicalMarkedClockMass μ (r₀ := r₀) hm U.operator s
      let E := physicalMarkedMixedClockDefect (r₀ := r₀) μ hm ht U.operator s
      r ≤ 1 → r^2 ≤ 1/2 →
      (∀ ω, IsUnit (1-U.operator ω*cutoffGreenLog m hm r₀ s)) →
      (∀ ω, ‖V ω‖ ≤ M) → (∀ ω, ‖J ω‖ ≤ M) →
      ‖physicalMarkedClockMassDerivative μ hm hr₀ U.operator s-2*(heatContractionConstant:ℂ)*b*j‖ ≤
        B*(scaledCumulantNorm (-2) r E+‖a+(heatContractionConstant:ℂ)*b‖*‖j‖+r^2*‖b‖*‖j‖) := by
  obtain ⟨B,hB,h⟩ := exists_physicalMarkedClockMassDerivative_defect_le hm hα hα'
  refine ⟨B,hB,?_⟩
  intro Ω _ P _ φ W r₀ ε Bclamp hr₀ hε hCl strength counterterm L n q s M hM μ U r τ ht V J e a b j E
    hr₁ hr₂ hI hVb hJb
  letI : IsProbabilityMeasure μ := physicalScreeningProductLaw_isProbabilityMeasure P L q
  let X := Ω × (Fin n → UnitTorusCandidate)
  let hτ := cutoffTime_pos hr₀ s
  let K := cutoffGreen m τ hm hτ
  have hK : cutoffGreenLog m hm r₀ s = K := cutoffGreenPath_of_pos hm hτ
  have hVm (f : UnitTorusL2) : Measurable (fun ω => V ω f) :=
    measurable_ordinaryEffectivePath_apply hm hr₀ U.operator U.bound_nonneg U.operator_norm_le U.operator_measurable hI f
  have hJm (f : UnitTorusL2) : Measurable (fun ω => J ω f) := by
    change Measurable (fun ω => effectiveMarked (cutoffGreenLog m hm r₀ s) (U.operator ω) f)
    rw [hK]
    exact (U.measurable_effectiveAction m τ hm hτ f).snd.fst
  let F (mark : Bool) (ω : X) := markedEffectiveChoice K (U.operator ω) mark
  have hF (mark : Bool) : F mark = if mark then J else V := by
    funext ω
    cases mark <;> simp only [F,markedEffectiveChoice,Bool.false_eq_true,if_false,if_true,J,V,ordinaryEffectivePath,hK]
  have hSta (left right : Bool) (a : UnitTorus) (x : Fin 2 × Bool → UnitTorus) :
      physicalHeatCumulant μ ht (![F left,F right] : Fin 2 → _) ((a+·) ∘ x) =
        physicalHeatCumulant μ ht (![F left,F right] : Fin 2 → _) x := by
    let c : Fin 2 → Bool := ![left,right]
    have h₀ : (fun i => F (c i)) = (![F left,F right] : Fin 2 → _) := by
      funext i
      fin_cases i <;> rfl
    have h₁ := physicalMarkedValid_slots_translate hm hτ ht hε hCl φ W strength counterterm L q c a x
    change physicalHeatCumulant μ ht (fun i => F (c i)) ((a+·) ∘ x) =
      physicalHeatCumulant μ ht (fun i => F (c i)) x at h₁
    rwa [h₀] at h₁
  have hMeanSta (flag : Bool) (a : UnitTorus) (z : UnitTorus × UnitTorus) :
      (∫ ω,physicalHeatSmoothedKernel ht (F flag ω) (a+z.1,a+z.2) ∂μ) =
        ∫ ω,physicalHeatSmoothedKernel ht (F flag ω) z ∂μ :=
    physicalMarkedValid_mean_translate hm hτ ht hε hCl φ W strength counterterm L q flag a z
  exact h μ hr₀ hM U.operator hr₁ hr₂ hI (fun ω => U.operator_inner_symmetric ω) hVm hJm hVb hJb
    (fun a x => by simpa only [hF,Bool.false_eq_true,if_false,if_true] using hSta false true a x)
    (fun a x => by simpa only [hF,Bool.false_eq_true,if_false,if_true] using hSta true false a x)
    (fun a z => by simpa only [hF,Bool.false_eq_true,if_false] using hMeanSta false a z)
    (fun a z => by simpa only [hF,if_true] using hMeanSta true a z)

end FixedMass
