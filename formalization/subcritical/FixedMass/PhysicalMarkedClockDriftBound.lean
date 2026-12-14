import FixedMass.PhysicalMarkedClockContractions

/-! The physical §4.4 response equation controlled by the same
one-marked mixed defect as the finite-radius Duhamel estimate. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
theorem exists_physicalMarkedClockMassDerivative_defect_le {m α : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hα' : α ≤ 1/4) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {r₀ s M : ℝ} (hr₀ : 0 < r₀) (hM : 0 ≤ M) (U : Ω → UnitTorusOperator),
      let r := r₀*Real.exp s
      let τ := cutoffTime r₀ s
      let ht := mul_pos hα (cutoffTime_pos hr₀ s)
      let V := ordinaryEffectivePath hm r₀ U s
      let J (ω : Ω) := effectiveMarked (cutoffGreenLog m hm r₀ s) (U ω)
      let e := torusOperatorMode 1 (0:Grid 4)
      let a := (τ:ℂ)*(∫ ω,kernelPair (V ω) e e ∂P)
      let b := physicalArityFullMass P ht V 2
      let j := physicalMarkedClockMass P (r₀ := r₀) hm U s
      let E := physicalMarkedMixedClockDefect (r₀ := r₀) P hm ht U s
      r ≤ 1 → r^2 ≤ 1/2 →
      (∀ ω, IsUnit (1-U ω*cutoffGreenLog m hm r₀ s)) →
      (∀ ω (f g : UnitTorusL2), ⟪U ω f,g⟫_ℂ = ⟪f,U ω g⟫_ℂ) →
      (∀ f, Measurable (fun ω => V ω f)) → (∀ f, Measurable (fun ω => J ω f)) →
      (∀ ω, ‖V ω‖ ≤ M) → (∀ ω, ‖J ω‖ ≤ M) →
      (∀ a x, physicalHeatCumulant P ht (![V,J] : Fin 2 → _) ((a+·) ∘ x) =
        physicalHeatCumulant P ht (![V,J] : Fin 2 → _) x) →
      (∀ a x, physicalHeatCumulant P ht (![J,V] : Fin 2 → _) ((a+·) ∘ x) =
        physicalHeatCumulant P ht (![J,V] : Fin 2 → _) x) →
      (∀ a (z : UnitTorus × UnitTorus), (∫ ω,physicalHeatSmoothedKernel ht (V ω) (a+z.1,a+z.2) ∂P) =
        ∫ ω,physicalHeatSmoothedKernel ht (V ω) z ∂P) →
      (∀ a (z : UnitTorus × UnitTorus), (∫ ω,physicalHeatSmoothedKernel ht (J ω) (a+z.1,a+z.2) ∂P) =
        ∫ ω,physicalHeatSmoothedKernel ht (J ω) z ∂P) →
      ‖physicalMarkedClockMassDerivative P hm hr₀ U s-2*(heatContractionConstant:ℂ)*b*j‖ ≤
        B*(scaledCumulantNorm (-2) r E+‖a+(heatContractionConstant:ℂ)*b‖*‖j‖+r^2*‖b‖*‖j‖) := by
  obtain ⟨B,hB,h⟩ := exists_physicalMarkedZeroMode_singleProfileDefect_le hm.le hα hα'
  refine ⟨B,hB,?_⟩
  intro Ω _ P _ r₀ s M hr₀ hM U r τ ht V J e a b j E hr₁ hr₂ hI hU hV hJ hVb hJb hVJ hJV hVS hJS
  have hr : 0 < r := mul_pos hr₀ (Real.exp_pos s)
  have hτ : 0 < τ := cutoffTime_pos hr₀ s
  have hτr : τ = r^2 := by
    dsimp only [τ,cutoffTime,r]
    rw [mul_pow,← Real.exp_nat_mul]
    simp only [Nat.cast_ofNat]
  let K := cutoffGreen m τ hm hτ
  have hK : cutoffGreenLog m hm r₀ s = K := cutoffGreenPath_of_pos hm hτ
  have hI₀ (ω : Ω) : IsUnit (1-U ω*K) := by rw [← hK]; exact hI ω
  have hVA (ω : Ω) (f g : UnitTorusL2) : ⟪V ω f,g⟫_ℂ = ⟪f,V ω g⟫_ℂ := by
    simpa only [V,ordinaryEffectivePath,hK] using effectivePotential_inner_symmetric hm hτ (hI₀ ω) (hU ω) f g
  have hJA (ω : Ω) (f g : UnitTorusL2) : ⟪J ω f,g⟫_ℂ = ⟪f,J ω g⟫_ℂ := by
    simpa only [J,hK] using effectiveMarked_inner_symmetric_of_screened hm hτ (hI₀ ω) (hU ω) f g
  let F (A B : Ω → UnitTorusOperator) :=
    physicalRelativeCumulant P ht (![A,B] : Fin 2 → _) coarseCovarianceOrder
  have hEq : physicalMarkedClockMassDerivative P hm hr₀ U s =
      4*(Real.exp (-(m*r^2)):ℂ)*a*j+physicalMarkedMixedUpwardMass m α r (F V J)+
        physicalMarkedMixedUpwardMass m α r (F J V) :=
    physicalMarkedClockMassDerivative_eq_contractions P hm hr₀ hα (by linarith) s hM U
      hV hJ hVb hJb hVJ hJV hVS hJS
  have hF : Integrable (F J V) := by
    have hM₀ (i : Fin 2) (f : UnitTorusL2) :
        Measurable (fun ω => (![J,V] : Fin 2 → Ω → UnitTorusOperator) i ω f) := by
      fin_cases i
      · exact hJ f
      · exact hV f
    have hMb (i : Fin 2) (ω : Ω) : ‖(![J,V] : Fin 2 → Ω → UnitTorusOperator) i ω‖ ≤ M := by
      fin_cases i
      · exact hJb ω
      · exact hVb ω
    obtain ⟨hMeas,K₀,hK₀⟩ := physicalRelativeCumulant_measurable_bounded P ht hM (![J,V] : Fin 2 → _)
      coarseCovarianceOrder hM₀ hMb
    exact (integrable_const K₀).mono' hMeas.aestronglyMeasurable (.of_forall hK₀)
  have hE : E = F J V-(b*j) • physicalMarkedMixedTreeProfile α r true := by
    have hSlots : physicalMarkedEffectiveSlots (0:Fin 2) hm r₀ U s = (![J,V] : Fin 2 → _) := by
      funext i ω
      fin_cases i
      · change physicalMarkedEffectiveSlots (0:Fin 2) hm r₀ U s 0 ω = J ω
        rw [physicalMarkedEffectiveSlots,if_pos (Eq.refl (0:Fin 2))]
      · change physicalMarkedEffectiveSlots (0:Fin 2) hm r₀ U s 1 ω = V ω
        rw [physicalMarkedEffectiveSlots,if_neg (by decide : (1:Fin 2) ≠ 0)]
    funext z
    change physicalRelativeCumulant P ht (physicalMarkedEffectiveSlots (0:Fin 2) hm r₀ U s) coarseCovarianceOrder z-
      (b*j)*physicalMarkedMixedTreeFixedHeat true (α*τ) τ z = _
    rw [hSlots,hτr]
    rfl
  have hConj := physicalMarkedMixedUpwardMass_conj_swap (m := m) P hr₀ hα (by linarith) s hM
    J V hJ hV hJb hVb hJA hVA (cutoffHeatLog_inner_symmetric hr₀ s) hJV hVJ hJS hVS
  have hb := physicalArityFullMass_two_conj_eq_self_of_symmetric P ht hM V hV hVb hVA
  have hj := physicalMarkedClockMass_conj_eq_self P hm hr₀ U hI hU
  rw [hEq,hE]
  exact h hr hr₁ hr₂ a b j hb hj (F V J) (F J V) hF hConj

end FixedMass
