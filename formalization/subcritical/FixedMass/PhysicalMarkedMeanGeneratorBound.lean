import FixedMass.PhysicalMarkedMeanGenerator

/-! Weighted estimate of the projected marked mean generator at a later
radius, in terms of its actual two mixed covariances and means. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 3700000 in
theorem exists_physicalMarkedMeanGenerator_projected_atOutput_le {α : ℝ}
    (hα : 0 < α) (hα' : α ≤ 1/4) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {m r₀ s δ M D R : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hδ : 0 < δ) (hM : 0 ≤ M) (hD : 0 ≤ D)
      (U : Ω → UnitTorusOperator) (hU : ∀ ω, ‖U ω‖ ≤ M)
      (hApply : ∀ u, Measurable (fun ω => U ω u))
      (hUnit : ∀ v ∈ Metric.ball s δ, ∀ ω, IsUnit (1-U ω*cutoffGreenLog m hm r₀ v))
      (hV : ∀ v ∈ Metric.ball s δ, ∀ ω, ‖ordinaryEffectivePath hm r₀ U v ω‖ ≤ D)
      (hJ : ∀ v ∈ Metric.ball s δ, ∀ ω, ‖effectiveMarked (cutoffGreenLog m hm r₀ v) (U ω)‖ ≤ D)
      (hH : ∀ v ∈ Metric.ball s δ, ‖cutoffHeatLog m hr₀ v‖ ≤ D),
      let r := r₀*Real.exp s
      let hr := mul_pos hr₀ (Real.exp_pos s)
      r ≤ 1 → ∀ (hrR : r < R),
      let ht := mul_pos hα (cutoffTime_pos hr₀ s)
      let hT := mul_pos hα (sq_pos_of_pos (hr.trans hrR))
      let V := ordinaryEffectivePath hm r₀ U s
      let J (ω : Ω) := effectiveMarked (cutoffGreenLog m hm r₀ s) (U ω)
      let G (_ : Fin 1) := physicalMarkedOneGenerator V J (cutoffHeatLog m hr₀ s)
      let A (F : Ω → UnitTorusOperator) (z : UnitTorus × UnitTorus) := ∫ ω,physicalHeatSmoothedKernel ht (F ω) z ∂P
      let C (F G : Ω → UnitTorusOperator) := physicalRelativeCumulant P ht (![F,G] : Fin 2 → _) coarseCovarianceOrder
      let e := physicalMeanEndpointOrder
      (∀ a z, A V (a+z.1,a+z.2) = A V z) → (∀ a z, A J (a+z.1,a+z.2) = A J z) →
      (∀ a z, physicalHeatCumulant P ht G ((a+·) ∘ z) = physicalHeatCumulant P ht G z) →
      (∀ z, physicalRelativeCumulant P ht G e (-z) = physicalRelativeCumulant P ht G e z) →
      scaledCumulantNorm 0 R (removeCumulantDiagonal (α*R^2) (physicalRelativeCumulant P hT G e)) ≤ B*(r/R)^2*
        (scaledCumulantNorm (-2) r (C J V)+scaledCumulantNorm (-2) r (C V J)+
          2*scaledCumulantNorm 0 r (meanRelativeKernel (A J))*ordinaryCumulantNorm 1 r (meanRelativeKernel (A V))) := by
  obtain ⟨B₀,hB₀,hTrans⟩ := exists_physicalMarkedMeanGenerator_projected_scaleTransport hα
  obtain ⟨B₁,hB₁,hSrc⟩ := exists_markedMeanRelativeSource_norm_le hα hα'
  obtain ⟨B₂,hB₂,hProj⟩ := scaledCumulantNorm_removeDiagonal_le (n := 1) (L := 1) hα
  refine ⟨B₀*B₁*B₂,by positivity,?_⟩
  intro Ω _ P _ m r₀ s δ M D R hm hr₀ hδ hM hD U hU hApply hUnit hV hJ hH
    r hr hr₁ hrR ht hT V J G A C e hSV hSJ hSta hEven
  let K := physicalResidualConnector m α (r^2)
  have hs : s ∈ Metric.ball s δ := Metric.mem_ball_self hδ
  have hτ : cutoffTime r₀ s = r^2 := by
    dsimp only [cutoffTime,r]
    rw [mul_pow,← Real.exp_nat_mul]
    simp only [Nat.cast_ofNat]
  have hδr : α*cutoffTime r₀ s = α*r^2 := congrArg (α*·) hτ
  have hVm := measurable_ordinaryEffectivePath_apply hm hr₀ U hM hU hApply (hUnit s hs)
  have hJm (u : UnitTorusL2) : Measurable (fun ω => J ω u) := by
    have hK := cutoffGreenPath_of_pos hm (cutoffTime_pos hr₀ s)
    have h := hUnit s hs
    simp only [cutoffGreenLog,hK] at h
    simpa only [J,cutoffGreenLog,hK] using measurable_effectiveMarked_apply U hM hU hApply hm
      (cutoffTime_pos hr₀ s) h u
  have hMC (U : Ω → UnitTorusOperator) (hU : ∀ f, Measurable (fun ω => U ω f)) (hB : ∀ ω, ‖U ω‖ ≤ D) : Continuous (A U) := by
    have h := continuous_physicalHeatCumulant_of_operator_bound P ht hD (fun _ : Fin 1 => U)
      (fun _ => hU) (fun _ => hB)
    let f (z : UnitTorus × UnitTorus) (i : Fin 1 × Bool) := if i.2 then z.2 else z.1
    have hf : Continuous f := continuous_pi fun i => by
      rcases i with ⟨_,b⟩
      cases b
      · exact continuous_fst
      · exact continuous_snd
    have he : A U = (physicalHeatCumulant P ht (fun _ : Fin 1 => U)) ∘ f := by
      funext z
      simp only [A,Function.comp_apply,physicalHeatCumulant,uvOrderedCumulant_fin_one,f,Bool.false_eq_true,if_false,if_true]
    rw [he]
    exact h.comp hf
  have hCC (V₁ V₂ : Ω → UnitTorusOperator) (h₁ : ∀ f, Measurable (fun ω => V₁ ω f))
      (h₂ : ∀ f, Measurable (fun ω => V₂ ω f)) (hB₁ : ∀ ω, ‖V₁ ω‖ ≤ D) (hB₂ : ∀ ω, ‖V₂ ω‖ ≤ D) :
      Continuous (C V₁ V₂) := by
    have h := continuous_physicalHeatCumulant_of_operator_bound P ht hD (![V₁,V₂] : Fin 2 → _)
      (by intro i f; fin_cases i; exact h₁ f; exact h₂ f) (by intro i ω; fin_cases i; exact hB₁ ω; exact hB₂ ω)
    exact h.comp (continuous_pi fun j => by
      simp only [Function.comp_apply]
      cases coarseCovarianceOrder j using Fin.cases
      · exact continuous_const
      · exact continuous_apply _)
  let V₁ := markedMeanRelativeSource (C J V) (A J) (A V) K
  let V₂ := markedMeanRelativeSource (C V J) (A V) (A J) K
  have hK : Continuous K := continuous_const.mul (Complex.continuous_ofReal.comp
    (uvCompactTorusHeat4_continuous (smoothingResidualTime_pos (by linarith only [hα']) (sq_pos_of_pos hr))))
  have hJV := hCC J V hJm hVm (hJ s hs) (hV s hs)
  have hVJ := hCC V J hVm hJm (hV s hs) (hJ s hs)
  have hAV := hMC V hVm (hV s hs)
  have hAJ := hMC J hJm (hJ s hs)
  have hSrcC (Z : (Fin 3 → UnitTorus) → ℂ) (A B : UnitTorus × UnitTorus → ℂ)
      (hZ : Continuous Z) (hA : Continuous A) (hB : Continuous B) : Continuous (markedMeanRelativeSource Z A B K) := by
    have hA' : Continuous (meanRelativeKernel A) := hA.comp (continuous_const.prodMk (continuous_apply 0))
    have hB' : Continuous (meanRelativeKernel B) := hB.comp (continuous_const.prodMk (continuous_apply 0))
    exact (continuous_meanUpwardRelativeSource Z K hZ hK).add
      (continuous_relativeKernelConvolution (continuous_relativeKernelConvolution hA' (hK.comp (continuous_apply 0))) hB')
  have hV₁ : Integrable V₁ := (hSrcC _ _ _ hJV hAJ hAV).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hV₂ : Integrable V₂ := (hSrcC _ _ _ hVJ hAV hAJ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let X := physicalRelativeCumulant P ht G e
  have hX : X = V₁+V₂ := by
    have h := physicalMarkedMeanGenerator_eq_relativeSources P hm hr₀ hα (by linarith only [hα'])
      hδ hM hD U hU hApply hUnit hV hJ hH hSV hSJ
    dsimp only at h
    have hK' : physicalResidualConnector m α (cutoffTime r₀ s) = K :=
      congrArg (physicalResidualConnector m α) hτ
    rw [hK'] at h
    exact h
  let E := scaledCumulantNorm (-2) r (C J V)+scaledCumulantNorm (-2) r (C V J)+
    2*scaledCumulantNorm 0 r (meanRelativeKernel (A J))*ordinaryCumulantNorm 1 r (meanRelativeKernel (A V))
  have hXL : scaledCumulantNorm 0 r X ≤ B₁*E := by
    rw [hX]
    have h₁ := hSrc hm.le hr hr₁ _ _ _ hJV hAJ hAV true
    have h₂ := hSrc hm.le hr hr₁ _ _ _ hVJ hAV hAJ false
    change scaledCumulantNorm 0 r V₁ ≤ B₁*(scaledCumulantNorm (-2) r (C J V)+
      scaledCumulantNorm 0 r (meanRelativeKernel (A J))*ordinaryCumulantNorm 1 r (meanRelativeKernel (A V))) at h₁
    change scaledCumulantNorm 0 r V₂ ≤ B₁*(scaledCumulantNorm (-2) r (C V J)+
      ordinaryCumulantNorm 1 r (meanRelativeKernel (A V))*scaledCumulantNorm 0 r (meanRelativeKernel (A J))) at h₂
    exact ((scaledCumulantNorm_add_le hr 0 hV₁ hV₂).trans (add_le_add h₁ h₂)).trans_eq (by dsimp only [E]; ring)
  let ht' := mul_pos hα (sq_pos_of_pos hr)
  have hXi : Integrable X := by rw [hX]; exact hV₁.add hV₂
  have hXp := (hProj hr 0 X hXi).trans (mul_le_mul_of_nonneg_left hXL hB₂)
  have hR := hTrans P hr hrR hD hD V J (cutoffHeatLog m hr₀ s) hVm hJm (hV s hs) (hJ s hs)
  have hTime := physicalHeatCumulant_eq_of_time_eq P ht' ht hδr.symm G
  have hEq : physicalRelativeCumulant P ht' G e = X := by
    funext z
    exact congrFun hTime (Fin.cons 0 z ∘ e)
  have hSta' : ∀ a z, physicalHeatCumulant P ht' G ((a+·) ∘ z) = physicalHeatCumulant P ht' G z := by
    intro a z
    rw [hTime]
    exact hSta a z
  have hEven' : ∀ z, physicalRelativeCumulant P ht' G e (-z) = physicalRelativeCumulant P ht' G e z := by
    intro z
    rw [hEq]
    exact hEven z
  have hh := hR hSta' hEven'
  rw [hEq] at hh
  exact (hh.trans (mul_le_mul_of_nonneg_left hXp (by positivity))).trans_eq (by dsimp only [E]; ring)

end FixedMass
