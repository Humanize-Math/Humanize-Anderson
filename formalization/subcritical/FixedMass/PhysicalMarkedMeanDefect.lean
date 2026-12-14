import FixedMass.PhysicalMarkedMixedTreeContraction
import FixedMass.PhysicalCumulantMeasurability
import FixedMass.PhysicalNonlinearFrozenMoments

/-! On the actual Gaussian–Poisson prefix, the marked constant-mode
equation has the manuscript's linear drift and the two spatial defects. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 3300000 in
set_option maxRecDepth 3000 in
theorem exists_physicalMarkedMean_hasDerivAt_profileDefect_le
    {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (hα' : α ≤ 1/4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      (L : ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (strength C₀ : ℝ)
      {n : ℕ} (q : Fin n → ScreeningRadius) {s δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c)
      (hGap : ∀ t ∈ Metric.ball s δ, ∀ p (u : UnitTorusDomain),
        c*‖(u : UnitTorusL2)‖^2 ≤
          (⟪(u : UnitTorusL2), screenedOperator m (cutoffTime r₀ t) hm (cutoffTime_pos hr₀ t)
            ((physicalScreeningOnProduct m hm (clampedScreeningInitial hB strength ε C₀ (φ.sample W ε)
              (φ.measurable_sample W ε)) q).operator p) u⟫_ℂ).re),
      let r := r₀*Real.exp s
      r ≤ 1 → r^2 ≤ 1/2 →
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct m hm (clampedScreeningInitial hB strength ε C₀
        (φ.sample W ε) (φ.measurable_sample W ε)) q
      let τ := cutoffTime r₀ s
      let ht := mul_pos hα (cutoffTime_pos hr₀ s)
      let V := ordinaryEffectivePath hm r₀ U.operator s
      let J (t : ℝ) p := effectiveMarked (cutoffGreenLog m hm r₀ t) (U.operator p)
      let e := torusOperatorFourierBasis 1 0
      let a := (τ:ℂ)*(∫ p,kernelPair (V p) e e ∂μ)
      let j (t : ℝ) := ∫ p,kernelPair (J t p) e e ∂μ
      let F (A B : (Ω × (Fin n → UnitTorusCandidate)) → UnitTorusOperator) :=
        physicalRelativeCumulant μ ht (![A,B] : Fin 2 → _) coarseCovarianceOrder
      let b := ∫ z,F V V z
      let E₀ := F V (J s)-(b*j s) • physicalMarkedMixedTreeProfile α r false
      let E₁ := F (J s) V-(b*j s) • physicalMarkedMixedTreeProfile α r true
      ∃ dj : ℂ, HasDerivAt j dj s ∧ ‖dj-2*(heatContractionConstant:ℂ)*b*j s‖ ≤
        C*(scaledCumulantNorm (-2) r E₀+scaledCumulantNorm (-2) r E₁+
          ‖a+(heatContractionConstant : ℂ)*b‖*‖j s‖+r^2*‖b‖*‖j s‖) := by
  obtain ⟨C,hC,hDefect⟩ := exists_physicalMarkedZeroMode_profileDefect_le hm.le hα hα'
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ φ W L r₀ hr₀ B ε hB hε strength C₀ n q s δ c hδ hc hGap r hr₁ hr₂ μ U τ ht V J e a j F b E₀ E₁
  letI : IsProbabilityMeasure μ := physicalScreeningProductLaw_isProbabilityMeasure P L q
  have hr : 0 < r := mul_pos hr₀ (Real.exp_pos _)
  have hτ : 0 < τ := cutoffTime_pos hr₀ s
  have hτr : τ = r^2 := cutoffTime_eq_logRadius_sq r₀ s
  have hs : s ∈ Metric.ball s δ := Metric.mem_ball_self hδ
  let K := cutoffGreen m τ hm hτ
  have hVeq : V = fun p => effectivePotential K (U.operator p) := by
    change (fun p => effectivePotential (cutoffGreenPath m hm τ) (U.operator p)) = _
    rw [cutoffGreenPath_of_pos hm hτ]
  have hJeq : J s = fun p => effectiveMarked K (U.operator p) := by
    dsimp only [J,cutoffGreenLog,K]
    rw [cutoffGreenPath_of_pos hm hτ]
  have hVm (f : UnitTorusL2) : Measurable (fun p => V p f) := by
    rw [hVeq]
    exact (U.measurable_effectiveAction m τ hm hτ f).fst
  have hJm (f : UnitTorusL2) : Measurable (fun p => J s p f) := by
    rw [hJeq]
    exact (U.measurable_effectiveAction m τ hm hτ f).snd.fst
  let Dv := U.bound+U.bound^2*c⁻¹
  let Dj := (1+U.bound*c⁻¹)^2
  let D := max Dv Dj
  have hD₀ : 0 ≤ Dv := by dsimp only [Dv]; have := U.bound_nonneg; positivity
  have hD : 0 ≤ D := hD₀.trans (le_max_left _ _)
  have hBounds (ω : Ω × (Fin n → UnitTorusCandidate)) : ‖V ω‖ ≤ D ∧ ‖J s ω‖ ≤ D := by
    have h := effective_fields_norm_le hm hτ hc (U.operator ω) (U.operator_inner_symmetric ω) (hGap s hs ω)
    have hU := U.operator_norm_le ω
    have hU₀ := U.bound_nonneg
    rw [hVeq,hJeq]
    refine ⟨h.1.trans ?_,h.2.trans ?_⟩
    · exact (add_le_add hU (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hU 2)
        (inv_nonneg.mpr hc.le))).trans (le_max_left _ _)
    · exact (pow_le_pow_left₀ (by positivity) (add_le_add_left (mul_le_mul_of_nonneg_right hU
        (inv_nonneg.mpr hc.le)) _) 2).trans (le_max_right _ _)
  have hInt (A B : (Ω × (Fin n → UnitTorusCandidate)) → UnitTorusOperator)
      (hA : ∀ f, Measurable (fun p => A p f)) (hB : ∀ f, Measurable (fun p => B p f))
      (hAb : ∀ p, ‖A p‖ ≤ D) (hBb : ∀ p, ‖B p‖ ≤ D) : Integrable (F A B) := by
    have hM (i : Fin 2) (f : UnitTorusL2) : Measurable (fun ω => (![A,B] : Fin 2 → _ ) i ω f) := by
      fin_cases i
      · exact hA f
      · exact hB f
    have hB (i : Fin 2) (ω : Ω × (Fin n → UnitTorusCandidate)) : ‖(![A,B] : Fin 2 → _) i ω‖ ≤ D := by
      fin_cases i
      · exact hAb ω
      · exact hBb ω
    obtain ⟨hMeas,K,hK⟩ := physicalRelativeCumulant_measurable_bounded μ ht hD (![A,B] : Fin 2 → _)
      coarseCovarianceOrder hM hB
    exact (integrable_const K).mono' hMeas.aestronglyMeasurable (.of_forall hK)
  let M₀ := physicalMarkedMixedUpwardMass m α r (F V (J s))
  let M₁ := physicalMarkedMixedUpwardMass m α r (F (J s) V)
  let dj := 4*(Real.exp (-(m*r^2)) : ℂ)*a*j s+M₀+M₁
  have hLine := physicalMarkedMean_hasDerivAt_anchoredMixedCovariance φ W L m hm hr₀ hα
    (by linarith only [hα']) hB hε strength C₀ q hδ hc hGap
  have hDeriv : HasDerivAt j dj s := by
    apply hLine.congr_deriv
    change 2*(heatConnectorWeight m τ 0 : ℂ)*((∫ p,kernelPair (V p) e e ∂μ)*j s)+
      (∫ z,physicalResidualConnector m α τ (z 0-z 1)*F V (J s) z)+
      (∫ z,physicalResidualConnector m α τ (z 0-z 1)*F (J s) V z) = dj
    rw [heatConnectorWeight_zero]
    dsimp only [dj,M₀,M₁,physicalMarkedMixedUpwardMass,a]
    rw [hτr]
    rw [show -(r^2*m) = -(m*r^2) by ring]
    push_cast
    ring
  refine ⟨dj,hDeriv,?_⟩
  exact hDefect hr hr₁ hr₂ a b (j s) _ _
    (hInt _ _ hVm hJm (fun p => (hBounds p).1) (fun p => (hBounds p).2))
    (hInt _ _ hJm hVm (fun p => (hBounds p).2) (fun p => (hBounds p).1))

end FixedMass
