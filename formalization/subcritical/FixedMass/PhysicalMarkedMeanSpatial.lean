import FixedMass.PhysicalMarkedMeanFlow
import FixedMass.PhysicalMixedConnectorFourier
import FixedMass.PhysicalMarkedMeanStationarity

/-! The exact marked zero-mode flow on the actual Gaussian--Poisson
prefix, expressed with its two anchored mixed covariances. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem physicalMarkedMean_hasDerivAt_anchoredMixedCovariance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (L m : ℝ) (hm : 0 < m) {r₀ : ℝ} (hr : 0 < r₀) {α : ℝ} (hα : 0 < α) (hα' : α < 1 / 2)
    {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (strength C : ℝ)
    {n : ℕ} (q : Fin n → ScreeningRadius) {s δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c)
    (hGap : ∀ t ∈ Metric.ball s δ, ∀ p (u : UnitTorusDomain),
      c*‖(u : UnitTorusL2)‖^2 ≤
        (⟪(u : UnitTorusL2), screenedOperator m (cutoffTime r₀ t) hm (cutoffTime_pos hr t)
          ((physicalScreeningOnProduct m hm (clampedScreeningInitial hB strength ε C (φ.sample W ε)
            (φ.measurable_sample W ε)) q).operator p) u⟫_ℂ).re) :
    let μ := physicalScreeningProductLaw P L q
    let U := physicalScreeningOnProduct m hm (clampedScreeningInitial hB strength ε C
      (φ.sample W ε) (φ.measurable_sample W ε)) q
    let τ := cutoffTime r₀ s
    let ht := mul_pos hα (cutoffTime_pos hr s)
    let V := ordinaryEffectivePath hm r₀ U.operator s
    let J (t : ℝ) p := effectiveMarked (cutoffGreenLog m hm r₀ t) (U.operator p)
    let e := torusOperatorFourierBasis 1 0
    let a := ∫ p,kernelPair (V p) e e ∂μ
    let j (t : ℝ) := ∫ p,kernelPair (J t p) e e ∂μ
    let K := physicalResidualConnector m α τ
    let F (A B : (Ω × (Fin n → UnitTorusCandidate)) → UnitTorusOperator) :=
      physicalRelativeCumulant μ ht (![A,B] : Fin 2 → _) coarseCovarianceOrder
    HasDerivAt j (2*(heatConnectorWeight m τ 0 : ℂ)*(a*j s) +
      (∫ z,K (z 0-z 1)*F V (J s) z) + (∫ z,K (z 0-z 1)*F (J s) V z)) s := by
  intro μ U τ ht V J e a j K F
  letI : IsProbabilityMeasure μ := physicalScreeningProductLaw_isProbabilityMeasure P L q
  let pτ := cutoffTime_pos hr s
  let G := cutoffGreen m τ hm pτ
  let X := Ω × (Fin n → UnitTorusCandidate)
  let F' (mark : Bool) (x : X) := if mark then J s x else V x
  have hs : s ∈ Metric.ball s δ := Metric.mem_ball_self hδ
  have hUnit : ∀ x : X, IsUnit (1 - U.operator x*G) := fun x ↦
    screenedFactor_isUnit_of_positive_gap hm pτ hc _ (U.operator_inner_symmetric x) (hGap s hs x)
  have hG : cutoffGreenLog m hm r₀ s = G := cutoffGreenPath_of_pos hm pτ
  have hV : V = fun x ↦ effectivePotential G (U.operator x) := by
    unfold V ordinaryEffectivePath
    rw [hG]
  have hJ : J s = fun x ↦ effectiveMarked G (U.operator x) := by
    unfold J
    rw [hG]
  let D := 1+U.bound+U.bound^2*c⁻¹+(1+U.bound*c⁻¹)^2
  have hD₁ : 1 ≤ D := by
    dsimp only [D]
    nlinarith only [U.bound_nonneg, sq_nonneg (1+U.bound*c⁻¹),
      mul_nonneg (sq_nonneg U.bound) (inv_nonneg.mpr hc.le)]
  have hVm (f : UnitTorusL2) : Measurable (fun x ↦ V x f) := by
    rw [hV]
    exact measurable_effectivePotential_apply U.operator U.bound_nonneg U.operator_norm_le U.operator_measurable
      hm pτ hUnit f
  have hJm (f : UnitTorusL2) : Measurable (fun x ↦ J s x f) := by
    rw [hJ]
    exact measurable_effectiveMarked_apply U.operator U.bound_nonneg U.operator_norm_le U.operator_measurable
      hm pτ hUnit f
  have hBound (mark : Bool) (x : X) : ‖F' mark x‖ ≤ D := by
    have hb := effective_fields_norm_le hm pτ hc (U.operator x) (U.operator_inner_symmetric x) (hGap s hs x)
    have hUb := U.operator_norm_le x
    have hz : 0 ≤ ‖U.operator x‖ := norm_nonneg _
    have hc' : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
    cases mark
    · simp only [F',Bool.false_eq_true,if_false,hV]
      exact hb.1.trans ((add_le_add hUb (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz hUb 2) hc')).trans
        (by dsimp only [D]; nlinarith only [sq_nonneg (1+U.bound*c⁻¹)]))
    · simp only [F',if_true,hJ]
      exact hb.2.trans ((pow_le_pow_left₀ (by positivity)
        (add_le_add_left (mul_le_mul_of_nonneg_right hUb hc') 1) 2).trans
        (by dsimp only [D]; nlinarith only [U.bound_nonneg,mul_nonneg (sq_nonneg U.bound) hc']))
  have hMeas (mark : Bool) (f : UnitTorusL2) : Measurable (fun x ↦ F' mark x f) := by
    cases mark <;> first | exact hVm f | exact hJm f
  have hStationaryMean (mark : Bool) (u : UnitTorus) (z : UnitTorus × UnitTorus) :
      (∫ ω,physicalHeatSmoothedKernel ht (F' mark ω) (u+z.1,u+z.2) ∂μ) =
        ∫ ω,physicalHeatSmoothedKernel ht (F' mark ω) z ∂μ := by
    have hh := physicalEffectiveHeatKernel_mean_translate ht φ W m τ hm pτ hB hε strength C L q mark u z
    cases mark <;> simpa only [F',Bool.false_eq_true,if_false,if_true,hV,hJ] using hh
  have hStationaryPair (l r : Bool) (u : UnitTorus) (z : Fin 2 × Bool → UnitTorus) :
      physicalHeatCumulant μ ht (![F' l,F' r] : Fin 2 → X → UnitTorusOperator) ((u+·) ∘ z) =
        physicalHeatCumulant μ ht (![F' l,F' r] : Fin 2 → X → UnitTorusOperator) z := by
    have hh := physicalEffectiveCumulant_translate ht φ W m τ hm pτ hB hε strength C L q (![l,r] : Fin 2 → Bool) z u
    have hEq : (![F' l,F' r] : Fin 2 → X → UnitTorusOperator) = fun i x ↦
        if (![l,r] : Fin 2 → Bool) i then effectiveMarked G (U.operator x)
        else effectivePotential G (U.operator x) := by
      funext i x
      fin_cases i
      · change F' l x = (if l then effectiveMarked G (U.operator x) else effectivePotential G (U.operator x))
        simp only [F',hV,hJ]
      · change F' r x = (if r then effectiveMarked G (U.operator x) else effectivePotential G (U.operator x))
        simp only [F',hV,hJ]
    simpa only [hEq,physicalEffectiveCumulant,G] using hh
  have hOff (k l : Grid 4) (hkl : l ≠ k) :
      (∫ p,kernelPair (V p) (torusOperatorFourierBasis 1 k) (torusOperatorFourierBasis 1 l) ∂μ) = 0 := by
    rw [hV]
    exact physicalEffectivePotential_offDiagonal_mean_zero φ W m τ hm pτ hB hε strength C L q k l hkl
  have h₁ := physicalMixedConnector_fourier_eq_anchored (m := m) μ hr hα hα' s hD₁
    (F' false) (F' true) (hMeas false) (hMeas true) (hBound false) (hBound true)
    (fun k hk ↦ Or.inl (hOff 0 k hk)) (hStationaryPair false true) (hStationaryMean false) (hStationaryMean true)
  have h₂ := physicalMixedConnector_fourier_eq_anchored (m := m) μ hr hα hα' s hD₁
    (F' true) (F' false) (hMeas true) (hMeas false) (hBound true) (hBound false)
    (fun k hk ↦ Or.inr (hOff k 0 hk.symm)) (hStationaryPair true false) (hStationaryMean true) (hStationaryMean false)
  have hh := physicalMarkedMean_hasDerivAt_covariance φ W L m hm hr hB hε strength C q hδ hc hGap
  dsimp only at h₁ h₂ hh
  simp only [F',Bool.false_eq_true,if_false,if_true] at h₁ h₂
  rwa [h₁,h₂] at hh

end FixedMass
