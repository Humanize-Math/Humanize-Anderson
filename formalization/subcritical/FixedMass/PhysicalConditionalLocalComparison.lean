import FixedMass.PhysicalConditionalPoissonContour
import FixedMass.PhysicalConditionalPhaseScore
import FixedMass.PoissonConditionalAmplitudeEstimate

/-! Conditional local comparison for the actual inserted-candidate
activation, after fixing the residual fields and the Poisson centres. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace Interval NNReal

namespace FixedMass
noncomputable section

local instance physicalConditionalLocalComparison_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

namespace PhysicalCoupledLocationStage

set_option maxHeartbeats 2600000 in
theorem norm_actual_conditional_inserted_phase_le_reference_envelope
    (A L m : ℝ) (hm : 0 < m) (K : ℝ≥0) (z : UnitTorus) (M E : ℝ) (hE : 0 ≤ E)
    (ss : List PhysicalCoupledLocationStage) (U V : ScreeningPotentialSection ℝ)
    (hU : LipschitzWith K U.operator) (hV : LipschitzWith K V.operator)
    (hδ : ∀ s ∈ ss, 0 < s.radius.delta)
    (q : ScreeningRadius) (hqδ : 0 < q.delta) {v : ℝ≥0} (hv : v ≠ 0) (x : UnitTorus)
    (P : History ss → ScreeningPotentialSection ℝ) (hP : ∀ b, LipschitzWith K (P b).operator)
    {J : Type*} (s : Finset J) (f : J → UnitTorusL2)
    (X Y : History ss → UnitTorusOperator) (D : UnitTorusOperator)
    (hX : ∀ b u w, ⟪X b u,w⟫_ℂ = ⟪u,X b w⟫_ℂ)
    (hY : ∀ b u w, ⟪Y b u,w⟫_ℂ = ⟪u,Y b w⟫_ℂ)
    (hD : ∀ u w, ⟪D u,w⟫_ℂ = ⟪u,D w⟫_ℂ)
    {σ η g : ℝ} (hσ : 0 < σ) (hη : 0 ≤ η) (hg : 0 < g)
    (hL : 0 ≤ L) {c : ℝ} (hc : 0 ≤ c)
    (Ref : ℝ × HistoryMarks ss → ℝ) (hRef : Measurable Ref) (B : ℝ)
    (hRefB : ∀ u, 0 ≤ Ref u ∧ Ref u ≤ B)
    (Clip : Set (ℝ × HistoryMarks ss)) (hClip : MeasurableSet Clip) :
    let b (u : ℝ × HistoryMarks ss) := realizedHistory m hm u.1 u.1 ss U V u.2
    let θ (u : ℝ × HistoryMarks ss) :=
      activationProbability q.delta (screeningEnergy m hm q (P (b u)) u.1 x)
    let Δ (y : ℝ) (u : ℝ × HistoryMarks ss) :=
      localGaussianPhase m hm (Y (b u)) D σ η g s f ((u.1 : ℂ)+(y : ℂ)*Complex.I) -
        localGaussianPhase m hm (X (b u)) D σ η g s f ((u.1 : ℂ)+(y : ℂ)*Complex.I)
    let Rare := {u : ℝ × HistoryMarks ss | u.1 ∈ physicalActivationScoreEvent m hm q (P (b u)) x}
    let C (u : ℝ × HistoryMarks ss) := |u.1| / (v : ℝ) +
      (physicalActivationScoreConstant q K : ℝ)*(8+32*Real.exp 2) +
      historyRelativeRareCount A L m hm K z M u.1 (ss.map left) U (leftHistory ss (b u)) +
      historyRelativeRareCount A L m hm K z M u.1 (ss.map right) V (rightHistory ss (b u))
    let μ := (gaussianReal 0 v).prod (historyMarkLaw ss)
    (∀ᵐ t : ℝ, (activationHistoryTree A L m hm K z M ss U V).HasDerivs t) →
    (∀ᵐ t : ℝ, (activationHistoryTree A L m hm K z M ss U V).ScoreBound (fun _ ↦ E) t) →
    (∀ y, 0 < y → y ≤ 1 → ∀ᵐ u ∂μ, u ∉ Clip → ‖Δ y u‖ ≤ (c*y⁻¹)*Ref u) →
    ‖∫ u, (θ u : ℂ)*Δ 0 u ∂μ‖ ≤
      c*(∫ u, Rare.indicator Ref u ∂μ)+2*μ.real Clip+
      Real.exp (-10*L)*(2*∫ u, Rare.indicator C u ∂μ) +
      10*L*c*(∫ u, Rare.indicator (fun p ↦ C p*Ref p) u ∂μ) +
      2*(∫ u, Clip.indicator (Rare.indicator C) u ∂μ)+4*(batchHistorySize ss : ℝ)*E := by
  intro b θ Δ Rare C μ hTD hTS hGood
  let θ₀ (a : History ss) (t : ℝ) := activationProbability q.delta (screeningEnergy m hm q (P a) t x)
  let δ₀ (y : ℝ) (a : History ss) (t : ℝ) :=
    localGaussianPhase m hm (Y a) D σ η g s f ((t : ℂ)+(y : ℂ)*Complex.I) -
      localGaussianPhase m hm (X a) D σ η g s f ((t : ℂ)+(y : ℂ)*Complex.I)
  let C₀ (a : History ss) (t : ℝ) := |t| / (v : ℝ) +
    (physicalActivationScoreConstant q K : ℝ)*(8+32*Real.exp 2) +
    historyRelativeRareCount A L m hm K z M t (ss.map left) U (leftHistory ss a) +
    historyRelativeRareCount A L m hm K z M t (ss.map right) V (rightHistory ss a)
  let R (y : ℝ) := ∑ a : History ss, ∫ t : ℝ, ((deriv (fun t ↦
    gaussianPDFReal 0 v t*historyWeight m hm t t ss U V a*θ₀ a t) t : ℝ) : ℂ)*δ₀ y a t
  have hR₀ := integral_actual_inserted_phase_eq_contour m hm ss U V hv s f X Y D hX hY hD
    hσ hη hg K hU hV hδ q hqδ x P hP
  have hR : IntervalIntegrable R volume 0 1 ∧
      (∫ u, (θ u : ℂ)*Δ 0 u ∂μ) = (∫ u, (θ u : ℂ)*Δ 1 u ∂μ) +
        Complex.I*∫ y in Ioc (0 : ℝ) 1, R y := by
    simpa only [R,δ₀,θ₀,θ,Δ,b,μ,mul_assoc,Complex.ofReal_zero,Complex.ofReal_one,
      zero_mul,one_mul,add_zero] using hR₀
  have hδM (y : ℝ) (hy : 0 ≤ y) (a : History ss) : Measurable (δ₀ y a) := by
    let W (t : ℝ) : ℂ := (t : ℂ)+(y : ℂ)*Complex.I
    have hW : Continuous W := by unfold W; fun_prop
    refine (continuous_iff_continuousAt.mpr fun t ↦ ?_).measurable
    have ht : 0 ≤ (W t).im := by simpa [W] using hy
    let S (w : ℂ) := localGaussianPhase m hm (Y a) D σ η g s f w -
      localGaussianPhase m hm (X a) D σ η g s f w
    have hS : ContinuousAt S (W t) :=
      ((differentiableAt_localGaussianPhase m hm (Y a) D (hY a) hD hσ hη g s f ht).sub
        (differentiableAt_localGaussianPhase m hm (X a) D (hX a) hD hσ hη g s f ht)).continuousAt
    change ContinuousAt (S ∘ W) t
    exact ContinuousAt.comp (f := W) (x := t) hS hW.continuousAt
  have hΔM (y : ℝ) (hy : 0 ≤ y) : Measurable (Δ y) :=
    measurable_realizedHistory_phase m hm ss U V (fun t a ↦ δ₀ y a t) (hδM y hy)
  have hΔB (y : ℝ) (hy : 0 ≤ y) (u : ℝ × HistoryMarks ss) : ‖Δ y u‖ ≤ 2 :=
    norm_localGaussianPhase_sub_le_two m hm (X (b u)) (Y (b u)) D
      (hX _) (hY _) hD hσ hη hg s f (by simpa using hy)
  have hRare : MeasurableSet Rare := by
    let V₀ (a : History ss) (t : ℝ) :=
      (physicalActivationScoreEvent m hm q (P a) x).indicator (fun _ ↦ (1 : ℝ)) t
    have hV₀ (a : History ss) : Measurable (V₀ a) :=
      measurable_const.indicator (measurableSet_physicalActivationScoreEvent m hm q (P a) x)
    have hVM : Measurable (fun u : ℝ × HistoryMarks ss ↦ V₀ (b u) u.1) :=
      Complex.continuous_re.measurable.comp
        (measurable_realizedHistory_phase m hm ss U V (fun t a ↦ (V₀ a t : ℂ))
          (fun a ↦ Complex.continuous_ofReal.measurable.comp (hV₀ a)))
    convert hVM (measurableSet_singleton (1 : ℝ)) using 1
    ext u
    by_cases h : u ∈ Rare <;> simp [Rare,V₀] at h ⊢
  have hInd (u : ℝ × HistoryMarks ss) :
      (physicalActivationScoreEvent m hm q (P (b u)) x).indicator (fun _ ↦ (1 : ℝ)) u.1 =
        Rare.indicator (fun _ ↦ (1 : ℝ)) u := by
    by_cases h : u ∈ Rare
    · rw [indicator_of_mem h,indicator_of_mem (show u.1 ∈ _ from h)]
    · rw [indicator_of_not_mem h,indicator_of_not_mem (show u.1 ∉ _ from h)]
  have hCM₀ (a : History ss) : Measurable (C₀ a) :=
    (((measurable_id.abs.div_const _).add measurable_const).add
      (measurable_historyRelativeRareCount A L m hm K z M (ss.map left) U (leftHistory ss a))).add
      (measurable_historyRelativeRareCount A L m hm K z M (ss.map right) V (rightHistory ss a))
  have hCM : Measurable C := Complex.continuous_re.measurable.comp
    (measurable_realizedHistory_phase m hm ss U V (fun t a ↦ (C₀ a t : ℂ))
      (fun a ↦ Complex.continuous_ofReal.measurable.comp (hCM₀ a)))
  have hC₀ (u : ℝ × HistoryMarks ss) : 0 ≤ C u := by
    dsimp only [C]
    exact add_nonneg (add_nonneg (add_nonneg (div_nonneg (abs_nonneg _) v.coe_nonneg)
      (by positivity)) (historyRelativeRareCount_bounds A L m hm K z M u.1 (ss.map left) U (leftHistory ss (b u))).1)
      (historyRelativeRareCount_bounds A L m hm K z M u.1 (ss.map right) V (rightHistory ss (b u))).1
  let cap (ls : List ScreeningLocationStage) :=
    (ls.map fun a ↦ localStageScoreFactor a.radius K A L*(a.count : ℝ)).sum
  let Q := (physicalActivationScoreConstant q K : ℝ)*(8+32*Real.exp 2) +
    cap (ss.map left) + cap (ss.map right)
  have hCap (u : ℝ × HistoryMarks ss) : C u ≤ |u.1| / (v : ℝ)+Q := by
    have h₀ := (historyRelativeRareCount_bounds A L m hm K z M u.1 (ss.map left) U (leftHistory ss (b u))).2
    have h₁ := (historyRelativeRareCount_bounds A L m hm K z M u.1 (ss.map right) V (rightHistory ss (b u))).2
    dsimp only [C,Q,cap]
    linarith only [h₀,h₁]
  have hAbs : Integrable (fun u : ℝ × HistoryMarks ss ↦ |u.1|) μ := by
    have h := integrable_abs_centeredGaussian v
    have hf : μ.map Prod.fst = gaussianReal 0 v := by simp [μ,Measure.map_fst_prod]
    rw [← hf] at h
    exact h.comp_measurable measurable_fst
  have hC : Integrable C μ :=
    ((hAbs.div_const (v : ℝ)).add (integrable_const Q)).mono' hCM.aestronglyMeasurable
      (ae_of_all _ fun u ↦ by rw [Real.norm_of_nonneg (hC₀ u)]; exact hCap u)
  have hRefI : Integrable Ref μ := (integrable_const B).mono' hRef.aestronglyMeasurable
    (ae_of_all _ fun u ↦ by rw [Real.norm_of_nonneg (hRefB u).1]; exact (hRefB u).2)
  have hCR : Integrable (fun u ↦ C u*Ref u) μ :=
    (hC.mul_const B).mono' (hCM.mul hRef).aestronglyMeasurable (ae_of_all _ fun u ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hC₀ u) (hRefB u).1)]
      exact mul_le_mul_of_nonneg_left (hRefB u).2 (hC₀ u))
  have hTop : ‖∫ u, (θ u : ℂ)*Δ 1 u ∂μ‖ ≤ ∫ u, Rare.indicator (fun u ↦ ‖Δ 1 u‖) u ∂μ := by
    have hInt : Integrable (fun u ↦ ‖Δ 1 u‖) μ := (integrable_const (2 : ℝ)).mono'
      (hΔM 1 zero_le_one).norm.aestronglyMeasurable (ae_of_all _ fun u ↦ by simpa using hΔB 1 zero_le_one u)
    apply norm_integral_le_of_norm_le (hInt.indicator hRare)
    exact ae_of_all _ fun u ↦ by
      have hθ : θ u ≤ Rare.indicator (fun _ ↦ (1 : ℝ)) u :=
        (physicalActivationDecision_probability_le_rare A L m hm q (P (b u)) K hqδ x u.1).trans_eq (hInd u)
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ θ u from activationProfile_nonneg _)]
      by_cases h : u ∈ Rare
      · rw [indicator_of_mem h] at hθ ⊢
        exact mul_le_of_le_one_left (norm_nonneg _) hθ
      · rw [indicator_of_not_mem h] at hθ ⊢
        exact mul_nonpos_of_nonpos_of_nonneg hθ (norm_nonneg _)
  have hScore (y : ℝ) (hy : 0 < y) (_hy₁ : y ≤ 1) : ‖R y‖ ≤
      (∫ u, Rare.indicator (fun u ↦ ‖Δ y u‖) u*C u ∂μ)+4*(batchHistorySize ss : ℝ)*E := by
    have h := norm_actual_contour_derivative_le_relative_score A L m hm K z M E hE ss U V
      hU hV hδ q hqδ hv x P hP s f X Y D hX hY hD hσ hη hg hy.le hTD hTS
    convert h using 1
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun u ↦ by
      change Rare.indicator (fun u ↦ ‖Δ y u‖) u*C u =
        (physicalActivationScoreEvent m hm q (P (b u)) x).indicator (fun _ ↦ (1 : ℝ)) u.1*C u*‖Δ y u‖
      rw [hInd]
      by_cases h : u ∈ Rare
      · rw [indicator_of_mem h,indicator_of_mem h,one_mul,mul_comm]
      · simp only [indicator_of_not_mem h,zero_mul]
  have h := norm_conditional_contour_le_integrated_reference_envelope _ _ R hR.1 hR.2
    hRare hClip (fun y u ↦ ‖Δ y u‖) Ref C (fun y hy _ ↦ (hΔM y hy.le).norm)
    hRefI hC hCR hL hc (fun _ _ _ _ ↦ norm_nonneg _)
    (fun y hy _ ↦ hΔB y hy.le) (fun u ↦ (hRefB u).1) hC₀ hGood hTop hScore
  exact h

end PhysicalCoupledLocationStage
end
end FixedMass
