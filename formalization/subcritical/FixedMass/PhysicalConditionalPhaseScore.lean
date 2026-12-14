import FixedMass.PhysicalConditionalContourBound
import FixedMass.PhysicalCoupledScoreIntegration
import FixedMass.PhysicalCoupledScoreMoments
import FixedMass.PhysicalLikelihoodRegularity

/-! Bound the derivative term in the actual conditional insertion
contour by the physical relative score under the original fresh-mark
law at every nonnegative height. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace Interval NNReal

noncomputable section
namespace FixedMass

local instance physicalConditionalPhaseScore_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

namespace PhysicalCoupledLocationStage

set_option maxHeartbeats 1300000 in
theorem norm_actual_contour_derivative_le_relative_score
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
    {σ η g y : ℝ} (hσ : 0 < σ) (hη : 0 ≤ η) (hg : 0 < g) (hy : 0 ≤ y) :
    let tree := activationHistoryTree A L m hm K z M ss U V
    let w (b : History ss) (t : ℝ) := gaussianPDFReal 0 v t*historyWeight m hm t t ss U V b*
      activationProbability q.delta (screeningEnergy m hm q (P b) t x)
    let I (b : History ss) (t : ℝ) :=
      (physicalActivationScoreEvent m hm q (P b) x).indicator (fun _ ↦ (1 : ℝ)) t
    let C (b : History ss) (t : ℝ) := |t| / (v : ℝ) +
      (physicalActivationScoreConstant q K : ℝ)*(8+32*Real.exp 2) +
      historyRelativeRareCount A L m hm K z M t (ss.map left) U (leftHistory ss b) +
      historyRelativeRareCount A L m hm K z M t (ss.map right) V (rightHistory ss b)
    let Δ (b : History ss) (t : ℝ) :=
      localGaussianPhase m hm (Y b) D σ η g s f ((t : ℂ)+(y : ℂ)*Complex.I) -
        localGaussianPhase m hm (X b) D σ η g s f ((t : ℂ)+(y : ℂ)*Complex.I)
    let Z (u : ℝ × HistoryMarks ss) := realizedHistory m hm u.1 u.1 ss U V u.2
    let μ := (gaussianReal 0 v).prod (historyMarkLaw ss)
    (∀ᵐ t : ℝ, tree.HasDerivs t) →
    (∀ᵐ t : ℝ, tree.ScoreBound (fun _ ↦ E) t) →
    ‖∑ b : History ss, ∫ t : ℝ, ((deriv (w b) t : ℝ) : ℂ)*Δ b t‖ ≤
      (∫ u : ℝ × HistoryMarks ss, I (Z u) u.1*C (Z u) u.1*‖Δ (Z u) u.1‖ ∂μ) +
        4*(batchHistorySize ss : ℝ)*E := by
  intro tree w I C Δ Z μ hTD hTS
  have hB (b : History ss) (t : ℝ) : ‖Δ b t‖ ≤ 2 :=
    norm_localGaussianPhase_sub_le_two m hm (X b) (Y b) D (hX b) (hY b) hD hσ hη hg s f (by simpa using hy)
  have hΔC (b : History ss) : Continuous (Δ b) := by
    let H (t : ℝ) : ℂ := (t : ℂ)+(y : ℂ)*Complex.I
    have hH : Continuous H := by unfold H; fun_prop
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    have hz : 0 ≤ (H t).im := by simpa [H] using hy
    let J (u : ℂ) := localGaussianPhase m hm (Y b) D σ η g s f u -
      localGaussianPhase m hm (X b) D σ η g s f u
    have hJ : ContinuousAt J (H t) :=
      ((differentiableAt_localGaussianPhase m hm (Y b) D (hY b) hD hσ hη g s f hz).sub
        (differentiableAt_localGaussianPhase m hm (X b) D (hX b) hD hσ hη g s f hz)).continuousAt
    change ContinuousAt (J ∘ H) t
    exact ContinuousAt.comp (f := H) (x := t) hJ (hH.continuousAt (x := t))
  let F (t : ℝ) (b : History ss) := ‖Δ b t‖
  have hFM (b : History ss) : Measurable (fun t ↦ F t b) := (hΔC b).norm.measurable
  have hF₀ (t : ℝ) (b : History ss) : 0 ≤ F t b := norm_nonneg _
  have hF (t : ℝ) (b : History ss) : F t b ≤ 2 := hB b t
  let P' (b : History ss) (t : ℝ) := historyWeight m hm t t ss U V b*
    activationProbability q.delta (screeningEnergy m hm q (P b) t x)
  have hW (b : History ss) : Integrable (fun t : ℝ ↦ ((deriv (w b) t : ℝ) : ℂ)) := by
    obtain ⟨ℓ,hℓ⟩ := exists_lipschitzWith_historyWeight_mul_activation m hm K ss U V (P b)
      hU hV (hP b) hδ q hqδ x b
    have hWt (t : ℝ) : (0 ≤ P' b t ∧ P' b t ≤ 1) := by
      let a := activationProbability q.delta (screeningEnergy m hm q (P b) t x)
      have hW₀ := historyWeight_nonneg m hm t t ss U V b
      have hMass := measure_realizedHistoryFiber m hm t t ss U V b
      have hA : ENNReal.ofReal (historyWeight m hm t t ss U V b) ≤ 1 := by rw [← hMass]; exact prob_le_one
      have hW₁ := ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1) |>.mp (by simpa using hA)
      have hA₀ : 0 ≤ a := activationProfile_nonneg _
      have hA₁ : a ≤ 1 := activationProfile_le_one _
      exact ⟨mul_nonneg hW₀ hA₀,(mul_le_of_le_one_right hW₀ hA₁).trans hW₁⟩
    have h := (centeredGaussian_mul_lipschitzProbability_hasContourData v hv (P' b) hℓ hWt).2.2.2.1
    have hEq : (fun t : ℝ ↦ gaussianPDFReal 0 v t*P' b t) = w b := by
      funext t
      simp only [w,P',mul_assoc]
    rwa [hEq] at h
  have hI := integrable_relative_insert_score_observable A L m hm K z M 2
    ss U V q v x P F hFM hF₀ hF
  have hS := integral_insertedGaussianHistory_score_le A L m hm K z M E 2 hE ss U V q hqδ hv
    x P hP F hF₀ hF hTD hTS hFM hI
  have hN := norm_sum_integrals_mul_le_integral_sum_norms
    (fun b t ↦ ((deriv (w b) t : ℝ) : ℂ)) Δ hW
    (fun b ↦ (hΔC b).measurable) 2 hB
  simp only [Complex.norm_real,Real.norm_eq_abs] at hN
  refine hN.trans (hS.trans_eq ?_)
  ring

end PhysicalCoupledLocationStage
end FixedMass
