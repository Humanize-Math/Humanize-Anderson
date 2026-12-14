import FixedMass.PhysicalCoupledGaussianMarksLaw
import FixedMass.PhysicalCoupledContourScore

/-! Integrated real observables of the actual conditional history,
in the form needed for the score and truncation estimates. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace NNReal

noncomputable section
namespace FixedMass

local instance physicalCoupledScoreIntegration_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

namespace PhysicalCoupledLocationStage

theorem integral_realizedHistory_gaussianMarks_real_density
    (m : ℝ) (hm : 0 < m) (ss : List PhysicalCoupledLocationStage)
    (U V : ScreeningPotentialSection ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (F : ℝ → History ss → ℝ)
    (hF : Integrable (fun p : ℝ × HistoryMarks ss ↦ F p.1 (realizedHistory m hm p.1 p.1 ss U V p.2))
      ((gaussianReal 0 v).prod (historyMarkLaw ss))) :
    (∫ p : ℝ × HistoryMarks ss, F p.1 (realizedHistory m hm p.1 p.1 ss U V p.2)
      ∂(gaussianReal 0 v).prod (historyMarkLaw ss)) =
      ∫ t, ∑ b : History ss, gaussianPDFReal 0 v t*historyWeight m hm t t ss U V b*F t b := by
  rw [integral_prod _ hF]
  have hEq : (fun t ↦ ∫ p : HistoryMarks ss, F t (realizedHistory m hm t t ss U V p)
      ∂historyMarkLaw ss) =
      fun t ↦ ∑ b : History ss, historyWeight m hm t t ss U V b*F t b :=
    funext fun t ↦ integral_realizedHistory m hm t t ss U V (F t)
  rw [hEq,integral_gaussianReal_eq_integral_smul hv]
  apply integral_congr_ae
  exact ae_of_all _ fun t ↦ by
    change gaussianPDFReal 0 v t*(∑ b : History ss, historyWeight m hm t t ss U V b*F t b) = _
    rw [Finset.mul_sum]
    simp only [mul_assoc]

/-- The conditional derivative bound integrated on the real axis. The
relative score is evaluated under the actual conditional mark law. -/
theorem integral_insertedGaussianHistory_score_le
    (A L m : ℝ) (hm : 0 < m) (K : ℝ≥0) (z : UnitTorus) (M E B : ℝ) (hE : 0 ≤ E)
    (ss : List PhysicalCoupledLocationStage) (U V : ScreeningPotentialSection ℝ)
    (q : ScreeningRadius) (hqδ : 0 < q.delta) {v : ℝ≥0} (hv : v ≠ 0) (x : UnitTorus)
    (P : History ss → ScreeningPotentialSection ℝ) (hP : ∀ b, LipschitzWith K (P b).operator)
    (F : ℝ → History ss → ℝ) (hF₀ : ∀ t b, 0 ≤ F t b) (hF : ∀ t b, F t b ≤ B) :
    let tree := activationHistoryTree A L m hm K z M ss U V
    let w (b : History ss) (t : ℝ) := gaussianPDFReal 0 v t*historyWeight m hm t t ss U V b*
      activationProbability q.delta (screeningEnergy m hm q (P b) t x)
    let I (b : History ss) (t : ℝ) :=
      (physicalActivationScoreEvent m hm q (P b) x).indicator (fun _ ↦ (1 : ℝ)) t
    let C (b : History ss) (t : ℝ) := |t| / (v : ℝ) +
      (physicalActivationScoreConstant q K : ℝ)*(8+32*Real.exp 2) +
      historyRelativeRareCount A L m hm K z M t (ss.map left) U (leftHistory ss b) +
      historyRelativeRareCount A L m hm K z M t (ss.map right) V (rightHistory ss b)
    let G (t : ℝ) (b : History ss) := I b t*C b t*F t b
    let LHS (t : ℝ) := ∑ b : History ss, |deriv (w b) t| * F t b
    let Z (p : ℝ × HistoryMarks ss) := G p.1 (realizedHistory m hm p.1 p.1 ss U V p.2)
    let μ := (gaussianReal 0 v).prod (historyMarkLaw ss)
    (∀ᵐ t : ℝ, tree.HasDerivs t) →
    (∀ᵐ t : ℝ, tree.ScoreBound (fun _ ↦ E) t) →
    (∀ b, Measurable (fun t ↦ F t b)) → Integrable Z μ →
    (∫ t, LHS t) ≤ (∫ p, Z p ∂μ) + (2*(batchHistorySize ss : ℝ)*E)*B := by
  intro tree w I C G LHS Z μ hD hS hFM hZ
  let c := (2*(batchHistorySize ss : ℝ)*E)*B
  let ρ := gaussianPDFReal 0 v
  have h := ae_sum_abs_deriv_insertedGaussianHistory_le A L m hm K z M E B hE ss U V q
    hqδ v x P hP F hF₀ hF hD hS
  have hEq (t : ℝ) : (∑ b : History ss, ρ t*historyWeight m hm t t ss U V b*
      (I b t*C b t)*F t b) + ρ t*(2*(batchHistorySize ss : ℝ)*E)*B =
      (∑ b : History ss, ρ t*historyWeight m hm t t ss U V b*G t b)+ρ t*c := by
    simp only [G,c,mul_assoc]
  have hAE : ∀ᵐ t : ℝ, LHS t ≤
      (∑ b : History ss, ρ t*historyWeight m hm t t ss U V b*G t b)+ρ t*c := by
    filter_upwards [h] with t ht
    rw [← hEq]
    exact ht
  have hZe : Integrable (fun t ↦ ∑ b : History ss, historyWeight m hm t t ss U V b*G t b)
      (gaussianReal 0 v) :=
    hZ.integral_prod_left.congr (ae_of_all _ fun t ↦ integral_realizedHistory m hm t t ss U V (G t))
  rw [gaussianReal_of_var_ne_zero _ hv,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 v)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hZe
  have hZ' : Integrable (fun t ↦ ∑ b : History ss,
      ρ t*historyWeight m hm t t ss U V b*G t b) := by
    simpa only [ρ,toReal_gaussianPDF,smul_eq_mul,Finset.mul_sum,mul_assoc] using hZe
  have hR := hZ'.add ((integrable_gaussianPDFReal 0 v).mul_const c)
  have hLM : Measurable LHS :=
    Finset.measurable_sum _ fun b _ ↦ (measurable_deriv (w b)).abs.mul (hFM b)
  have hL : Integrable LHS := hR.mono' hLM.aestronglyMeasurable (hAE.mono fun t ht ↦ by
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun b _ ↦ mul_nonneg (abs_nonneg _) (hF₀ t b))]
    exact ht)
  have hIntegral := integral_mono_ae hL hR hAE
  change (∫ t, LHS t) ≤ ∫ t, (∑ b : History ss,
    ρ t*historyWeight m hm t t ss U V b*G t b)+ρ t*c at hIntegral
  rw [integral_add hZ' ((integrable_gaussianPDFReal 0 v).mul_const c),
    integral_mul_const,integral_gaussianPDFReal_eq_one _ hv,one_mul] at hIntegral
  rw [← integral_realizedHistory_gaussianMarks_real_density m hm ss U V hv G hZ] at hIntegral
  exact hIntegral

end PhysicalCoupledLocationStage
end FixedMass
