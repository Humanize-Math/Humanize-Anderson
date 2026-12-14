import FixedMass.PhysicalLocalizedActivationScore
import FixedMass.GaussianContourBound

/-! Real Gaussian and inserted-candidate weights for a finite conditional
history before performing the local contour shift. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace NNReal

noncomputable section
namespace FixedMass

local instance physicalInsertedGaussianScore_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem abs_physicalActivationDecision_deriv_le_indicator
    (A L m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection ℝ)
    {K : ℝ≥0} (hδ : 0 < q.delta) (hU : LipschitzWith K U.operator) (y : UnitTorus) (t : ℝ) :
    |(physicalActivationDecision A L m hm q U K y).probabilityDeriv t| ≤
      (physicalActivationScoreConstant q K : ℝ)*(8+32*Real.exp 2)*
        (physicalActivationScoreEvent m hm q U y).indicator (fun _ ↦ (1 : ℝ)) t := by
  have hD (ht : physicalActivationScoreRayleigh m hm q U y t < 1) :
      t ∈ physicalActivationScoreEvent m hm q U y := by
    change (screeningEnergy m hm q U t y-4*q.delta)/q.delta < 1 at ht
    have h := (div_lt_iff₀ hδ).mp ht
    change screeningEnergy m hm q U t y < 5*q.delta
    linarith only [h]
  exact ActivationDecision.abs_ofRayleigh_probabilityDeriv_le_indicator
    (physicalActivationScoreConstant q K) (physicalActivationScoreRayleigh m hm q U y)
    (physicalActivationScoreEvent m hm q U y)
    (lipschitzWith_physicalActivationScoreRayleigh m hm q U hδ hU y) t
    (fun ht ↦ hD ht.2)

set_option maxHeartbeats 850000 in
/-- In the score of the Gaussian-weighted history, the extra activation
factor and its derivative retain the inserted-point rare indicator. -/
theorem sum_abs_physical_insertedHistoryWeightDeriv_mul_le
    {n : ℕ} (tree : ActivationDecisionTree n) (v : ℝ≥0)
    (A L m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (hδ : 0 < q.delta)
    (U : ActivationDecisionTree.History n → ScreeningPotentialSection ℝ)
    (K : ℝ≥0) (hU : ∀ b, LipschitzWith K (U b).operator)
    (x : UnitTorus) (t E M : ℝ) (hE : 0 ≤ E)
    (hTree : tree.ScoreBound (fun _ ↦ E) t)
    (F : ActivationDecisionTree.History n → ℝ) (hF₀ : ∀ b, 0 ≤ F b) (hF : ∀ b, F b ≤ M) :
    let d (b : ActivationDecisionTree.History n) := physicalActivationDecision A L m hm q (U b) K x
    let I (b : ActivationDecisionTree.History n) :=
      (physicalActivationScoreEvent m hm q (U b) x).indicator (fun _ ↦ (1 : ℝ)) t
    let ρ := gaussianPDFReal 0 v
    let B := |t|/(v : ℝ)
    let Q := (physicalActivationScoreConstant q K : ℝ)*(8+32*Real.exp 2)
    (∑ b : ActivationDecisionTree.History n,
      |tree.insertedWeightDeriv ρ (deriv ρ) (fun b ↦ (d b).probability)
        (fun b ↦ (d b).probabilityDeriv) t b| * F b) ≤
      (∑ b : ActivationDecisionTree.History n, ρ t*tree.weight t b*
        (I b*(B+Q+tree.score t b))*F b) + ρ t*(2*(n : ℝ)*E)*M := by
  intro d I ρ B Q
  have hρ' : |deriv ρ t| ≤ ρ t*B := (abs_deriv_centeredGaussianPDFReal v t).le
  have hB : 0 ≤ B := div_nonneg (abs_nonneg _) v.coe_nonneg
  have hq₀ (b : ActivationDecisionTree.History n) : 0 ≤ (d b).probability t := activationProfile_nonneg _
  have hq₁ (b : ActivationDecisionTree.History n) : (d b).probability t ≤ 1 := activationProfile_le_one _
  have hqI (b : ActivationDecisionTree.History n) : (d b).probability t ≤ I b :=
    physicalActivationDecision_probability_le_rare A L m hm q (U b) K hδ x t
  have hq' (b : ActivationDecisionTree.History n) : |(d b).probabilityDeriv t| ≤ Q*I b :=
    abs_physicalActivationDecision_deriv_le_indicator A L m hm q (U b) hδ (hU b) x t
  have h := tree.sum_abs_insertedWeightDeriv_mul_le ρ (deriv ρ) (fun b ↦ (d b).probability)
    (fun b ↦ (d b).probabilityDeriv) (fun _ ↦ E) t B Q M hTree (fun _ ↦ hE)
    (gaussianPDFReal_nonneg _ _ _) hρ' hB I F hF₀ hF hq₀ hq₁ hqI hq'
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_assoc] using h

theorem ae_hasDerivAt_physical_insertedHistoryWeight
    {n : ℕ} (tree : ActivationDecisionTree n) (v : ℝ≥0)
    (A L m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (hδ : 0 < q.delta)
    (U : ActivationDecisionTree.History n → ScreeningPotentialSection ℝ)
    (K : ℝ≥0) (hU : ∀ b, LipschitzWith K (U b).operator)
    (x : UnitTorus) (hTree : ∀ᵐ t : ℝ, tree.HasDerivs t) :
    let d (b : ActivationDecisionTree.History n) := physicalActivationDecision A L m hm q (U b) K x
    let ρ := gaussianPDFReal 0 v
    ∀ᵐ t : ℝ, ∀ b : ActivationDecisionTree.History n,
      HasDerivAt (fun x ↦ tree.insertedWeight ρ (fun b ↦ (d b).probability) x b)
        (tree.insertedWeightDeriv ρ (deriv ρ) (fun b ↦ (d b).probability)
          (fun b ↦ (d b).probabilityDeriv) t b) t := by
  intro d ρ
  have hD (b : ActivationDecisionTree.History n) :
      ∀ᵐ t : ℝ, HasDerivAt (d b).probability ((d b).probabilityDeriv t) t :=
    ae_hasDerivAt_physicalActivationDecision A L m hm q (U b) hδ (hU b) x
  filter_upwards [hTree,ae_all_iff.mpr hD] with t ht ht'
  intro b
  exact tree.hasDerivAt_insertedWeight ρ (deriv ρ) (fun b ↦ (d b).probability)
    (fun b ↦ (d b).probabilityDeriv) t b ht (hasDerivAt_centeredGaussianPDFReal v t).differentiableAt.hasDerivAt
    (ht' b)

end FixedMass
