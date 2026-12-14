import FixedMass.PhysicalScreeningHistoryGaussian
import FixedMass.BernoulliDerivativeCost

/-! Conditional history derivative cost in the actual finite screening path. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators NNReal

namespace FixedMass
noncomputable section

def ScreeningLocationStage.activationFunctions (s : ScreeningLocationStage)
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection ℝ) (i : Fin s.count) (t : ℝ) : ℝ :=
  activationProbability s.radius.delta (screeningEnergy m hm s.radius U t (s.centre i))

theorem ScreeningLocationStage.activationFunctions_bounds (s : ScreeningLocationStage)
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection ℝ) (t : ℝ) (i : Fin s.count) :
    0 ≤ s.activationFunctions m hm U i t ∧ s.activationFunctions m hm U i t ≤ 1 :=
  ⟨activationProfile_nonneg _, activationProfile_le_one _⟩

theorem ScreeningLocationStage.activationFunctions_exists_lipschitzWith (s : ScreeningLocationStage)
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection ℝ) {K : ℝ≥0}
    (hU : LipschitzWith K U.operator) (i : Fin s.count) :
    ∃ L : ℝ≥0, LipschitzWith L (s.activationFunctions m hm U i) := by
  obtain ⟨D, hD⟩ := exists_lipschitzWith_actual_activation s.radius.delta
  exact ⟨_, hD.comp (s.screeningEnergy_lipschitzWith m hm U hU i)⟩

theorem ScreeningLocationStage.activationWeight_eq_independentBernoulliWeight (s : ScreeningLocationStage)
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection ℝ) (b : Fin s.count → Bool) :
    (fun t ↦ s.activationWeight m hm U t b) = independentBernoulliWeight (s.activationFunctions m hm U) b := rfl

/-- Sum of activation derivative costs along the actual conditional
distribution of earlier histories. -/
def screeningLocationProbabilityDerivativeCost (m : ℝ) (hm : 0 < m) (t : ℝ) :
    List ScreeningLocationStage → ScreeningPotentialSection ℝ → ℝ
  | [], _ => 0
  | s :: ss, U => (∑ i, |deriv (s.activationFunctions m hm U i) t|) +
      ∑ b : Fin s.count → Bool, s.activationWeight m hm U t b *
        screeningLocationProbabilityDerivativeCost m hm t ss (U.advanceFixedPattern m hm s b)

theorem screeningLocationProbabilityDerivativeCost_nonneg (m : ℝ) (hm : 0 < m) (t : ℝ)
    (ss : List ScreeningLocationStage) (U : ScreeningPotentialSection ℝ) :
    0 ≤ screeningLocationProbabilityDerivativeCost m hm t ss U := by
  induction ss generalizing U with
  | nil => exact le_rfl
  | cons s ss ih =>
    rw [screeningLocationProbabilityDerivativeCost]
    exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.sum_nonneg fun b _ ↦ mul_nonneg (s.activationWeight_nonneg m hm U t b) (ih _))

set_option maxHeartbeats 850000 in
/-- Summing absolute derivatives of the actual history density eliminates
all decisions after the differentiated candidate. -/
theorem ae_sum_abs_deriv_screeningLocationHistoryWeight_le
    (m : ℝ) (hm : 0 < m) (ss : List ScreeningLocationStage) (U : ScreeningPotentialSection ℝ)
    {K : ℝ≥0} (hU : LipschitzWith K U.operator) :
    ∀ᵐ t : ℝ, (∑ b, |deriv (fun s ↦ screeningLocationHistoryWeight m hm s ss U b) t|) ≤
      2 * screeningLocationProbabilityDerivativeCost m hm t ss U := by
  classical
  induction ss generalizing U with
  | nil =>
    exact ae_of_all _ fun t ↦ by simp [screeningLocationHistoryWeight, screeningLocationProbabilityDerivativeCost]
  | cons s ss ih =>
    let p := s.activationFunctions m hm U
    let A (b : Fin s.count → Bool) := U.advanceFixedPattern m hm s b
    let w (b : Fin s.count → Bool) := independentBernoulliWeight p b
    let v (b : Fin s.count → Bool) (a : ScreeningLocationHistory ss) (t : ℝ) :=
      screeningLocationHistoryWeight m hm t ss (A b) a
    have hA (b : Fin s.count → Bool) : LipschitzWith K (A b).operator :=
      U.advanceFixedPattern_operator_lipschitzWith m hm s b hU
    have hTail (b : Fin s.count → Bool) := ih (A b) (hA b)
    have hTailDiff (b : Fin s.count → Bool) (a : ScreeningLocationHistory ss) :
        ∀ᵐ t : ℝ, DifferentiableAt ℝ (v b a) t := by
      obtain ⟨L, h⟩ := screeningLocationHistoryWeight_exists_lipschitzWith m hm ss a (A b) (hA b)
      exact h.ae_differentiableAt_real
    have hPDiff (i : Fin s.count) : ∀ᵐ t : ℝ, DifferentiableAt ℝ (p i) t := by
      obtain ⟨L, h⟩ := s.activationFunctions_exists_lipschitzWith m hm U hU i
      exact h.ae_differentiableAt_real
    filter_upwards [ae_all_iff.mpr hPDiff, ae_all_iff.mpr hTail,
      ae_all_iff.mpr fun b ↦ ae_all_iff.mpr (hTailDiff b)] with t hP hCost hV
    have hr (b : Fin s.count → Bool) : s.activationWeight m hm U t b = w b t := rfl
    have hDeriv (b : Fin s.count → Bool) (a : ScreeningLocationHistory ss) :
        |deriv (fun t ↦ screeningLocationHistoryWeight m hm t (s :: ss) U (b, a)) t| ≤
          |deriv (w b) t| * v b a t + w b t * |deriv (v b a) t| := by
      change |deriv (fun r ↦ w b r * v b a r) t| ≤ _
      rw [((differentiableAt_independentBernoulliWeight p b t hP).hasDerivAt.mul
        (hV b a).hasDerivAt).deriv]
      have hN := screeningLocationHistoryWeight_nonneg m hm t ss (A b) a
      have hB := independentBernoulliWeight_nonneg p b t (s.activationFunctions_bounds m hm U t)
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg hB, abs_of_nonneg hN])
    change (∑ b : (Fin s.count → Bool) × ScreeningLocationHistory ss,
      |deriv (fun t ↦ screeningLocationHistoryWeight m hm t (s :: ss) U b) t|) ≤ _
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ b : Fin s.count → Bool, (|deriv (w b) t| +
          w b t * (2 * screeningLocationProbabilityDerivativeCost m hm t ss (A b))) := by
        refine Finset.sum_le_sum fun b _ ↦ (Finset.sum_le_sum fun a _ ↦ hDeriv b a).trans ?_
        have hSumV : (∑ a, v b a t) = 1 := sum_screeningLocationHistoryWeight m hm t ss (A b)
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hSumV, mul_one]
        exact add_le_add_left (mul_le_mul_of_nonneg_left (hCost b)
          (independentBernoulliWeight_nonneg p b t (s.activationFunctions_bounds m hm U t))) _
      _ ≤ 2 * screeningLocationProbabilityDerivativeCost m hm t (s :: ss) U := by
        rw [Finset.sum_add_distrib, screeningLocationProbabilityDerivativeCost, mul_add]
        apply add_le_add
        · exact sum_abs_deriv_independentBernoulliWeight_le p t hP (s.activationFunctions_bounds m hm U t)
        · rw [Finset.mul_sum]
          exact (Finset.sum_congr rfl fun b _ ↦ by rw [hr]; ring).le

def actualActivationDerivConstant (δ : ℝ) : ℝ :=
  if hδ : 0 < δ then Classical.choose (ae_deriv_activationProbability_comp_lipschitz hδ) else 0

private theorem actualActivationDerivConstant_spec {δ : ℝ} (hδ : 0 < δ) :
    0 ≤ actualActivationDerivConstant δ ∧
    ∀ (e : ℝ → ℝ) {K : ℝ≥0}, LipschitzWith K e →
      ∀ᵐ t : ℝ, |deriv (fun z ↦ activationProbability δ (e z)) t| ≤
        actualActivationDerivConstant δ * (K : ℝ) * if e t < 5 * δ then 1 else 0 := by
  rw [actualActivationDerivConstant, dif_pos hδ]
  exact Classical.choose_spec (ae_deriv_activationProbability_comp_lipschitz hδ)

def ScreeningLocationStage.rareDerivativeCount {Ω : Type*} [MeasurableSpace Ω]
    (s : ScreeningLocationStage) (m : ℝ) (hm : 0 < m) (K : ℝ≥0)
    (ω : Ω) (U : ScreeningPotentialSection Ω) : ℝ :=
  ∑ i : Fin s.count, actualActivationDerivConstant s.radius.delta * (s.radius.radius ^ 2 * (K : ℝ)) *
    if screeningEnergy m hm s.radius U ω (s.centre i) < 5 * s.radius.delta then 1 else 0

def screeningLocationRareDerivativeCost {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (K : ℝ≥0) (ω : Ω) :
    List ScreeningLocationStage → ScreeningPotentialSection Ω → ℝ
  | [], _ => 0
  | s :: ss, U =>
      s.rareDerivativeCount m hm K ω U +
        ∑ b : Fin s.count → Bool, s.activationWeight m hm U ω b *
          screeningLocationRareDerivativeCost m hm K ω ss (U.advanceFixedPattern m hm s b)

def screeningLocationRareDerivativeCountAlong {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (K : ℝ≥0) (ω : Ω) :
    (ss : List ScreeningLocationStage) → ScreeningPotentialSection Ω → ScreeningLocationHistory ss → ℝ
  | [], _, _ => 0
  | s :: ss, U, b => s.rareDerivativeCount m hm K ω U +
      screeningLocationRareDerivativeCountAlong m hm K ω ss (U.advanceFixedPattern m hm s b.1) b.2

theorem sum_screeningLocationRareDerivativeCountAlong {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (K : ℝ≥0) (ω : Ω)
    (ss : List ScreeningLocationStage) (U : ScreeningPotentialSection Ω) :
    (∑ b, screeningLocationHistoryWeight m hm ω ss U b *
      screeningLocationRareDerivativeCountAlong m hm K ω ss U b) =
        screeningLocationRareDerivativeCost m hm K ω ss U := by
  induction ss generalizing U with
  | nil => simp [screeningLocationRareDerivativeCost, screeningLocationRareDerivativeCountAlong]
  | cons s ss ih =>
    change (∑ b : (Fin s.count → Bool) × ScreeningLocationHistory ss,
      screeningLocationHistoryWeight m hm ω (s :: ss) U b *
        screeningLocationRareDerivativeCountAlong m hm K ω (s :: ss) U b) = _
    rw [Fintype.sum_prod_type, screeningLocationRareDerivativeCost]
    simp only [screeningLocationHistoryWeight, screeningLocationRareDerivativeCountAlong,
      mul_assoc, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    simp only [Finset.sum_mul, sum_screeningLocationHistoryWeight, mul_one, one_mul, ih]
    have hStage : (∑ b : Fin s.count → Bool, s.activationWeight m hm U ω b) = 1 :=
      sum_independentBernoulliWeight (fun i _ ↦
        activationProbability s.radius.delta (screeningEnergy m hm s.radius U ω (s.centre i))) 0
    rw [← Finset.sum_mul, hStage, one_mul]

/-- The conditional derivative cost is the expectation of the sum of
actual rare candidate counts along the realized marked screening path. -/
theorem integral_realizedScreeningLocationRareDerivativeCountAlong {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (K : ℝ≥0) (ω : Ω)
    (ss : List ScreeningLocationStage) (U : ScreeningPotentialSection Ω) :
    (∫ u, screeningLocationRareDerivativeCountAlong m hm K ω ss U
      (realizedScreeningLocationHistory m hm ω ss U u) ∂screeningLocationMarksMeasure ss) =
        screeningLocationRareDerivativeCost m hm K ω ss U := by
  rw [integral_realizedScreeningLocationHistory, sum_screeningLocationRareDerivativeCountAlong]

/-- Replace the conditional history derivative cost by weighted counts
of actual rare candidate activation events before each stage. -/
theorem ae_screeningLocationProbabilityDerivativeCost_le_rareCost
    (m : ℝ) (hm : 0 < m) (ss : List ScreeningLocationStage) (U : ScreeningPotentialSection ℝ)
    {K : ℝ≥0} (hU : LipschitzWith K U.operator) (hδ : ∀ s ∈ ss, 0 < s.radius.delta) :
    ∀ᵐ t : ℝ, screeningLocationProbabilityDerivativeCost m hm t ss U ≤
      screeningLocationRareDerivativeCost m hm K t ss U := by
  induction ss generalizing U with
  | nil => exact ae_of_all _ fun _ ↦ le_rfl
  | cons s ss ih =>
    have hδs := hδ s List.mem_cons_self
    have hStage (i : Fin s.count) := (actualActivationDerivConstant_spec hδs).2
      (fun t ↦ screeningEnergy m hm s.radius U t (s.centre i)) (s.screeningEnergy_lipschitzWith m hm U hU i)
    have hTail (b : Fin s.count → Bool) := ih (U.advanceFixedPattern m hm s b)
      (U.advanceFixedPattern_operator_lipschitzWith m hm s b hU) (fun u hu ↦ hδ u (List.mem_cons_of_mem _ hu))
    filter_upwards [ae_all_iff.mpr hStage, ae_all_iff.mpr hTail] with t hs ht
    rw [screeningLocationProbabilityDerivativeCost, screeningLocationRareDerivativeCost]
    exact add_le_add (Finset.sum_le_sum fun i _ ↦ hs i)
      (Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (ht b) (s.activationWeight_nonneg m hm U t b))

/-- The derivative term in the real Gaussian integration-by-parts
identity is bounded by the conditional rare-candidate cost. -/
theorem ae_abs_sum_screeningLocationHistoryDeriv_mul_le_rareCost
    (m : ℝ) (hm : 0 < m) (ss : List ScreeningLocationStage) (U : ScreeningPotentialSection ℝ)
    {K : ℝ≥0} (hU : LipschitzWith K U.operator) (hδ : ∀ s ∈ ss, 0 < s.radius.delta)
    (F : ScreeningLocationHistory ss → ℝ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ᵐ t : ℝ, ∀ b, screeningLocationHistoryWeight m hm t ss U b ≠ 0 → |F b t| ≤ B) :
    ∀ᵐ t : ℝ, |∑ b, deriv (fun s ↦ screeningLocationHistoryWeight m hm s ss U b) t * F b t| ≤
      2 * B * screeningLocationRareDerivativeCost m hm K t ss U := by
  filter_upwards [hF, ae_sum_abs_deriv_screeningLocationHistoryWeight_le m hm ss U hU,
    ae_screeningLocationProbabilityDerivativeCost_le_rareCost m hm ss U hU hδ] with t hFt hDt hRt
  have hsum : |∑ b, deriv (fun s ↦ screeningLocationHistoryWeight m hm s ss U b) t * F b t| ≤
      ∑ b, |deriv (fun s ↦ screeningLocationHistoryWeight m hm s ss U b) t * F b t| := by
    simpa only [Real.norm_eq_abs] using
      (norm_sum_le Finset.univ (fun b ↦ deriv (fun s ↦ screeningLocationHistoryWeight m hm s ss U b) t * F b t))
  have h : |∑ b, deriv (fun s ↦ screeningLocationHistoryWeight m hm s ss U b) t * F b t| ≤
      ∑ b, |deriv (fun s ↦ screeningLocationHistoryWeight m hm s ss U b) t| * B :=
    hsum.trans (Finset.sum_le_sum fun b _ ↦ by
      by_cases hw : screeningLocationHistoryWeight m hm t ss U b = 0
      · have hz : deriv (fun s ↦ screeningLocationHistoryWeight m hm s ss U b) t = 0 := by
          by_cases hD : DifferentiableAt ℝ (fun s ↦ screeningLocationHistoryWeight m hm s ss U b) t
          · have hMin : IsLocalMin (fun s ↦ screeningLocationHistoryWeight m hm s ss U b) t :=
              Eventually.of_forall fun s ↦ by
                change screeningLocationHistoryWeight m hm t ss U b ≤ screeningLocationHistoryWeight m hm s ss U b
                rw [hw]
                exact screeningLocationHistoryWeight_nonneg m hm s ss U b
            exact hMin.hasDerivAt_eq_zero hD.hasDerivAt
          · exact deriv_zero_of_not_differentiableAt hD
        simp only [hz, zero_mul, abs_zero, le_refl]
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hFt b hw) (abs_nonneg _))
  rw [← Finset.sum_mul] at h
  exact h.trans ((mul_le_mul_of_nonneg_right (hDt.trans (mul_le_mul_of_nonneg_left hRt (by norm_num))) hB).trans_eq (by ring))

theorem measurable_screeningLocationRareDerivativeCost (m : ℝ) (hm : 0 < m) (K : ℝ≥0)
    (ss : List ScreeningLocationStage) (U : ScreeningPotentialSection ℝ) (hU : LipschitzWith K U.operator) :
    Measurable (fun t ↦ screeningLocationRareDerivativeCost m hm K t ss U) := by
  induction ss generalizing U with
  | nil => exact measurable_const
  | cons s ss ih =>
    apply Measurable.add
    · apply Finset.measurable_sum
      intro i _
      have h := (s.screeningEnergy_lipschitzWith m hm U hU i).continuous.measurable
      exact measurable_const.mul (Measurable.ite (measurableSet_lt h measurable_const) measurable_const measurable_const)
    · apply Finset.measurable_sum
      intro b _
      obtain ⟨L, h⟩ := screeningLocationHistoryWeight_exists_lipschitzWith m hm [s] (b, ()) U hU
      have hW : LipschitzWith L (fun t ↦ s.activationWeight m hm U t b) := by
        simpa [screeningLocationHistoryWeight] using h
      exact hW.continuous.measurable.mul (ih _ (U.advanceFixedPattern_operator_lipschitzWith m hm s b hU))

/-- The integrated conditional score error is controlled by expected rare
counts. The effective observation needs a bound only on positive-weight
histories because the history derivative vanishes on the zero set. -/
theorem abs_gaussianReal_integral_screeningLocationHistory_score_le
    (m : ℝ) (hm : 0 < m) (ss : List ScreeningLocationStage) (U : ScreeningPotentialSection ℝ)
    {K : ℝ≥0} (hU : LipschitzWith K U.operator) (hδ : ∀ s ∈ ss, 0 < s.radius.delta)
    (F : ScreeningLocationHistory ss → ℝ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ᵐ t : ℝ, ∀ b, screeningLocationHistoryWeight m hm t ss U b ≠ 0 → |F b t| ≤ B)
    (hFM : ∀ b, Measurable (F b)) :
    |∫ t, ∑ b, deriv (fun s ↦ screeningLocationHistoryWeight m hm s ss U b) t * F b t ∂gaussianReal 0 1| ≤
      2 * B * ∫ t, screeningLocationRareDerivativeCost m hm K t ss U ∂gaussianReal 0 1 := by
  let R (t : ℝ) := screeningLocationRareDerivativeCost m hm K t ss U
  let S (t : ℝ) := ∑ b, deriv (fun s ↦ screeningLocationHistoryWeight m hm s ss U b) t * F b t
  let μ := gaussianReal 0 1
  have hRM : Measurable R := measurable_screeningLocationRareDerivativeCost m hm K ss U hU
  have hSM : Measurable S := Finset.measurable_sum _ fun b _ ↦ (measurable_deriv _).mul (hFM b)
  have hBound (ts : List ScreeningLocationStage) (V : ScreeningPotentialSection ℝ)
      (hδ' : ∀ s ∈ ts, 0 < s.radius.delta) :
      ∃ D ≥ 0, ∀ t, 0 ≤ screeningLocationRareDerivativeCost m hm K t ts V ∧
        |screeningLocationRareDerivativeCost m hm K t ts V| ≤ D := by
    induction ts generalizing V with
    | nil => exact ⟨0, le_rfl, fun _ ↦ by simp [screeningLocationRareDerivativeCost]⟩
    | cons s ts ih =>
      let a := actualActivationDerivConstant s.radius.delta * (s.radius.radius ^ 2 * (K : ℝ))
      have ha : 0 ≤ a := mul_nonneg (actualActivationDerivConstant_spec (hδ' s List.mem_cons_self)).1 (by positivity)
      let A (b : Fin s.count → Bool) := V.advanceFixedPattern m hm s b
      choose D hD hBound using fun b : Fin s.count → Bool ↦ ih (A b) (fun u hu ↦ hδ' u (List.mem_cons_of_mem _ hu))
      refine ⟨s.count * a + ∑ b, D b, add_nonneg (by positivity) (Finset.sum_nonneg fun b _ ↦ hD b), fun t ↦ ?_⟩
      have hStage (i : Fin s.count) : 0 ≤ a * (if screeningEnergy m hm s.radius V t (s.centre i) <
          5 * s.radius.delta then 1 else 0) ∧
          a * (if screeningEnergy m hm s.radius V t (s.centre i) < 5 * s.radius.delta then 1 else 0) ≤ a := by
        split <;> simp [ha]
      have hWt (b : Fin s.count → Bool) : s.activationWeight m hm V t b ≤ 1 := by
        have h := screeningLocationHistoryWeight_le_one m hm t [s] V (b, ())
        simpa only [screeningLocationHistoryWeight, mul_one] using h
      rw [screeningLocationRareDerivativeCost]
      have hp : 0 ≤ s.rareDerivativeCount m hm K t V +
          ∑ b : Fin s.count → Bool, s.activationWeight m hm V t b *
            screeningLocationRareDerivativeCost m hm K t ts (A b) :=
        add_nonneg (Finset.sum_nonneg fun i _ ↦ (hStage i).1)
          (Finset.sum_nonneg fun b _ ↦ mul_nonneg (s.activationWeight_nonneg m hm V t b) (hBound b t).1)
      refine ⟨hp, ?_⟩
      rw [abs_of_nonneg hp]
      apply add_le_add
      · calc
          _ ≤ ∑ _ : Fin s.count, a := Finset.sum_le_sum fun i _ ↦ (hStage i).2
          _ = _ := by simp [nsmul_eq_mul]
      · exact Finset.sum_le_sum fun b _ ↦ (mul_le_mul (hWt b)
          (le_abs_self _ |>.trans (hBound b t).2) (hBound b t).1 zero_le_one).trans_eq (one_mul _)
  obtain ⟨D, _, hD⟩ := hBound ss U hδ
  have hRI : Integrable R μ := (integrable_const D).mono' hRM.aestronglyMeasurable (ae_of_all _ fun t ↦ by
    rw [Real.norm_eq_abs]
    exact (hD t).2)
  have hAe := (gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le
    (ae_abs_sum_screeningLocationHistoryDeriv_mul_le_rareCost m hm ss U hU hδ F hB hF)
  have hAe' : ∀ᵐ t ∂μ, ‖S t‖ ≤ (2 * B) * R t := by simpa only [S, R, Real.norm_eq_abs] using hAe
  have hSI : Integrable S μ := (hRI.const_mul (2 * B)).mono' hSM.aestronglyMeasurable hAe'
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  exact (norm_integral_le_integral_norm S).trans (integral_mono_ae hSI.norm (hRI.const_mul _) hAe')

end
end FixedMass
