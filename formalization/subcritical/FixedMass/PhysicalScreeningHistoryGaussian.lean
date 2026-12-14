import FixedMass.PhysicalScreeningHistory
import FixedMass.QuadraticTightnessTerminalResponse
import FixedMass.ScreenedInverse

/-! Freeze the physical activation history before differentiating the
constant Gaussian coordinate. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ComplexConjugate InnerProductSpace NNReal

namespace FixedMass
noncomputable section

local instance physicalScreeningHistoryGaussian_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The actual clipped initial potential conditional on the orthogonal
Gaussian remainder, as a function of its constant coordinate. -/
def constantGaussianScreeningInitial {B : ℝ} (hB : 0 ≤ B)
    (strength ε counterterm : ℝ) (noise : C(UnitTorus, ℂ)) : ScreeningPotentialSection ℝ :=
  clampedScreeningInitial hB strength ε counterterm
    (fun t ↦ noise + (t : ℂ) • (1 : C(UnitTorus, ℂ)))
    ((continuous_const.add (Complex.continuous_ofReal.smul continuous_const)).measurable)

private theorem constantGaussianScreeningInitial_operator_eq {B : ℝ} (hB : 0 ≤ B)
    (strength ε counterterm : ℝ) (noise : C(UnitTorus, ℂ)) (t : ℝ) :
    (constantGaussianScreeningInitial hB strength ε counterterm noise).operator t =
      torusMultiplication (constantGaussianClampedPotential B strength ε noise t) -
        torusMultiplication (ContinuousMap.const UnitTorus (counterterm : ℂ)) := by
  let c := ContinuousMap.const UnitTorus (counterterm : ℂ)
  unfold constantGaussianScreeningInitial
  rw [clampedScreeningInitial_operator_eq, initialEffectivePotential]
  have hConst : (t : ℂ) • (1 : C(UnitTorus, ℂ)) = ContinuousMap.const UnitTorus (t : ℂ) := by
    ext z
    simp
  rw [hConst]
  change torusMultiplication (constantGaussianClampedPotential B strength ε noise t - c) = _
  rw [← torusMultiplicationCLM_apply, map_sub, torusMultiplicationCLM_apply, torusMultiplicationCLM_apply]

def constantGaussianHistoryCorrection (m : ℝ) (hm : 0 < m) (counterterm : ℝ)
    (ss : List ScreeningLocationStage) (b : ScreeningLocationHistory ss) : UnitTorusOperator :=
  screeningLocationHistoryCorrection m hm ss b - torusMultiplication (ContinuousMap.const UnitTorus (counterterm : ℂ))

theorem constantGaussianHistoryCorrection_inner_symmetric (m : ℝ) (hm : 0 < m)
    (counterterm : ℝ) (ss : List ScreeningLocationStage) (b : ScreeningLocationHistory ss) (f k : UnitTorusL2) :
    ⟪constantGaussianHistoryCorrection m hm counterterm ss b f, k⟫_ℂ =
      ⟪f, constantGaussianHistoryCorrection m hm counterterm ss b k⟫_ℂ := by
  have hC (z : UnitTorus) : conj (ContinuousMap.const UnitTorus (counterterm : ℂ) z) =
      ContinuousMap.const UnitTorus (counterterm : ℂ) z := Complex.conj_ofReal counterterm
  simp only [constantGaussianHistoryCorrection, ContinuousLinearMap.sub_apply,
    inner_sub_left, inner_sub_right, screeningLocationHistoryCorrection_inner_symmetric m hm ss b f k,
    torusMultiplication_symmetric _ hC]

/-- The actual fixed-history perturbation has the clipped affine Gaussian
dependence and an exactly constant remainder. -/
theorem constantGaussianHistory_operator_eq_clamped_add
    (m : ℝ) (hm : 0 < m) {B : ℝ} (hB : 0 ≤ B) (strength ε counterterm : ℝ)
    (noise : C(UnitTorus, ℂ)) (ss : List ScreeningLocationStage) (b : ScreeningLocationHistory ss) (t : ℝ) :
    (physicalScreeningPath m hm (constantGaussianScreeningInitial hB strength ε counterterm noise)
      (screeningLocationHistorySteps ss b)).operator t =
      torusMultiplication (constantGaussianClampedPotential B strength ε noise t) +
        constantGaussianHistoryCorrection m hm counterterm ss b := by
  rw [screeningLocationHistorySteps_operator_eq_add, constantGaussianScreeningInitial_operator_eq,
    constantGaussianHistoryCorrection]
  abel

/-- The literal fixed-decision response of the screened effective
potential under a Gaussian constant shift. -/
theorem ae_constantGaussianHistory_effectivePotential_derivative
    {m τ B strength ε : ℝ} (hm : 0 < m) (hτ : 0 < τ) (hB : 0 ≤ B)
    (hg : coupling strength ε ≠ 0) (counterterm : ℝ) (noise : C(UnitTorus, ℂ))
    (ss : List ScreeningLocationStage) (b : ScreeningLocationHistory ss) (f : UnitTorusL2) :
    let K := cutoffGreen m τ hm hτ
    let U := physicalScreeningPath m hm (constantGaussianScreeningInitial hB strength ε counterterm noise)
      (screeningLocationHistorySteps ss b)
    ∀ᵐ s : ℝ, IsUnit (1 - U.operator s * K) →
      let v := (1 + K * effectivePotential K (U.operator s) : UnitTorusOperator) f
      HasDerivAt (fun t ↦ (⟪f, effectivePotential K (U.operator t) f⟫_ℂ).re)
        (∫ x, (if |coupling strength ε * ((noise x).re + s)| < B / ε ^ 2
          then coupling strength ε else 0) * ‖v x‖ ^ 2) s := by
  intro K U
  have h := ae_constantGaussian_effectivePotential_quadratic_derivative hm hτ hB hg noise
    (constantGaussianHistoryCorrection m hm counterterm ss b)
    (constantGaussianHistoryCorrection_inner_symmetric m hm counterterm ss b) f
  have hU (t : ℝ) : U.operator t = _ :=
    constantGaussianHistory_operator_eq_clamped_add m hm hB strength ε counterterm noise ss b t
  simpa only [hU] using h

theorem exists_lipschitzWith_actual_activation (δ : ℝ) :
    ∃ C : ℝ≥0, LipschitzWith C (activationProbability δ) := by
  have hD : Differentiable ℝ activationProfile :=
    (activationProfile_contDiff (n := 1)).differentiable (by simp)
  have hC : Continuous (deriv activationProfile) :=
    (activationProfile_contDiff (n := 1)).continuous_deriv (by simp)
  obtain ⟨B, hB⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn hC.continuousOn
  let C : ℝ≥0 := ⟨max 0 B, le_max_left _ _⟩
  have hLip : LipschitzWith C activationProfile := by
    apply lipschitzWith_of_nnnorm_deriv_le hD
    intro x
    change ‖deriv activationProfile x‖ ≤ max 0 B
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · exact (hB x ⟨hx.1.le, hx.2.le⟩).trans (le_max_right _ _)
    · simp [activationProfile_deriv_zero_of_not_mem hx, le_max_left]
  let D : ℝ≥0 := ⟨|δ⁻¹|, abs_nonneg _⟩
  have hScale : LipschitzWith D (fun e : ℝ ↦ (e - 4 * δ) / δ) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq, show (x - 4 * δ) / δ - (y - 4 * δ) / δ = δ⁻¹ * (x - y) by ring]
    exact (abs_mul _ _).le
  exact ⟨C * D, hLip.comp hScale⟩

private theorem lipschitzWith_mul_unit {f g : ℝ → ℝ} {K L : ℝ≥0}
    (hf : LipschitzWith K f) (hg : LipschitzWith L g)
    (hfI : ∀ t, 0 ≤ f t ∧ f t ≤ 1) (hgI : ∀ t, 0 ≤ g t ∧ g t ≤ 1) :
    LipschitzWith (K + L) (fun t ↦ f t * g t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, show f x * g x - f y * g y = (f x - f y) * g x + f y * (g x - g y) by ring]
  calc
    _ ≤ |f x - f y| * |g x| + |f y| * |g x - g y| := by
      simpa only [abs_mul] using abs_add_le ((f x - f y) * g x) (f y * (g x - g y))
    _ ≤ |f x - f y| * 1 + 1 * |g x - g y| := by
      rw [abs_of_nonneg (hgI x).1, abs_of_nonneg (hfI y).1]
      exact add_le_add (mul_le_mul_of_nonneg_left (hgI x).2 (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (hfI y).2 (abs_nonneg _))
    _ ≤ (K + L : ℝ≥0) * dist x y := by
      rw [mul_one, one_mul, NNReal.coe_add, add_mul, ← Real.dist_eq, ← Real.dist_eq]
      exact add_le_add (hf.dist_le_mul x y) (hg.dist_le_mul x y)

private theorem exists_lipschitzWith_finset_prod_unit {I : Type*} (s : Finset I) (f : I → ℝ → ℝ)
    (hL : ∀ i ∈ s, ∃ K : ℝ≥0, LipschitzWith K (f i))
    (hI : ∀ i ∈ s, ∀ t, 0 ≤ f i t ∧ f i t ≤ 1) :
    ∃ K : ℝ≥0, LipschitzWith K (fun t ↦ ∏ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simpa only [Finset.prod_empty] using (LipschitzWith.const (1 : ℝ))⟩
  | @insert i s hi ih =>
    obtain ⟨K, hK⟩ := hL i (Finset.mem_insert_self _ _)
    obtain ⟨L, hD⟩ := ih (fun j hj ↦ hL j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hI j (Finset.mem_insert_of_mem hj))
    have hProd (t : ℝ) : 0 ≤ ∏ j ∈ s, f j t ∧ (∏ j ∈ s, f j t) ≤ 1 :=
      ⟨Finset.prod_nonneg (fun j hj ↦ (hI j (Finset.mem_insert_of_mem hj) t).1),
        Finset.prod_le_one (fun j hj ↦ (hI j (Finset.mem_insert_of_mem hj) t).1)
          (fun j hj ↦ (hI j (Finset.mem_insert_of_mem hj) t).2)⟩
    exact ⟨K + L, by simpa only [Finset.prod_insert hi] using
      lipschitzWith_mul_unit hK hD (hI i (Finset.mem_insert_self _ _)) hProd⟩

theorem ScreeningLocationStage.activationWeight_le_one (s : ScreeningLocationStage)
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection ℝ) (t : ℝ) (b : Fin s.count → Bool) :
    s.activationWeight m hm U t b ≤ 1 := by
  unfold ScreeningLocationStage.activationWeight
  apply Finset.prod_le_one
  · intro i _
    cases h : b i
    · exact sub_nonneg.mpr (activationProfile_le_one _)
    · exact activationProfile_nonneg _
  · intro i _
    cases h : b i
    · exact sub_le_self _ (activationProfile_nonneg _)
    · exact activationProfile_le_one _

theorem ScreeningLocationStage.screeningEnergy_lipschitzWith (s : ScreeningLocationStage)
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection ℝ) {K : ℝ≥0}
    (hU : LipschitzWith K U.operator) (i : Fin s.count) :
    LipschitzWith (⟨s.radius.radius ^ 2, sq_nonneg _⟩ * K)
      (fun t ↦ screeningEnergy m hm s.radius U t (s.centre i)) := by
  let G := Metric.closedBall (s.centre i) (s.radius.width / 2)
  let τ := s.radius.radius ^ 2
  have hτ : 0 < τ := pow_pos s.radius.radius_pos 2
  by_cases h : Nonempty (unitTorusRayleighTest G)
  · letI := h
    apply LipschitzWith.of_dist_le_mul
    intro t u
    rw [Real.dist_eq, NNReal.coe_mul, NNReal.coe_mk, mul_assoc]
    exact (abs_unitTorusLocalEnergy_sub_le hm hτ (U.operator t) (U.operator u) G).trans
      (mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hU.dist_le_mul t u) hτ.le)
  · letI : IsEmpty (unitTorusRayleighTest G) := not_nonempty_iff.mp h
    simpa only [screeningEnergy, unitTorusLocalEnergy, iInf, range_eq_empty] using
      ((LipschitzWith.const (sInf (∅ : Set ℝ))).weaken (zero_le _) :
        LipschitzWith (⟨τ, hτ.le⟩ * K) (fun _ : ℝ ↦ sInf (∅ : Set ℝ)))

private theorem ScreeningLocationStage.activationWeight_exists_lipschitzWith (s : ScreeningLocationStage)
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection ℝ) {K : ℝ≥0}
    (hU : LipschitzWith K U.operator) (b : Fin s.count → Bool) :
    ∃ L : ℝ≥0, LipschitzWith L (fun t ↦ s.activationWeight m hm U t b) := by
  let e (i : Fin s.count) (t : ℝ) := screeningEnergy m hm s.radius U t (s.centre i)
  let p (i : Fin s.count) := activationProbability s.radius.delta ∘ e i
  let f (i : Fin s.count) (t : ℝ) := if b i then p i t else 1 - p i t
  obtain ⟨D, hD⟩ := exists_lipschitzWith_actual_activation s.radius.delta
  let L := D * (⟨s.radius.radius ^ 2, sq_nonneg _⟩ * K : ℝ≥0)
  have hL (i : Fin s.count) : LipschitzWith L (f i) := by
    have hP : LipschitzWith L (p i) := hD.comp (s.screeningEnergy_lipschitzWith m hm U hU i)
    cases h : b i
    · apply LipschitzWith.of_dist_le_mul
      intro t u
      simp only [f, h, Bool.false_eq_true, if_false, Real.dist_eq,
        show 1 - p i t - (1 - p i u) = p i u - p i t by ring, abs_sub_comm (p i u) (p i t)]
      exact hP.dist_le_mul t u
    · simpa only [f, h, if_true] using hP
  have hI (i : Fin s.count) (t : ℝ) : 0 ≤ f i t ∧ f i t ≤ 1 := by
    cases h : b i
    · simp only [f, h, Bool.false_eq_true, if_false]
      exact ⟨sub_nonneg.mpr (activationProfile_le_one _), sub_le_self _ (activationProfile_nonneg _)⟩
    · simp only [f, h, if_true]
      exact ⟨activationProfile_nonneg _, activationProfile_le_one _⟩
  exact exists_lipschitzWith_finset_prod_unit Finset.univ f (fun i _ ↦ ⟨L, hL i⟩) (fun i _ ↦ hI i)

theorem ScreeningPotentialSection.advanceFixedPattern_operator_lipschitzWith
    (U : ScreeningPotentialSection ℝ) (m : ℝ) (hm : 0 < m) (s : ScreeningLocationStage)
    (b : Fin s.count → Bool) {K : ℝ≥0} (hU : LipschitzWith K U.operator) :
    LipschitzWith K (U.advanceFixedPattern m hm s b).operator := by
  have h (t : ℝ) : (U.advanceFixedPattern m hm s b).operator t =
      U.operator t + screeningLocationHistoryCorrection m hm [s] (b, ()) :=
    screeningLocationHistorySteps_operator_eq_add m hm [s] (b, ()) U t
  apply LipschitzWith.of_dist_le_mul
  intro t u
  simpa only [h, dist_add_right] using hU.dist_le_mul t u

theorem screeningLocationHistoryWeight_exists_lipschitzWith
    (m : ℝ) (hm : 0 < m) (ss : List ScreeningLocationStage) (b : ScreeningLocationHistory ss)
    (U : ScreeningPotentialSection ℝ) {K : ℝ≥0} (hU : LipschitzWith K U.operator) :
    ∃ L : ℝ≥0, LipschitzWith L (fun t ↦ screeningLocationHistoryWeight m hm t ss U b) := by
  induction ss generalizing U with
  | nil => exact ⟨0, LipschitzWith.const _⟩
  | cons s ss ih =>
    let U' := U.advanceFixedPattern m hm s b.1
    have hLipU' : LipschitzWith K U'.operator := U.advanceFixedPattern_operator_lipschitzWith m hm s b.1 hU
    obtain ⟨L₁, hL₁⟩ := s.activationWeight_exists_lipschitzWith m hm U hU b.1
    obtain ⟨L₂, hL₂⟩ := ih b.2 U' hLipU'
    exact ⟨L₁ + L₂, lipschitzWith_mul_unit hL₁ hL₂
      (fun t ↦ ⟨s.activationWeight_nonneg m hm U t b.1, s.activationWeight_le_one m hm U t b.1⟩)
      (fun t ↦ ⟨screeningLocationHistoryWeight_nonneg m hm t ss U' b.2,
        screeningLocationHistoryWeight_le_one m hm t ss U' b.2⟩)⟩

theorem constantGaussianScreeningInitial_operator_lipschitzWith
    {B : ℝ} (hB : 0 ≤ B) (strength ε counterterm : ℝ) (noise : C(UnitTorus, ℂ)) :
    LipschitzWith ⟨|coupling strength ε|, abs_nonneg _⟩
      (constantGaussianScreeningInitial hB strength ε counterterm noise).operator := by
  apply LipschitzWith.of_dist_le_mul
  intro t s
  rw [constantGaussianScreeningInitial_operator_eq, constantGaussianScreeningInitial_operator_eq, dist_sub_right,
    dist_eq_norm]
  change ‖torusMultiplicationCLM (constantGaussianClampedPotential B strength ε noise t) -
    torusMultiplicationCLM (constantGaussianClampedPotential B strength ε noise s)‖ ≤ _
  rw [← map_sub, torusMultiplicationCLM_apply]
  exact (torusMultiplication_norm_le _).trans
    (by simpa only [dist_eq_norm] using
      (lipschitzWith_constantGaussianClampedPotential B strength ε noise).dist_le_mul t s)

private theorem inverse_screenedFactor_norm_le_of_positive_gap {m τ c : ℝ}
    (hm : 0 < m) (hτ : 0 < τ) (hc : 0 < c) (A : UnitTorusOperator)
    (hSym : ∀ f k, ⟪A f, k⟫_ℂ = ⟪f, A k⟫_ℂ)
    (hGap : ∀ f : UnitTorusDomain, c * ‖(f : UnitTorusL2)‖ ^ 2 ≤
      (⟪(f : UnitTorusL2), screenedOperator m τ hm hτ A f⟫_ℂ).re) :
    IsUnit (1 - A * cutoffGreen m τ hm hτ) ∧
      ‖Ring.inverse (1 - A * cutoffGreen m τ hm hτ)‖ ≤ 1 + ‖A‖ * c⁻¹ := by
  let K := cutoffGreen m τ hm hτ
  let B := Ring.inverse (1 - A * K)
  let R := screenedInverse m τ hm hτ A
  have hUnit := screenedFactor_isUnit_of_positive_gap hm hτ hc A hSym hGap
  have hR : ‖R‖ ≤ c⁻¹ := (screenedInverse_of_positive_gap hm hτ hc A hSym hGap).2
  have hB : B = 1 + A * R := by
    have h := Ring.mul_inverse_cancel _ hUnit
    change (1 - A * K) * B = 1 at h
    change B = 1 + A * (K * B)
    rw [← h]
    noncomm_ring
  refine ⟨hUnit, ?_⟩
  change ‖B‖ ≤ _
  rw [hB]
  have hOne : ‖(1 : UnitTorusOperator)‖ ≤ 1 :=
    (1 : UnitTorusOperator).opNorm_le_bound zero_le_one fun f ↦ by
      rw [ContinuousLinearMap.one_apply, one_mul]
  exact (norm_add_le _ _).trans (add_le_add hOne
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hR (norm_nonneg A))))

set_option maxHeartbeats 1300000 in
/-- Conditional Gaussian integration by parts on the actual finite
screening schedule, with the Poisson counts and centres fixed. -/
theorem gaussianReal_integral_physicalScreeningHistory
    {m τ B strength ε c : ℝ} (hm : 0 < m) (hτ : 0 < τ) (hB : 0 ≤ B)
    (hg : coupling strength ε ≠ 0) (hc : 0 < c) (counterterm : ℝ) (noise : C(UnitTorus, ℂ))
    (ss : List ScreeningLocationStage) (f : UnitTorusL2)
    (hGap :
      let U := constantGaussianScreeningInitial hB strength ε counterterm noise
      let A (b : ScreeningLocationHistory ss) := physicalScreeningPath m hm U (screeningLocationHistorySteps ss b)
      ∀ b t, screeningLocationHistoryWeight m hm t ss U b ≠ 0 →
        ∀ v : UnitTorusDomain, c * ‖(v : UnitTorusL2)‖ ^ 2 ≤
          (⟪(v : UnitTorusL2), screenedOperator m τ hm hτ ((A b).operator t) v⟫_ℂ).re) :
    let K := cutoffGreen m τ hm hτ
    let U := constantGaussianScreeningInitial hB strength ε counterterm noise
    let A (b : ScreeningLocationHistory ss) := physicalScreeningPath m hm U (screeningLocationHistorySteps ss b)
    let w (b : ScreeningLocationHistory ss) (t : ℝ) := screeningLocationHistoryWeight m hm t ss U b
    let F (b : ScreeningLocationHistory ss) (t : ℝ) := (⟪f, effectivePotential K ((A b).operator t) f⟫_ℂ).re
    let X (t : ℝ) (u : ScreeningLocationMarks ss) :=
      (⟪f, effectivePotential K ((physicalScreeningPath m hm U (screeningLocationMarkedSteps ss u)).operator t) f⟫_ℂ).re
    let v (b : ScreeningLocationHistory ss) (t : ℝ) :=
      (1 + K * effectivePotential K ((A b).operator t) : UnitTorusOperator) f
    let R (b : ScreeningLocationHistory ss) (t : ℝ) :=
      ∫ x, (if |coupling strength ε * ((noise x).re + t)| < B / ε ^ 2
        then coupling strength ε else 0) * ‖v b t x‖ ^ 2
    (∫ t, t * (∫ u, X t u ∂screeningLocationMarksMeasure ss) ∂gaussianReal 0 1) =
      (∫ t, ∑ b, w b t * R b t ∂gaussianReal 0 1) +
        ∫ t, ∑ b, deriv (w b) t * F b t ∂gaussianReal 0 1 := by
  intro K U A w F X v R
  have hU : LipschitzWith ⟨|coupling strength ε|, abs_nonneg _⟩ U.operator :=
    constantGaussianScreeningInitial_operator_lipschitzWith hB strength ε counterterm noise
  choose Kw hW using fun b : ScreeningLocationHistory ss ↦
    screeningLocationHistoryWeight_exists_lipschitzWith m hm ss b U hU
  let B' (b : ScreeningLocationHistory ss) : ℝ≥0 := ⟨(A b).bound, (A b).bound_nonneg⟩
  let C' (b : ScreeningLocationHistory ss) : ℝ≥0 :=
    ⟨1 + (B' b : ℝ) * c⁻¹, add_nonneg zero_le_one (mul_nonneg (B' b).coe_nonneg (inv_nonneg.mpr hc.le))⟩
  let D := constantGaussianHistoryCorrection m hm counterterm ss
  have hAffine (b : ScreeningLocationHistory ss) (t : ℝ) :
      (A b).operator t = torusMultiplication (constantGaussianClampedPotential B strength ε noise t) + D b :=
    constantGaussianHistory_operator_eq_clamped_add m hm hB strength ε counterterm noise ss b t
  have hGood (b : ScreeningLocationHistory ss) (t : ℝ) (hb : w b t ≠ 0) :
      IsUnit (1 - (A b).operator t * K) ∧
        ‖(A b).operator t‖ ≤ B' b ∧ ‖Ring.inverse (1 - (A b).operator t * K)‖ ≤ C' b := by
    have hNorm : ‖(A b).operator t‖ ≤ B' b := (A b).operator_norm_le t
    have hInv := inverse_screenedFactor_norm_le_of_positive_gap hm hτ hc ((A b).operator t)
      ((A b).operator_inner_symmetric t) (hGap b t hb)
    exact ⟨hInv.1, hNorm, hInv.2.trans (add_le_add_left
      (mul_le_mul_of_nonneg_right hNorm (inv_nonneg.mpr hc.le)) 1)⟩
  have hIBP := gaussianReal_integral_mul_constantGaussian_choices Finset.univ hm hτ hB hg noise D
    (fun b _ ↦ constantGaussianHistoryCorrection_inner_symmetric m hm counterterm ss b) f w Kw B' C'
    (fun b _ ↦ hW b) (fun b _ t ↦ ⟨screeningLocationHistoryWeight_nonneg m hm t ss U b,
      screeningLocationHistoryWeight_le_one m hm t ss U b⟩)
    (fun b _ t hb ↦ by simpa only [hAffine] using hGood b t hb)
  have hHistory (t : ℝ) : (∫ u, X t u ∂screeningLocationMarksMeasure ss) = ∑ b, w b t * F b t := by
    have h (u : ScreeningLocationMarks ss) : X t u = F (realizedScreeningLocationHistory m hm t ss U u) t := by
      change (⟪f, effectivePotential K ((physicalScreeningPath m hm U (screeningLocationMarkedSteps ss u)).operator t) f⟫_ℂ).re = _
      rw [screeningLocationMarkedSteps_operator_eq_realizedHistory]
    simp_rw [h]
    exact integral_realizedScreeningLocationHistory m hm t ss U (fun b ↦ F b t)
  simp_rw [hHistory]
  simpa only [F, R, v, hAffine] using hIBP

end
end FixedMass
