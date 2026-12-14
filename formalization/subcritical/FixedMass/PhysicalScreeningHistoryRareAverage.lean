import FixedMass.PhysicalScreeningRareCount
import FixedMass.PhysicalScreeningHistoryConditioning

/-! The conditional history score and the actual unconditioned rare-count path use the same candidates. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal NNReal

namespace FixedMass
noncomputable section

theorem ScreeningLocationStage.rareDerivativeCount_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (s : ScreeningLocationStage) (m : ℝ) (hm : 0 < m) (K : ℝ≥0)
    (ω : Ω) (U : ScreeningPotentialSection Ω) :
    0 ≤ s.rareDerivativeCount m hm K ω U := by
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg (mul_nonneg (actualActivationDerivConstant_nonneg _) (by positivity))
  split <;> norm_num

theorem screeningLocationRareDerivativeCountAlong_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (K : ℝ≥0) (ω : Ω) (ss : List ScreeningLocationStage)
    (U : ScreeningPotentialSection Ω) (b : ScreeningLocationHistory ss) :
    0 ≤ screeningLocationRareDerivativeCountAlong m hm K ω ss U b := by
  induction ss generalizing U with
  | nil => exact le_rfl
  | cons s ss ih => exact add_nonneg (s.rareDerivativeCount_nonneg m hm K ω U) (ih _ b.2)

def screeningLocationRareDerivativeBound (K : ℝ≥0) (ss : List ScreeningLocationStage) : ℝ :=
  (ss.map fun s ↦ s.count * (actualActivationDerivConstant s.radius.delta * (s.radius.radius ^ 2 * (K : ℝ)))).sum

theorem screeningLocationRareDerivativeCost_bounds {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (K : ℝ≥0) (ω : Ω) (ss : List ScreeningLocationStage)
    (U : ScreeningPotentialSection Ω) :
    0 ≤ screeningLocationRareDerivativeCost m hm K ω ss U ∧
      screeningLocationRareDerivativeCost m hm K ω ss U ≤ screeningLocationRareDerivativeBound K ss := by
  induction ss generalizing U with
  | nil => simp [screeningLocationRareDerivativeCost, screeningLocationRareDerivativeBound]
  | cons s ss ih =>
    let c := actualActivationDerivConstant s.radius.delta * (s.radius.radius ^ 2 * (K : ℝ))
    have hc : 0 ≤ c := mul_nonneg (actualActivationDerivConstant_nonneg _) (by positivity)
    let A (b : Fin s.count → Bool) := U.advanceFixedPattern m hm s b
    have hS (i : Fin s.count) : c * (if screeningEnergy m hm s.radius U ω (s.centre i) <
        5 * s.radius.delta then 1 else 0) ≤ c := by
      split <;> simp [hc]
    have hStage : s.rareDerivativeCount m hm K ω U ≤ s.count * c := by
      calc
        _ ≤ ∑ _ : Fin s.count, c := Finset.sum_le_sum fun i _ ↦ hS i
        _ = _ := by simp [nsmul_eq_mul]
    have hW : (∑ b : Fin s.count → Bool, s.activationWeight m hm U ω b) = 1 :=
      sum_independentBernoulliWeight (fun i _ ↦
        activationProbability s.radius.delta (screeningEnergy m hm s.radius U ω (s.centre i))) 0
    rw [screeningLocationRareDerivativeCost, screeningLocationRareDerivativeBound, List.map_cons, List.sum_cons]
    refine ⟨add_nonneg (s.rareDerivativeCount_nonneg m hm K ω U)
      (Finset.sum_nonneg fun b _ ↦ mul_nonneg (s.activationWeight_nonneg m hm U ω b) (ih (A b)).1), ?_⟩
    refine add_le_add hStage ?_
    calc
      _ ≤ ∑ b : Fin s.count → Bool, s.activationWeight m hm U ω b * screeningLocationRareDerivativeBound K ss :=
        Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (ih (A b)).2 (s.activationWeight_nonneg m hm U ω b)
      _ = _ := by rw [← Finset.sum_mul, hW, one_mul]; rfl

theorem integrable_screeningLocationRareDerivativeCost
    (μ : Measure ℝ) [IsFiniteMeasure μ] (m : ℝ) (hm : 0 < m) (ss : List ScreeningLocationStage)
    (U : ScreeningPotentialSection ℝ) {K : ℝ≥0} (hU : LipschitzWith K U.operator) :
    Integrable (fun t ↦ screeningLocationRareDerivativeCost m hm K t ss U) μ := by
  refine (integrable_const (screeningLocationRareDerivativeBound K ss)).mono'
    (measurable_screeningLocationRareDerivativeCost m hm K ss U hU).aestronglyMeasurable
    (ae_of_all _ fun t ↦ ?_)
  obtain ⟨h0,h1⟩ := screeningLocationRareDerivativeCost_bounds m hm K t ss U
  rw [Real.norm_of_nonneg h0]
  exact h1

private theorem operator_eq_of_same_value {Ω : Type*} [MeasurableSpace Ω]
    (U V : ScreeningPotentialSection Ω) (ω : Ω) (h : ∀ x, U.value (ω,x) = V.value (ω,x)) :
    U.operator ω = V.operator ω := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [U.operator_coe ω f, V.operator_coe ω f] with x hU hV
  rw [hU,hV,h x]

theorem physicalScreeningRareCountPath_eq_ofReal_realizedHistory {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (K : ℝ≥0) (ω : Ω) (ss : List ScreeningLocationStage)
    (U V : ScreeningPotentialSection Ω) (u : ScreeningLocationMarks ss)
    (hUV : ∀ x, U.value (ω,x) = V.value (ω,x)) :
    physicalScreeningRareCountPath m hm K ω (screeningLocationMarkedSteps ss u) U =
      ENNReal.ofReal (screeningLocationRareDerivativeCountAlong m hm K ω ss V
        (realizedScreeningLocationHistory m hm ω ss V u)) := by
  induction ss generalizing U V with
  | nil => simp [screeningLocationMarkedSteps, physicalScreeningRareCountPath,
      screeningLocationRareDerivativeCountAlong]
  | cons s ss ih =>
    let b := s.activePattern m hm V ω u.1
    let U' := U.advance m hm s.radius (fun _ ↦ s.marked u.1) measurable_const
    let V' := V.advanceFixedPattern m hm s b
    let t := realizedScreeningLocationHistory m hm ω ss V' u.2
    have hNew (x : UnitTorus) : U'.value (ω,x) = V'.value (ω,x) :=
      screeningLocationMarkedSteps_value_eq_realizedHistory m hm [s] U V ω (u.1, ()) hUV x
    have hRare : physicalRareDerivativeCount m hm s.radius K U ω (s.marked u.1) =
        ENNReal.ofReal (s.rareDerivativeCount m hm K ω V) := by
      have hOp := operator_eq_of_same_value U V ω hUV
      have hC : physicalRareDerivativeCount m hm s.radius K U ω (s.marked u.1) =
          physicalRareDerivativeCount m hm s.radius K V ω (s.marked u.1) := by
        unfold physicalRareDerivativeCount screeningRareCentres screeningEnergy
        rw [hOp]
      rw [hC, physicalRareDerivativeCount_eq_ofReal]
      rfl
    change physicalRareDerivativeCount m hm s.radius K U ω (s.marked u.1) +
      physicalScreeningRareCountPath m hm K ω (screeningLocationMarkedSteps ss u.2) U' =
      ENNReal.ofReal (s.rareDerivativeCount m hm K ω V + screeningLocationRareDerivativeCountAlong m hm K ω ss V' t)
    rw [hRare, ih U' V' u.2 hNew, ENNReal.ofReal_add (s.rareDerivativeCount_nonneg m hm K ω V)
      (screeningLocationRareDerivativeCountAlong_nonneg m hm K ω ss V' t)]

/-- Average the same realized rare counts over the fresh marks; the result
is the conditional cost appearing in the Gaussian response estimate. -/
theorem lintegral_fixedLocationMarks_physicalRareCountPath {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (K : ℝ≥0) (ω : Ω) (ss : List ScreeningLocationStage)
    (U : ScreeningPotentialSection Ω) :
    (∫⁻ u, physicalScreeningRareCountPath m hm K ω (screeningLocationMarkedSteps ss u) U
      ∂screeningLocationMarksMeasure ss) = ENNReal.ofReal (screeningLocationRareDerivativeCost m hm K ω ss U) := by
  let F := screeningLocationRareDerivativeCountAlong m hm K ω ss U
  let draw := realizedScreeningLocationHistory m hm ω ss U
  letI : MeasurableSpace (ScreeningLocationHistory ss) := ⊤
  letI : MeasurableSingletonClass (ScreeningLocationHistory ss) := ⟨fun _ ↦ trivial⟩
  have hD : Measurable draw := measurable_to_countable' fun b ↦ measurableSet_screeningLocationHistoryFiber m hm ω ss U b
  have hF : Measurable F := measurable_of_finite F
  have hI : Integrable (F ∘ draw) (screeningLocationMarksMeasure ss) :=
    (integrable_const (∑ b, ‖F b‖)).mono' (hF.comp hD).aestronglyMeasurable (ae_of_all _ fun u ↦
      Finset.single_le_sum (fun b _ ↦ norm_nonneg (F b)) (Finset.mem_univ (draw u)))
  have hN : 0 ≤ᵐ[screeningLocationMarksMeasure ss] F ∘ draw := ae_of_all _ fun u ↦
    screeningLocationRareDerivativeCountAlong_nonneg m hm K ω ss U (draw u)
  simp_rw [physicalScreeningRareCountPath_eq_ofReal_realizedHistory m hm K ω ss U U _ (fun _ ↦ rfl)]
  change (∫⁻ u, ENNReal.ofReal ((F ∘ draw) u) ∂screeningLocationMarksMeasure ss) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hI hN]
  congr 1
  exact integral_realizedScreeningLocationRareDerivativeCountAlong m hm K ω ss U

private theorem physicalScreeningRareCountOnProduct_fixedConfig {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (m : ℝ) (hm : 0 < m) (K : ℝ≥0) (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius)
    (c : Fin n → UnitTorusCandidate) (ω : Ω) :
    physicalScreeningRareCountOnProduct m hm K U q (ω,c) =
      physicalScreeningRareCountPath m hm K ω (List.ofFn fun i : Fin n ↦ ⟨q i, fun _ ↦ c i, measurable_const⟩) U := by
  let ψ : Ω → Ω × (Fin n → UnitTorusCandidate) := fun ω' ↦ (ω',c)
  have hψ : Measurable ψ := measurable_id.prodMk measurable_const
  have h := (physicalScreeningRareCountPath_reindex m hm K (U.reindex Prod.fst measurable_fst)
    (screeningProductSteps q) ψ hψ ω).symm
  rw [screeningProductSteps, List.map_ofFn] at h
  have hU : (U.reindex Prod.fst measurable_fst).reindex ψ hψ = U := by
    apply ScreeningPotentialSection.ext_value_bound <;> rfl
  rw [hU] at h
  exact h

theorem physicalScreeningRareCountOnProduct_countedGaussianMarks
    {n : ℕ} (m : ℝ) (hm : 0 < m) (K : ℝ≥0) {B : ℝ} (hB : 0 ≤ B) (strength ε counterterm : ℝ)
    (q : Fin n → ScreeningRadius) (k : Fin n → ℕ) (c : ∀ i, Fin (k i) → UnitTorus)
    (u : ScreeningLocationMarks (screeningLocationStagesAtCounts q k c)) (noise : C(UnitTorus, ℂ)) (t : ℝ) :
    let U := clampedScreeningInitial hB strength ε counterterm reconstructedGaussianNoise continuous_reconstructedGaussianNoise.measurable
    let ss := screeningLocationStagesAtCounts q k c
    physicalScreeningRareCountOnProduct m hm K U q ((noise,t),unitTorusPoissonScheduleAtCounts k c
      (screeningLocationMarksAtCounts q k c u)) =
      physicalScreeningRareCountPath m hm K t (screeningLocationMarkedSteps ss u)
        (constantGaussianScreeningInitial hB strength ε counterterm noise) := by
  intro U ss
  let η : ℝ → C(UnitTorus, ℂ) × ℝ := fun s ↦ (noise,s)
  have hη : Measurable η := measurable_const.prodMk measurable_id
  rw [physicalScreeningRareCountOnProduct_fixedConfig, constantGaussianScreeningInitial_eq_reindex_noise]
  let s (i : Fin n) : ScreeningStep (C(UnitTorus, ℂ) × ℝ) :=
    ⟨q i, fun _ ↦ unitTorusPoissonScheduleAtCounts k c (screeningLocationMarksAtCounts q k c u) i, measurable_const⟩
  change physicalScreeningRareCountPath m hm K (η t) (List.ofFn s) U = _
  rw [← physicalScreeningRareCountPath_reindex _ _ _ _ _ η hη t, List.map_ofFn]
  change physicalScreeningRareCountPath m hm K t (List.ofFn fun i : Fin n ↦
    ⟨q i, fun _ ↦ unitTorusPoissonScheduleAtCounts k c (screeningLocationMarksAtCounts q k c u) i,
      measurable_const⟩) (U.reindex η hη) = _
  rw [screeningLocationMarkedSteps_eq_ofCounted]

/-- Averaging the actual rare-count path over the marks, at fixed counted
centres and Gaussian coordinates, is precisely the conditional score cost. -/
theorem lintegral_countedGaussianMarks_physicalRareCountPath
    {n : ℕ} (m : ℝ) (hm : 0 < m) (K : ℝ≥0) {B : ℝ} (hB : 0 ≤ B) (strength ε counterterm : ℝ)
    (q : Fin n → ScreeningRadius) (k : Fin n → ℕ) (c : ∀ i, Fin (k i) → UnitTorus)
    (noise : C(UnitTorus, ℂ)) (t : ℝ) :
    let U := clampedScreeningInitial hB strength ε counterterm reconstructedGaussianNoise continuous_reconstructedGaussianNoise.measurable
    let ss := screeningLocationStagesAtCounts q k c
    (∫⁻ u : ∀ i, Fin (k i) → ℝ, physicalScreeningRareCountOnProduct m hm K U q
      ((noise,t),unitTorusPoissonScheduleAtCounts k c u)
      ∂Measure.pi (fun i ↦ Measure.pi fun _ : Fin (k i) ↦ ActivationDecisionTree.uniformMark)) =
      ENNReal.ofReal (screeningLocationRareDerivativeCost m hm K t ss
        (constantGaussianScreeningInitial hB strength ε counterterm noise)) := by
  intro U ss
  let G (u : ∀ i, Fin (k i) → ℝ) := physicalScreeningRareCountOnProduct m hm K U q
    ((noise,t),unitTorusPoissonScheduleAtCounts k c u)
  have hG : Measurable G := (measurable_physicalScreeningRareCountOnProduct m hm K U q).comp
    (measurable_const.prodMk ((measurable_unitTorusPoissonScheduleAtCounts k).comp
      ((measurable_const (a := c)).prodMk measurable_id)))
  change (∫⁻ u, G u ∂_) = _
  rw [← (measurePreserving_screeningLocationMarksAtCounts q k c).lintegral_comp hG]
  change (∫⁻ u, physicalScreeningRareCountOnProduct m hm K U q
    ((noise,t),unitTorusPoissonScheduleAtCounts k c (screeningLocationMarksAtCounts q k c u))
    ∂screeningLocationMarksMeasure ss) = _
  calc
    _ = ∫⁻ u, physicalScreeningRareCountPath m hm K t (screeningLocationMarkedSteps ss u)
        (constantGaussianScreeningInitial hB strength ε counterterm noise) ∂screeningLocationMarksMeasure ss :=
      lintegral_congr fun u ↦ physicalScreeningRareCountOnProduct_countedGaussianMarks m hm K hB strength ε counterterm q k c u noise t
    _ = _ := lintegral_fixedLocationMarks_physicalRareCountPath m hm K t ss _

theorem integral_countedGaussianMarks_physicalRareCountPath_toReal
    {n : ℕ} (m : ℝ) (hm : 0 < m) (K : ℝ≥0) {B : ℝ} (hB : 0 ≤ B) (strength ε counterterm : ℝ)
    (q : Fin n → ScreeningRadius) (k : Fin n → ℕ) (c : ∀ i, Fin (k i) → UnitTorus)
    (noise : C(UnitTorus, ℂ)) (t : ℝ) :
    let U := clampedScreeningInitial hB strength ε counterterm reconstructedGaussianNoise continuous_reconstructedGaussianNoise.measurable
    let ss := screeningLocationStagesAtCounts q k c
    (∫ u : ∀ i, Fin (k i) → ℝ, (physicalScreeningRareCountOnProduct m hm K U q
      ((noise,t),unitTorusPoissonScheduleAtCounts k c u)).toReal
      ∂Measure.pi (fun i ↦ Measure.pi fun _ : Fin (k i) ↦ ActivationDecisionTree.uniformMark)) =
      screeningLocationRareDerivativeCost m hm K t ss
        (constantGaussianScreeningInitial hB strength ε counterterm noise) := by
  intro U ss
  let F (u : ∀ i, Fin (k i) → ℝ) := physicalScreeningRareCountOnProduct m hm K U q
    ((noise,t),unitTorusPoissonScheduleAtCounts k c u)
  have hM : Measurable F := (measurable_physicalScreeningRareCountOnProduct m hm K U q).comp
    (measurable_const.prodMk ((measurable_unitTorusPoissonScheduleAtCounts k).comp
      ((measurable_const (a := c)).prodMk measurable_id)))
  let μ := Measure.pi (fun i ↦ Measure.pi fun _ : Fin (k i) ↦ ActivationDecisionTree.uniformMark)
  let R := screeningLocationRareDerivativeCost m hm K t ss
    (constantGaussianScreeningInitial hB strength ε counterterm noise)
  have hR : (∫⁻ u, F u ∂μ) = ENNReal.ofReal R :=
    lintegral_countedGaussianMarks_physicalRareCountPath m hm K hB strength ε counterterm q k c noise t
  change (∫ u, (F u).toReal ∂μ) = R
  rw [integral_toReal hM.aemeasurable (ae_lt_top hM (hR ▸ ENNReal.ofReal_ne_top)), hR,
    ENNReal.toReal_ofReal (screeningLocationRareDerivativeCost_bounds m hm K t ss _).1]

end
end FixedMass
