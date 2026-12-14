import FixedMass.PhysicalScreeningHistoryScore
import FixedMass.PoissonCandidateOccupancy
import FixedMass.ScreeningLastJump
import FixedMass.ScreeningPhysicalFreshMarks

/-! Conditional rare counts for the fresh Poisson draw of each screening stage. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal NNReal

namespace FixedMass
noncomputable section

set_option maxHeartbeats 850000

def ScreeningLocationStage.ofCandidate (q : ScreeningRadius) (w : UnitTorusCandidate) :
    ScreeningLocationStage := ⟨q, w.1, fun i ↦ (w.2 i).1⟩

def screeningRareCentres {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω) (ω : Ω) :
    Set UnitTorus := {x | screeningEnergy m hm q U ω x < 5 * q.delta}

theorem measurableSet_screeningRareCentres {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω) (ω : Ω) :
    MeasurableSet (screeningRareCentres m hm q U ω) := by
  let R : Set (Ω × UnitTorus) := {p | screeningEnergy m hm q U p.1 p.2 < 5 * q.delta}
  have hR : MeasurableSet R := measurableSet_lt (measurable_screeningEnergy m hm q U) measurable_const
  change MeasurableSet (Prod.mk ω ⁻¹' R)
  exact measurable_prodMk_left hR

theorem actualActivationDerivConstant_nonneg (δ : ℝ) :
    0 ≤ actualActivationDerivConstant δ := by
  by_cases hδ : 0 < δ
  · rw [actualActivationDerivConstant, dif_pos hδ]
    exact (Classical.choose_spec (ae_deriv_activationProbability_comp_lipschitz hδ)).1
  · rw [actualActivationDerivConstant, dif_neg hδ]

def physicalRareDerivativeCount {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (K : ℝ≥0)
    (U : ScreeningPotentialSection Ω) (ω : Ω) (w : UnitTorusCandidate) : ℝ≥0∞ :=
  ∑ i : Fin w.1, (screeningRareCentres m hm q U ω).indicator
    (fun _ ↦ ENNReal.ofReal (actualActivationDerivConstant q.delta * (q.radius ^ 2 * (K : ℝ))))
    (w.2 i).1

theorem physicalRareDerivativeCount_eq_ofReal {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (K : ℝ≥0)
    (U : ScreeningPotentialSection Ω) (ω : Ω) (w : UnitTorusCandidate) :
    physicalRareDerivativeCount m hm q K U ω w = ENNReal.ofReal
      ((ScreeningLocationStage.ofCandidate q w).rareDerivativeCount m hm K ω U) := by
  classical
  have hC : 0 ≤ actualActivationDerivConstant q.delta * (q.radius ^ 2 * (K : ℝ)) :=
    mul_nonneg (actualActivationDerivConstant_nonneg _) (by positivity)
  rw [ScreeningLocationStage.rareDerivativeCount, ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro i _
    by_cases hi : screeningEnergy m hm q U ω (w.2 i).1 < 5 * q.delta
    · simp [physicalRareDerivativeCount, ScreeningLocationStage.ofCandidate, screeningRareCentres, hi]
    · simp [physicalRareDerivativeCount, ScreeningLocationStage.ofCandidate, screeningRareCentres, hi]
  · intro i _
    by_cases hi : screeningEnergy m hm q U ω (w.2 i).1 < 5 * q.delta <;>
      simp [ScreeningLocationStage.ofCandidate, hi, hC]

/-- Conditional on the original noise and all previous configurations,
the exact mean score count is the Poisson intensity times the rare Haar volume. -/
theorem lintegral_physicalRareDerivativeCount {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (K : ℝ≥0) (L : ℝ)
    (U : ScreeningPotentialSection Ω) (ω : Ω) :
    (∫⁻ w, physicalRareDerivativeCount m hm q K U ω w
      ∂poissonCandidates unitTorusMarkedCentreLaw (q.poissonRate L)) =
      (q.poissonRate L : ℝ≥0∞) *
        (ENNReal.ofReal (actualActivationDerivConstant q.delta * (q.radius ^ 2 * (K : ℝ))) *
          (volume : Measure UnitTorus) (screeningRareCentres m hm q U ω)) := by
  let R := screeningRareCentres m hm q U ω
  have hR : MeasurableSet R := measurableSet_screeningRareCentres m hm q U ω
  let a := ENNReal.ofReal (actualActivationDerivConstant q.delta * (q.radius ^ 2 * (K : ℝ)))
  have hI : Measurable (R.indicator (fun _ ↦ a)) := measurable_const.indicator hR
  change (∫⁻ w, ∑ i : Fin w.1, (R.indicator (fun _ ↦ a) ∘ Prod.fst) (w.2 i)
      ∂poissonCandidates unitTorusMarkedCentreLaw (q.poissonRate L)) = _
  rw [lintegral_poissonCandidates_sum _ _ _ (hI.comp measurable_fst)]
  change (q.poissonRate L : ℝ≥0∞) * (∫⁻ p, R.indicator (fun _ ↦ a) p.1
    ∂(volume : Measure UnitTorus).prod ActivationDecisionTree.uniformMark) = _
  rw [← lintegral_map hI measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  rw [lintegral_indicator hR, lintegral_const, Measure.restrict_apply_univ]

def candidateCentreAt (w : UnitTorusCandidate) (j : ℕ) : UnitTorus :=
  if h : j < w.1 then (w.2 ⟨j, h⟩).1 else 0

theorem measurable_candidateCentreAt (j : ℕ) :
    Measurable (fun w : UnitTorusCandidate ↦ candidateCentreAt w j) := by
  intro S hS
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  change MeasurableSet ((fun u : Fin n → UnitTorus × ℝ ↦ candidateCentreAt ⟨n,u⟩ j) ⁻¹' S)
  by_cases hj : j < n
  · have hJ : Measurable (fun u : Fin n → UnitTorus × ℝ ↦ u ⟨j,hj⟩) := measurable_pi_apply (⟨j,hj⟩ : Fin n)
    simpa only [candidateCentreAt, dif_pos hj] using (hJ.fst hS)
  · simpa only [candidateCentreAt, dif_neg hj] using ((measurable_const (a := (0 : UnitTorus))) hS)

theorem measurableSet_candidateCount_gt (j : ℕ) :
    MeasurableSet {w : UnitTorusCandidate | j < w.1} := by
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  change MeasurableSet {u : Fin n → UnitTorus × ℝ | j < n}
  exact MeasurableSet.const _

theorem measurable_physicalRareDerivativeCount {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (K : ℝ≥0) (U : ScreeningPotentialSection Ω) :
    Measurable (fun p : Ω × UnitTorusCandidate ↦ physicalRareDerivativeCount m hm q K U p.1 p.2) := by
  let a := ENNReal.ofReal (actualActivationDerivConstant q.delta * (q.radius ^ 2 * (K : ℝ)))
  let R (j : ℕ) : Set (Ω × UnitTorusCandidate) :=
    {p | j < p.2.1} ∩ {p | screeningEnergy m hm q U p.1 (candidateCentreAt p.2 j) < 5 * q.delta}
  have hR (j : ℕ) : MeasurableSet (R j) := by
    let M : Ω × UnitTorusCandidate → Ω × UnitTorus := fun p ↦ (p.1, candidateCentreAt p.2 j)
    have hM : Measurable M := measurable_fst.prodMk ((measurable_candidateCentreAt j).comp measurable_snd)
    let A : Set (Ω × UnitTorus) := {p | screeningEnergy m hm q U p.1 p.2 < 5 * q.delta}
    have hA : MeasurableSet A := measurableSet_lt (measurable_screeningEnergy m hm q U) measurable_const
    change MeasurableSet ((Prod.snd : Ω × UnitTorusCandidate → UnitTorusCandidate) ⁻¹'
      {w : UnitTorusCandidate | j < w.1} ∩ M ⁻¹' A)
    exact (measurable_snd (measurableSet_candidateCount_gt j)).inter (hM hA)
  have hEq (p : Ω × UnitTorusCandidate) : physicalRareDerivativeCount m hm q K U p.1 p.2 =
      ∑' j, (R j).indicator (fun _ ↦ a) p := by
    rw [tsum_eq_sum (s := Finset.range p.2.1)]
    · rw [← Fin.sum_univ_eq_sum_range]
      unfold physicalRareDerivativeCount
      apply Finset.sum_congr rfl
      intro i _
      have hi : (i : ℕ) < p.2.1 := i.isLt
      have hCentre : candidateCentreAt p.2 i = (p.2.2 i).1 := by
        rw [candidateCentreAt, dif_pos hi]
      simp only [R, a, screeningRareCentres, Set.indicator, Set.mem_inter_iff, Set.mem_setOf_eq,
        hi, true_and, hCentre]
    · intro j hj
      have hN : ¬ j < p.2.1 := fun h ↦ hj (Finset.mem_range.mpr h)
      simp [R, hN]
  simp_rw [hEq]
  exact Measurable.ennreal_tsum (fun j ↦ measurable_const.indicator (hR j))

/-- Average the fresh candidate score count over the actual physical product law.
The rare probability in the integrand is evaluated strictly before the stage. -/
theorem lintegral_physicalRareDerivativeCount_prod {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [SFinite P] (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (K : ℝ≥0) (L : ℝ)
    (U : ScreeningPotentialSection Ω) :
    (∫⁻ p, physicalRareDerivativeCount m hm q K U p.1 p.2
      ∂P.prod (poissonCandidates unitTorusMarkedCentreLaw (q.poissonRate L))) =
      ((q.poissonRate L : ℝ≥0∞) *
        ENNReal.ofReal (actualActivationDerivConstant q.delta * (q.radius ^ 2 * (K : ℝ)))) *
        ∫⁻ x, P {ω | screeningEnergy m hm q U ω x < 5 * q.delta} ∂(volume : Measure UnitTorus) := by
  let V : Measure UnitTorus := volume
  let R : Set (Ω × UnitTorus) := {p | screeningEnergy m hm q U p.1 p.2 < 5 * q.delta}
  have hR : MeasurableSet R := measurableSet_lt (measurable_screeningEnergy m hm q U) measurable_const
  rw [lintegral_prod _ (measurable_physicalRareDerivativeCount m hm q K U).aemeasurable]
  simp_rw [lintegral_physicalRareDerivativeCount m hm q K L U, ← mul_assoc]
  have hMeas : Measurable (fun ω ↦ V (screeningRareCentres m hm q U ω)) :=
    measurable_measure_prodMk_left hR
  rw [lintegral_const_mul _ hMeas]
  congr 1
  exact (Measure.prod_apply hR).symm.trans (Measure.prod_apply_symm hR)

theorem lintegral_physicalScreeningLast_rareDerivativeCount {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (m : ℝ) (hm : 0 < m) (q : Fin (n + 1) → ScreeningRadius)
    (K : ℝ≥0) (L : ℝ) (U : ScreeningPotentialSection Ω) :
    let b := q (Fin.last n)
    let A := physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc)
    let μ := physicalScreeningProductLaw P L (q ∘ Fin.castSucc)
    (∫⁻ p, physicalRareDerivativeCount m hm b K A (screeningLastView p).1 (screeningLastView p).2
      ∂physicalScreeningProductLaw P L q) =
      ((b.poissonRate L : ℝ≥0∞) *
        ENNReal.ofReal (actualActivationDerivConstant b.delta * (b.radius ^ 2 * (K : ℝ)))) *
        ∫⁻ x, μ {ω | screeningEnergy m hm b A ω x < 5 * b.delta} ∂(volume : Measure UnitTorus) := by
  intro b A μ
  have hView := measurePreserving_screeningLastView P L q
  rw [hView.lintegral_comp (measurable_physicalRareDerivativeCount m hm b K A)]
  letI : IsProbabilityMeasure μ := physicalScreeningProductLaw_isProbabilityMeasure P L (q ∘ Fin.castSucc)
  exact lintegral_physicalRareDerivativeCount_prod μ m hm b K L A

private theorem poissonRate_mul_rareDerivativeFactor (q : ScreeningRadius) (K : ℝ≥0) (L : ℝ) :
    (q.poissonRate L : ℝ≥0∞) *
      ENNReal.ofReal (actualActivationDerivConstant q.delta * (q.radius ^ 2 * (K : ℝ))) =
      ENNReal.ofReal (actualActivationDerivConstant q.delta * (K : ℝ) * L ^ 2 / q.radius ^ 2) := by
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (q.poissonRate L).coe_nonneg]
  congr 1
  change L ^ 2 * q.radius⁻¹ ^ 4 * (actualActivationDerivConstant q.delta * (q.radius ^ 2 * (K : ℝ))) = _
  field_simp [q.radius_pos.ne']
  ring

/-- The derivative score at the last radius has the manuscript factor
`K L² / b²` times its pre-stage rare probability bound. -/
theorem lintegral_physicalScreeningLast_rareDerivativeCount_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (m : ℝ) (hm : 0 < m) (q : Fin (n + 1) → ScreeningRadius)
    (K : ℝ≥0) (L : ℝ) (U : ScreeningPotentialSection Ω) (a : ℝ≥0∞)
    (hRare : let b := q (Fin.last n)
      let A := physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc)
      let μ := physicalScreeningProductLaw P L (q ∘ Fin.castSucc)
      ∀ x, μ {ω | screeningEnergy m hm b A ω x < 5 * b.delta} ≤ a) :
    let b := q (Fin.last n)
    let A := physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc)
    (∫⁻ p, physicalRareDerivativeCount m hm b K A (screeningLastView p).1 (screeningLastView p).2
      ∂physicalScreeningProductLaw P L q) ≤
      ENNReal.ofReal (actualActivationDerivConstant b.delta * (K : ℝ) * L ^ 2 / b.radius ^ 2) * a := by
  intro b A
  rw [lintegral_physicalScreeningLast_rareDerivativeCount P m hm q K L U,
    poissonRate_mul_rareDerivativeFactor]
  gcongr
  calc
    _ ≤ ∫⁻ _ : UnitTorus, a := lintegral_mono hRare
    _ = a := by simp [torusVolume4]

/-- The accumulated activation score cost, evaluated on the unconditioned
physical path with its actual candidate marks. -/
def physicalScreeningRareCountPath {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (K : ℝ≥0) (ω : Ω) :
    List (ScreeningStep Ω) → ScreeningPotentialSection Ω → ℝ≥0∞
  | [], _ => 0
  | s :: ss, U => physicalRareDerivativeCount m hm s.radius K U ω (s.candidates ω) +
      physicalScreeningRareCountPath m hm K ω ss (U.advance m hm s.radius s.candidates s.measurable_candidates)

theorem measurable_physicalScreeningRareCountPath {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (K : ℝ≥0) (ss : List (ScreeningStep Ω)) (U : ScreeningPotentialSection Ω) :
    Measurable (fun ω ↦ physicalScreeningRareCountPath m hm K ω ss U) := by
  induction ss generalizing U with
  | nil => exact measurable_const
  | cons s ss ih =>
    exact ((measurable_physicalRareDerivativeCount m hm s.radius K U).comp
      (measurable_id.prodMk s.measurable_candidates)).add
        (ih (U.advance m hm s.radius s.candidates s.measurable_candidates))

theorem physicalScreeningRareCountPath_append {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (K : ℝ≥0) (ω : Ω) (xs ys : List (ScreeningStep Ω))
    (U : ScreeningPotentialSection Ω) :
    physicalScreeningRareCountPath m hm K ω (xs ++ ys) U =
      physicalScreeningRareCountPath m hm K ω xs U +
        physicalScreeningRareCountPath m hm K ω ys (physicalScreeningPath m hm U xs) := by
  induction xs generalizing U with
  | nil => simp [physicalScreeningRareCountPath, physicalScreeningPath]
  | cons x xs ih =>
    simp only [List.cons_append, physicalScreeningRareCountPath, physicalScreeningPath, ih, add_assoc]

theorem physicalScreeningRareCountPath_reindex {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (m : ℝ) (hm : 0 < m) (K : ℝ≥0) (U : ScreeningPotentialSection Ω) (ss : List (ScreeningStep Ω))
    (f : Ξ → Ω) (hf : Measurable f) (ω : Ξ) :
    physicalScreeningRareCountPath m hm K ω (ss.map fun s ↦ s.reindex f hf) (U.reindex f hf) =
      physicalScreeningRareCountPath m hm K (f ω) ss U := by
  induction ss generalizing U with
  | nil => rfl
  | cons s ss ih =>
    rw [List.map_cons, physicalScreeningRareCountPath, physicalScreeningRareCountPath,
      ScreeningPotentialSection.advance_reindex, ih]
    congr 1

def physicalScreeningRareCountOnProduct {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (m : ℝ) (hm : 0 < m) (K : ℝ≥0) (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius)
    (p : Ω × (Fin n → UnitTorusCandidate)) : ℝ≥0∞ :=
  physicalScreeningRareCountPath m hm K p (screeningProductSteps q) (U.reindex Prod.fst measurable_fst)

theorem measurable_physicalScreeningRareCountOnProduct {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (m : ℝ) (hm : 0 < m) (K : ℝ≥0) (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius) :
    Measurable (physicalScreeningRareCountOnProduct m hm K U q) :=
  measurable_physicalScreeningRareCountPath m hm K _ _

theorem physicalScreeningRareCountOnProduct_succ {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (m : ℝ) (hm : 0 < m) (K : ℝ≥0) (U : ScreeningPotentialSection Ω) (q : Fin (n + 1) → ScreeningRadius)
    (p : Ω × (Fin (n + 1) → UnitTorusCandidate)) :
    let b := q (Fin.last n)
    let q₀ := q ∘ Fin.castSucc
    let p₀ := (screeningLastView p).1
    physicalScreeningRareCountOnProduct m hm K U q p =
      physicalScreeningRareCountOnProduct m hm K U q₀ p₀ +
        physicalRareDerivativeCount m hm b K (physicalScreeningOnProduct m hm U q₀) p₀ (screeningLastView p).2 := by
  intro b q₀ p₀
  let ψ : Ω × (Fin (n + 1) → UnitTorusCandidate) → Ω × (Fin n → UnitTorusCandidate) :=
    Prod.fst ∘ screeningLastView
  have hψ : Measurable ψ := measurable_fst.comp measurable_screeningLastView
  let s (i : Fin (n + 1)) : ScreeningStep (Ω × (Fin (n + 1) → UnitTorusCandidate)) :=
    ⟨q i, fun p ↦ p.2 i, (measurable_pi_apply i).comp measurable_snd⟩
  have hS : List.ofFn (fun i ↦ s i.castSucc) = (screeningProductSteps q₀).map (fun r ↦ r.reindex ψ hψ) := by
    rw [screeningProductSteps, List.map_ofFn]
    rfl
  change physicalScreeningRareCountPath m hm K p (List.ofFn s) (U.reindex Prod.fst measurable_fst) = _
  rw [List.ofFn_succ', List.concat_eq_append, physicalScreeningRareCountPath_append, hS]
  have hU : U.reindex Prod.fst measurable_fst = (U.reindex Prod.fst measurable_fst).reindex ψ hψ := by
    apply ScreeningPotentialSection.ext_value_bound <;> rfl
  conv_lhs => rw [hU]
  rw [physicalScreeningRareCountPath_reindex, physicalScreeningPath_reindex, physicalScreeningRareCountPath,
    physicalScreeningRareCountPath, add_zero]
  congr 1

theorem lintegral_physicalScreeningRareCountOnProduct_succ {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (m : ℝ) (hm : 0 < m)
    (K : ℝ≥0) (U : ScreeningPotentialSection Ω) (q : Fin (n + 1) → ScreeningRadius) (L : ℝ) :
    let b := q (Fin.last n)
    let q₀ := q ∘ Fin.castSucc
    let μ := physicalScreeningProductLaw P L q₀
    let A := physicalScreeningOnProduct m hm U q₀
    (∫⁻ p, physicalScreeningRareCountOnProduct m hm K U q p ∂physicalScreeningProductLaw P L q) =
      (∫⁻ p, physicalScreeningRareCountOnProduct m hm K U q₀ p ∂μ) +
        ((b.poissonRate L : ℝ≥0∞) *
          ENNReal.ofReal (actualActivationDerivConstant b.delta * (b.radius ^ 2 * (K : ℝ)))) *
          ∫⁻ x, μ {ω | screeningEnergy m hm b A ω x < 5 * b.delta} ∂(volume : Measure UnitTorus) := by
  intro b q₀ μ A
  let F := physicalScreeningRareCountOnProduct m hm K U q₀
  have hF : Measurable F := measurable_physicalScreeningRareCountOnProduct m hm K U q₀
  have hView := measurePreserving_screeningLastView P L q
  have hP : (∫⁻ p, ((F ∘ Prod.fst) ∘ screeningLastView) p ∂physicalScreeningProductLaw P L q) = ∫⁻ p, F p ∂μ := by
    calc
      _ = ∫⁻ p, F p.1 ∂μ.prod (poissonCandidates unitTorusMarkedCentreLaw (b.poissonRate L)) :=
        hView.lintegral_comp (hF.comp measurable_fst)
      _ = _ := by
        rw [← lintegral_map hF measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  simp_rw [physicalScreeningRareCountOnProduct_succ m hm K U q]
  change (∫⁻ p, ((F ∘ Prod.fst) ∘ screeningLastView) p +
    physicalRareDerivativeCount m hm b K A (screeningLastView p).1 (screeningLastView p).2
    ∂physicalScreeningProductLaw P L q) = _
  rw [lintegral_add_left ((hF.comp measurable_fst).comp hView.measurable), hP,
    lintegral_physicalScreeningLast_rareDerivativeCount P m hm q K L U]

def screeningPrefixRadii {n : ℕ} (q : Fin n → ScreeningRadius) (i : Fin n) : Fin i.val → ScreeningRadius :=
  fun j ↦ q ⟨j, j.isLt.trans i.isLt⟩

/-- Accumulate the rare activation cost over the complete literal path.
Each probability is measured in the physical law just before its own stage. -/
theorem lintegral_physicalScreeningRareCountOnProduct_le_sum {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (m : ℝ) (hm : 0 < m)
    (K : ℝ≥0) (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius) (L : ℝ)
    (a : Fin n → ℝ≥0∞)
    (hRare : ∀ i x, physicalScreeningProductLaw P L (screeningPrefixRadii q i)
      {ω | screeningEnergy m hm (q i) (physicalScreeningOnProduct m hm U (screeningPrefixRadii q i))
          ω x < 5 * (q i).delta} ≤ a i) :
    (∫⁻ p, physicalScreeningRareCountOnProduct m hm K U q p ∂physicalScreeningProductLaw P L q) ≤
      ∑ i : Fin n, ENNReal.ofReal (actualActivationDerivConstant (q i).delta * (K : ℝ) * L ^ 2 /
        (q i).radius ^ 2) * a i := by
  induction n with
  | zero => simp [physicalScreeningRareCountOnProduct, screeningProductSteps, physicalScreeningRareCountPath]
  | succ n ih =>
    rw [lintegral_physicalScreeningRareCountOnProduct_succ P m hm K U q L, Fin.sum_univ_castSucc,
      poissonRate_mul_rareDerivativeFactor]
    apply add_le_add
    · exact ih (q ∘ Fin.castSucc) (a ∘ Fin.castSucc) (fun i x ↦ hRare i.castSucc x)
    · gcongr
      calc
        _ ≤ ∫⁻ _ : UnitTorus, a (Fin.last n) := lintegral_mono (hRare (Fin.last n))
        _ = _ := by simp [torusVolume4]

theorem toReal_lintegral_physicalScreeningRareCountOnProduct_le_rate {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (m : ℝ) (hm : 0 < m)
    (K : ℝ≥0) (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius) (L δ : ℝ)
    (I : Fin n → ℝ) (hδ : ∀ i, (q i).delta = δ)
    (hRare : ∀ i x, physicalScreeningProductLaw P L (screeningPrefixRadii q i)
      {ω | screeningEnergy m hm (q i) (physicalScreeningOnProduct m hm U (screeningPrefixRadii q i))
          ω x < 5 * (q i).delta} ≤ ENNReal.ofReal (Real.exp (-(I i) * L))) :
    (∫⁻ p, physicalScreeningRareCountOnProduct m hm K U q p ∂physicalScreeningProductLaw P L q).toReal ≤
      actualActivationDerivConstant δ * (K : ℝ) * L ^ 2 *
        ∑ i : Fin n, (q i).radius⁻¹ ^ 2 * Real.exp (-(I i) * L) := by
  let c := actualActivationDerivConstant δ * (K : ℝ) * L ^ 2
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg (actualActivationDerivConstant_nonneg _) K.coe_nonneg) (sq_nonneg _)
  have h := lintegral_physicalScreeningRareCountOnProduct_le_sum P m hm K U q L
    (fun i ↦ ENNReal.ofReal (Real.exp (-(I i) * L))) hRare
  have hFinite : (∑ i : Fin n, ENNReal.ofReal (actualActivationDerivConstant (q i).delta * (K : ℝ) * L ^ 2 /
      (q i).radius ^ 2) * ENNReal.ofReal (Real.exp (-(I i) * L))) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hReal := (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hFinite h) hFinite).mpr h
  refine hReal.trans_eq ?_
  rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [ENNReal.toReal_mul, hδ i, ENNReal.toReal_ofReal (div_nonneg hc (sq_nonneg _)),
    ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  change c / (q i).radius ^ 2 * Real.exp (-(I i) * L) = c * ((q i).radius⁻¹ ^ 2 * Real.exp (-(I i) * L))
  rw [div_eq_mul_inv, inv_pow, mul_assoc]

end
end FixedMass
