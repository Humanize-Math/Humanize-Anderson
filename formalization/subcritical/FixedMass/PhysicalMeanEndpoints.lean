import FixedMass.PhysicalJumpRate
import FixedMass.PhysicalMeanPath
import FixedMass.ScreeningLastJump
import FixedMass.PhysicalJumpFromGap

/-! The two endpoints of an inserted interval are the normalized means
on the immediately preceding and following physical screening paths. -/

open Filter Function MeasureTheory PAM4D
open scoped ContinuousMap FixedMass InnerProductSpace Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω]

def physicalNormalizedMeanAtTime (P : Measure Ω) (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ)
    (U : ScreeningPotentialSection Ω) (f : UnitTorusL2) : ℝ :=
  τ * ∫ p, (kernelPair (effectivePotential (cutoffGreen m τ hm hτ) (U.operator p)) f f).re ∂P

theorem physicalNormalizedMean_eq_meanAtTime (P : Measure Ω) (L m : ℝ) (hm : 0 < m) {r₀ : ℝ} (hr : 0 < r₀)
    {B : ℝ} (hB : 0 ≤ B) (strength ε : ℝ) (ξ : Ω → C(UnitTorus, ℂ)) (hξ : Measurable ξ)
    {n : ℕ} (q : Fin n → ScreeningRadius) (f : UnitTorusL2) (C s : ℝ) :
    physicalNormalizedMean P L m hm r₀ hB strength ε ξ hξ q f (C,s) =
      physicalNormalizedMeanAtTime (physicalScreeningProductLaw P L q) m (cutoffTime r₀ s) hm (cutoffTime_pos hr s)
        (physicalScreeningOnProduct m hm (clampedScreeningInitial hB strength ε C ξ hξ) q) f := by
  unfold physicalNormalizedMean physicalNormalizedMeanAtTime
  rw [cutoffGreenLog, cutoffGreenPath_of_pos hm (cutoffTime_pos hr s), integral_const_mul]

theorem physicalOneStepMean_zero_eq_meanAtTime (P : Measure Ω) (m : ℝ) (hm : 0 < m)
    (q : ScreeningRadius) (U : ScreeningPotentialSection Ω) (L : ℝ) (f : UnitTorusDomain) :
    physicalOneStepMean P m hm q U L f 0 =
      physicalNormalizedMeanAtTime P m (q.radius ^ 2) hm (sq_pos_of_pos q.radius_pos) U f := by
  let τ := q.radius ^ 2
  let hτ := sq_pos_of_pos q.radius_pos
  let K := cutoffGreen m τ hm hτ
  let μ := poissonCandidates unitTorusMarkedCentreLaw (q.poissonRate L)
  letI : IsProbabilityMeasure μ := poissonCandidates_isProbabilityMeasure unitTorusMarkedCentreLaw _
  let Z (p : Ω) := (kernelPair (effectivePotential K (U.operator p)) f f).re
  have hZ : Measurable Z := Complex.continuous_re.measurable.comp (measurable_kernelPair
    (measurable_effectivePotential_total_apply U.operator U.bound_nonneg U.operator_norm_le U.operator_measurable
      m τ hm hτ) f f)
  unfold physicalOneStepMean physicalNormalizedMeanAtTime
  simp only [zero_smul, sub_zero, ScreeningPotentialSection.operator_reindex]
  change τ * (∫ p, Z (Prod.fst p) ∂P.prod μ) = τ * ∫ p, Z p ∂P
  rw [← integral_map measurable_fst.aemeasurable hZ.aestronglyMeasurable, Measure.map_fst_prod, measure_univ, one_smul]

theorem physicalScreeningOnProduct_operator_last (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω)
    {n : ℕ} (q : Fin (n + 1) → ScreeningRadius) (p : Ω × (Fin (n + 1) → UnitTorusCandidate)) :
    let b := q (Fin.last n)
    let V := physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc)
    let V₀ : ScreeningPotentialSection ((Ω × (Fin n → UnitTorusCandidate)) × UnitTorusCandidate) :=
      V.reindex Prod.fst measurable_fst
    (physicalScreeningOnProduct m hm U q).operator p =
      (V₀.advance m hm b Prod.snd measurable_snd).operator (screeningLastView p) := by
  intro b V V₀
  let W := V₀.advance m hm b Prod.snd measurable_snd
  rw [physicalScreeningOnProduct_succ]
  let step : ScreeningStep ((Ω × (Fin n → UnitTorusCandidate)) × UnitTorusCandidate) := ⟨b,Prod.snd,measurable_snd⟩
  have hRe := ScreeningPotentialSection.advance_reindex V₀ m hm step screeningLastView measurable_screeningLastView
  change (V.reindex (Prod.fst ∘ screeningLastView) _ |>.advance m hm b (Prod.snd ∘ screeningLastView) _).operator p =
    W.operator (screeningLastView p)
  rw [← ScreeningPotentialSection.operator_reindex W screeningLastView measurable_screeningLastView p]
  exact congrArg (fun S : ScreeningPotentialSection (Ω × (Fin (n + 1) → UnitTorusCandidate)) ↦ S.operator p) hRe

set_option maxHeartbeats 1300000 in
theorem physicalOneStepMean_one_eq_meanAtTime (P : Measure Ω) [IsProbabilityMeasure P] (L m : ℝ)
    (hm : 0 < m) (U : ScreeningPotentialSection Ω) {n : ℕ} (q : Fin (n + 1) → ScreeningRadius)
    (f : UnitTorusDomain) :
    let b := q (Fin.last n)
    physicalOneStepMean (physicalScreeningProductLaw P L (q ∘ Fin.castSucc)) m hm b
      (physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc)) L f 1 =
      physicalNormalizedMeanAtTime (physicalScreeningProductLaw P L q) m (b.radius ^ 2) hm
        (sq_pos_of_pos b.radius_pos) (physicalScreeningOnProduct m hm U q) f := by
  intro b
  let V := physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc)
  let V₀ : ScreeningPotentialSection ((Ω × (Fin n → UnitTorusCandidate)) × UnitTorusCandidate) :=
    V.reindex Prod.fst measurable_fst
  let M := V₀.incrementSection m hm b Prod.snd measurable_snd
  let W := V₀.advance m hm b Prod.snd measurable_snd
  let τ := b.radius ^ 2
  let hτ := sq_pos_of_pos b.radius_pos
  let K := cutoffGreen m τ hm hτ
  let Z p := (kernelPair (effectivePotential K (W.operator p)) f f).re
  have hZ : Measurable Z := Complex.continuous_re.measurable.comp (measurable_kernelPair
    (measurable_effectivePotential_total_apply W.operator W.bound_nonneg W.operator_norm_le W.operator_measurable
      m τ hm hτ) f f)
  have hW (p) : (physicalScreeningOnProduct m hm U q).operator p = W.operator (screeningLastView p) :=
    physicalScreeningOnProduct_operator_last m hm U q p
  have hLaw := measurePreserving_screeningLastView P L q
  unfold physicalOneStepMean physicalNormalizedMeanAtTime
  simp only [one_smul, ← ScreeningPotentialSection.advance_operator, hW]
  change τ * (∫ p, Z p ∂(physicalScreeningProductLaw P L (q ∘ Fin.castSucc)).prod _) =
    τ * ∫ p, Z (screeningLastView p) ∂physicalScreeningProductLaw P L q
  rw [← integral_map hLaw.measurable.aemeasurable hZ.aestronglyMeasurable, hLaw.map_eq]

set_option maxHeartbeats 1300000 in
theorem continuousWithinAt_physicalNormalizedMeanAtTime_of_apply {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    (P : Measure Ω) [IsProbabilityMeasure P] (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ)
    (U : X → ScreeningPotentialSection Ω) (f : UnitTorusL2) (S : Set X) (x : X) (hx : x ∈ S) {c D : ℝ}
    (hc : 0 < c) (hD : 0 ≤ D)
    (hBound : ∀ᶠ y in 𝓝 x, ∀ p, ‖(U y).operator p‖ ≤ D)
    (hGap : ∀ᶠ y in 𝓝[S] x, ∀ᵐ p ∂P, ∀ u : UnitTorusDomain, c * ‖(u : UnitTorusL2)‖ ^ 2 ≤
      (⟪(u : UnitTorusL2), screenedOperator m τ hm hτ ((U y).operator p) u⟫_ℂ).re)
    (hCont : ∀ᵐ p ∂P, ContinuousAt (fun y ↦ (U y).operator p) x) :
    ContinuousWithinAt (fun y ↦ physicalNormalizedMeanAtTime P m τ hm hτ (U y) f) S x := by
  let K := cutoffGreen m τ hm hτ
  let F (y : X) (p : Ω) := (kernelPair (effectivePotential K ((U y).operator p)) f f).re
  let B := ‖f‖ * (D + D ^ 2 * c⁻¹) * ‖f‖
  have hM (y : X) : Measurable (F y) := Complex.continuous_re.measurable.comp
    (measurable_kernelPair (measurable_effectivePotential_total_apply (U y).operator (U y).bound_nonneg
      (U y).operator_norm_le (U y).operator_measurable m τ hm hτ) f f)
  have hLe : ∀ᶠ y in 𝓝[S] x, ∀ᵐ p ∂P, ‖F y p‖ ≤ B := by
    filter_upwards [hBound.filter_mono nhdsWithin_le_nhds, hGap] with y hy hgy
    filter_upwards [hgy] with p hp
    have hV := (effective_fields_norm_le hm hτ hc ((U y).operator p) ((U y).operator_inner_symmetric p) hp).1
    have hVb := hV.trans (add_le_add (hy p) (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hy p) 2) (inv_nonneg.mpr hc.le)))
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans ((kernelPair_norm_le _ _ _).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVb (norm_nonneg _)) (norm_nonneg _)))
  have hPoint : ∀ᵐ p ∂P, Tendsto (fun y ↦ F y p) (𝓝[S] x) (𝓝 (F x p)) := by
    filter_upwards [hCont,hGap.self_of_nhdsWithin hx] with p hp hGap₀
    have hFactor : IsUnit (1 - (U x).operator p * K) := screenedFactor_isUnit_of_positive_gap hm hτ hc _
      ((U x).operator_inner_symmetric p) hGap₀
    obtain ⟨k,hk⟩ := hFactor
    have hInv : ContinuousAt (Ring.inverse : UnitTorusOperator → UnitTorusOperator) (1 - (U x).operator p * K) := by
      rw [← hk]
      exact (hasFDerivAt_ringInverse (𝕜 := ℝ) k).continuousAt
    have hLin : ContinuousAt (fun y : X ↦ (1 : UnitTorusOperator) - (U y).operator p * K) x :=
      continuousAt_const.sub (hp.mul continuousAt_const)
    have hR : ContinuousAt (fun y : X ↦ Ring.inverse (1 - (U y).operator p * K)) x :=
      ContinuousAt.comp' (f := fun y : X ↦ 1 - (U y).operator p * K) hInv hLin
    have hV : ContinuousAt (fun y ↦ effectivePotential K ((U y).operator p)) x := hR.mul hp
    have hPair : Continuous (fun V : UnitTorusOperator ↦ (kernelPair V f f).re) :=
      Complex.continuous_re.comp ((innerSL ℂ f).continuous.comp (ContinuousLinearMap.apply ℂ UnitTorusL2 f).continuous)
    exact (hPair.continuousAt.comp hV).continuousWithinAt
  have h := tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B)
    (Eventually.of_forall fun y ↦ (hM y).aestronglyMeasurable) hLe (integrable_const B) hPoint
  exact continuousWithinAt_const.mul h

theorem continuousAt_physicalNormalizedMeanAtTime_of_apply {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    (P : Measure Ω) [IsProbabilityMeasure P] (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ)
    (U : X → ScreeningPotentialSection Ω) (f : UnitTorusL2) (x : X) {c D : ℝ}
    (hc : 0 < c) (hD : 0 ≤ D)
    (hBound : ∀ᶠ y in 𝓝 x, ∀ p, ‖(U y).operator p‖ ≤ D)
    (hGap : ∀ᶠ y in 𝓝 x, ∀ᵐ p ∂P, ∀ u : UnitTorusDomain, c * ‖(u : UnitTorusL2)‖ ^ 2 ≤
      (⟪(u : UnitTorusL2), screenedOperator m τ hm hτ ((U y).operator p) u⟫_ℂ).re)
    (hCont : ∀ᵐ p ∂P, ContinuousAt (fun y ↦ (U y).operator p) x) :
    ContinuousAt (fun y ↦ physicalNormalizedMeanAtTime P m τ hm hτ (U y) f) x := by
  simpa only [nhdsWithin_univ, continuousWithinAt_univ] using
    continuousWithinAt_physicalNormalizedMeanAtTime_of_apply P m τ hm hτ U f Set.univ x
      (Set.mem_univ _) hc hD hBound (by simpa only [nhdsWithin_univ] using hGap) hCont

def physicalInsertedMeanPath {n : ℕ} (P : Measure Ω) (L m : ℝ) (hm : 0 < m) (q : Fin (n + 1) → ScreeningRadius)
    (U : ℝ → ScreeningPotentialSection Ω) (f : UnitTorusL2) (y : ℝ × ℝ) : ℝ :=
  let pre := (physicalScreeningOnProduct m hm (U y.1) (q ∘ Fin.castSucc)).reindex
    (Prod.fst ∘ screeningLastView) (measurable_fst.comp measurable_screeningLastView)
  let post := physicalScreeningOnProduct m hm (U y.1) q
  let b := q (Fin.last n)
  physicalNormalizedMeanAtTime (physicalScreeningProductLaw P L q) m (b.radius ^ 2) hm (sq_pos_of_pos b.radius_pos)
    (pre.subtractScaled (pre.subtractScaled post 1) y.2) f

theorem physicalInsertedMeanPath_zero (P : Measure Ω) [IsProbabilityMeasure P] (L m : ℝ) (hm : 0 < m)
    {n : ℕ} (q : Fin (n + 1) → ScreeningRadius) (U : ℝ → ScreeningPotentialSection Ω) (f : UnitTorusL2) (C : ℝ) :
    let b := q (Fin.last n)
    physicalInsertedMeanPath P L m hm q U f (C,0) =
      physicalNormalizedMeanAtTime (physicalScreeningProductLaw P L (q ∘ Fin.castSucc)) m (b.radius ^ 2) hm
        (sq_pos_of_pos b.radius_pos) (physicalScreeningOnProduct m hm (U C) (q ∘ Fin.castSucc)) f := by
  intro b
  let V := physicalScreeningOnProduct m hm (U C) (q ∘ Fin.castSucc)
  let μ := physicalScreeningProductLaw P L (q ∘ Fin.castSucc)
  let ν := poissonCandidates unitTorusMarkedCentreLaw (b.poissonRate L)
  letI : IsProbabilityMeasure ν := poissonCandidates_isProbabilityMeasure unitTorusMarkedCentreLaw _
  let K := cutoffGreen m (b.radius ^ 2) hm (sq_pos_of_pos b.radius_pos)
  let F p := (kernelPair (effectivePotential K (V.operator p)) f f).re
  have hF : Measurable F := Complex.continuous_re.measurable.comp (measurable_kernelPair
    (measurable_effectivePotential_total_apply V.operator V.bound_nonneg V.operator_norm_le V.operator_measurable
      m (b.radius ^ 2) hm (sq_pos_of_pos b.radius_pos)) f f)
  let G := Prod.fst ∘ (screeningLastView (Ω := Ω) (n := n))
  have hG : MeasurePreserving G (physicalScreeningProductLaw P L q) μ := by
    have h₀ : MeasurePreserving Prod.fst (μ.prod ν) μ := by
      refine ⟨measurable_fst,?_⟩
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    exact h₀.comp (measurePreserving_screeningLastView P L q)
  unfold physicalInsertedMeanPath physicalNormalizedMeanAtTime
  simp only [ScreeningPotentialSection.subtractScaled_operator, zero_smul, sub_zero, ScreeningPotentialSection.operator_reindex]
  change b.radius ^ 2 * (∫ p, F (G p) ∂physicalScreeningProductLaw P L q) = b.radius ^ 2 * ∫ p, F p ∂μ
  rw [← integral_map hG.measurable.aemeasurable hF.aestronglyMeasurable, hG.map_eq]

theorem physicalInsertedMeanPath_one (P : Measure Ω) (L m : ℝ) (hm : 0 < m)
    {n : ℕ} (q : Fin (n + 1) → ScreeningRadius) (U : ℝ → ScreeningPotentialSection Ω) (f : UnitTorusL2) (C : ℝ) :
    let b := q (Fin.last n)
    physicalInsertedMeanPath P L m hm q U f (C,1) =
      physicalNormalizedMeanAtTime (physicalScreeningProductLaw P L q) m (b.radius ^ 2) hm
        (sq_pos_of_pos b.radius_pos) (physicalScreeningOnProduct m hm (U C) q) f := by
  intro b
  simp only [physicalInsertedMeanPath, physicalNormalizedMeanAtTime,
    ScreeningPotentialSection.subtractScaled_operator, one_smul, sub_sub_cancel]
  rfl

set_option maxHeartbeats 850000 in
theorem physicalInsertedMeanPath_eq_physicalOneStepMean (P : Measure Ω) [IsProbabilityMeasure P] (L m : ℝ)
    (hm : 0 < m) {n : ℕ} (q : Fin (n + 1) → ScreeningRadius)
    (U : ℝ → ScreeningPotentialSection Ω) (f : UnitTorusDomain) (C v : ℝ) :
    let b := q (Fin.last n)
    physicalInsertedMeanPath P L m hm q U f (C,v) =
      physicalOneStepMean (physicalScreeningProductLaw P L (q ∘ Fin.castSucc)) m hm b
        (physicalScreeningOnProduct m hm (U C) (q ∘ Fin.castSucc)) L f v := by
  intro b
  let X := (Ω × (Fin n → UnitTorusCandidate)) × UnitTorusCandidate
  let V := physicalScreeningOnProduct m hm (U C) (q ∘ Fin.castSucc)
  let V₀ : ScreeningPotentialSection X := V.reindex Prod.fst measurable_fst
  let M := V₀.incrementSection m hm b Prod.snd measurable_snd
  let A := V₀.subtractScaled M v
  let K := cutoffGreen m (b.radius ^ 2) hm (sq_pos_of_pos b.radius_pos)
  let F (p : X) := (kernelPair (effectivePotential K (A.operator p)) f f).re
  have hF : Measurable F := Complex.continuous_re.measurable.comp (measurable_kernelPair
    (measurable_effectivePotential_total_apply A.operator A.bound_nonneg A.operator_norm_le A.operator_measurable
      m (b.radius ^ 2) hm (sq_pos_of_pos b.radius_pos)) f f)
  have hLaw := measurePreserving_screeningLastView P L q
  have hI : (∫ p, F (screeningLastView p) ∂physicalScreeningProductLaw P L q) =
      ∫ p, F p ∂(physicalScreeningProductLaw P L (q ∘ Fin.castSucc)).prod
        (poissonCandidates unitTorusMarkedCentreLaw (b.poissonRate L)) := by
    rw [← integral_map hLaw.measurable.aemeasurable hF.aestronglyMeasurable, hLaw.map_eq]
  let pre := V.reindex (Prod.fst ∘ screeningLastView) (measurable_fst.comp measurable_screeningLastView)
  let post := physicalScreeningOnProduct m hm (U C) q
  have hOp (p : Ω × (Fin (n + 1) → UnitTorusCandidate)) :
      (pre.subtractScaled (pre.subtractScaled post 1) v).operator p = A.operator (screeningLastView p) := by
    have h₀ : pre.operator p = V₀.operator (screeningLastView p) := by
      simp only [pre, V₀, ScreeningPotentialSection.operator_reindex, Function.comp_apply]
    have h₁ : post.operator p = V₀.operator (screeningLastView p) - M.operator (screeningLastView p) := by
      rw [show post.operator p = _ from physicalScreeningOnProduct_operator_last m hm (U C) q p,
        ScreeningPotentialSection.advance_operator]
    simp only [A, ScreeningPotentialSection.subtractScaled_operator, h₀, h₁, one_smul, sub_sub_cancel]
  unfold physicalInsertedMeanPath physicalNormalizedMeanAtTime physicalOneStepMean
  change b.radius ^ 2 * (∫ p, (kernelPair (effectivePotential K
    ((pre.subtractScaled (pre.subtractScaled post 1) v).operator p)) f f).re ∂physicalScreeningProductLaw P L q) = _
  simp_rw [hOp]
  simpa only [F, A, ScreeningPotentialSection.subtractScaled_operator, kernelPair] using
    congrArg (b.radius ^ 2 * ·) hI

set_option maxHeartbeats 1500000 in
theorem continuousWithinAt_physicalInsertedMeanPath (P : Measure Ω) [IsProbabilityMeasure P] (L m : ℝ) (hm : 0 < m)
    {n : ℕ} (q : Fin (n + 1) → ScreeningRadius) (f : UnitTorusL2)
    (S : Set (ℝ × ℝ)) (x : ℝ × ℝ) (hx : x ∈ S)
    {B : ℝ} (hB : 0 ≤ B) (strength ε : ℝ) (ξ : Ω → C(UnitTorus, ℂ)) (hξ : Measurable ξ)
    {c : ℝ} (hc : 0 < c)
    (hGap : ∀ᶠ y : ℝ × ℝ in 𝓝[S] x, ∀ᵐ p ∂physicalScreeningProductLaw P L q,
      let U := clampedScreeningInitial hB strength ε y.1 ξ hξ
      let pre := (physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc)).reindex
        (Prod.fst ∘ screeningLastView) (measurable_fst.comp measurable_screeningLastView)
      let post := physicalScreeningOnProduct m hm U q
      let b := q (Fin.last n)
      ∀ u : UnitTorusDomain, c * ‖(u : UnitTorusL2)‖ ^ 2 ≤
        (⟪(u : UnitTorusL2), screenedOperator m (b.radius ^ 2) hm (sq_pos_of_pos b.radius_pos)
          ((pre.subtractScaled (pre.subtractScaled post 1) y.2).operator p) u⟫_ℂ).re) :
    ContinuousWithinAt (physicalInsertedMeanPath P L m hm q (fun C ↦ clampedScreeningInitial hB strength ε C ξ hξ) f) S x := by
  let μ := physicalScreeningProductLaw P L q
  let μ₀ := physicalScreeningProductLaw P L (q ∘ Fin.castSucc)
  let T (C : ℝ) := clampedScreeningInitial hB strength ε C ξ hξ
  let post (C : ℝ) := physicalScreeningOnProduct m hm (T C) q
  let Q : (Ω × (Fin (n + 1) → UnitTorusCandidate)) → (Ω × (Fin n → UnitTorusCandidate)) :=
    Prod.fst ∘ screeningLastView
  have hQm : Measurable Q := measurable_fst.comp measurable_screeningLastView
  let pre (C : ℝ) := (physicalScreeningOnProduct m hm (T C) (q ∘ Fin.castSucc)).reindex Q hQm
  let U (y : ℝ × ℝ) := (pre y.1).subtractScaled ((pre y.1).subtractScaled (post y.1) 1) y.2
  let b := q (Fin.last n)
  have hQ : MeasurePreserving Q μ μ₀ := by
    let ν := poissonCandidates unitTorusMarkedCentreLaw (b.poissonRate L)
    letI : IsProbabilityMeasure ν := poissonCandidates_isProbabilityMeasure unitTorusMarkedCentreLaw _
    have hF : MeasurePreserving Prod.fst (μ₀.prod ν) μ₀ := by
      refine ⟨measurable_fst,?_⟩
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    exact hF.comp (measurePreserving_screeningLastView P L q)
  have hPre := physicalScreeningProductLaw_clamped_operator_eventually_counterterm P L m hm x.1 hB strength ε ξ hξ
    (q ∘ Fin.castSucc)
  have hPost := physicalScreeningProductLaw_clamped_operator_eventually_counterterm P L m hm x.1 hB strength ε ξ hξ q
  have hCont : ∀ᵐ p ∂μ, ContinuousAt (fun y ↦ (U y).operator p) x := by
    filter_upwards [hQ.quasiMeasurePreserving.ae hPre, hPost] with p hp₀ hp₁
    let K (y : ℝ × ℝ) : UnitTorusOperator := ((y.1 - x.1 : ℝ) : ℂ) • 1
    have hK : Continuous K := (Complex.continuous_ofReal.comp (continuous_fst.sub continuous_const)).smul continuous_const
    have hAffine (y : ℝ × ℝ) (h₀ : (pre y.1).operator p = (pre x.1).operator p - K y)
        (h₁ : (post y.1).operator p = (post x.1).operator p - K y) :
        (U y).operator p = ((pre x.1).operator p - K y) -
          y.2 • (((pre x.1).operator p - K y) - ((post x.1).operator p - K y)) := by
      simp only [U, ScreeningPotentialSection.subtractScaled_operator, one_smul, h₀, h₁]
    let A (y : ℝ × ℝ) := ((pre x.1).operator p - K y) -
      y.2 • (((pre x.1).operator p - K y) - ((post x.1).operator p - K y))
    have hA : Continuous A := (continuous_const.sub hK).sub
      (continuous_snd.smul ((continuous_const.sub hK).sub (continuous_const.sub hK)))
    have hAx : (U x).operator p = A x := hAffine x (by simp [K]) (by simp [K])
    rw [ContinuousAt, hAx]
    apply hA.continuousAt.tendsto.congr'
    filter_upwards [(continuous_fst.tendsto x).eventually hp₀, (continuous_fst.tendsto x).eventually hp₁]
      with y h₀ h₁
    exact (hAffine y (by simpa only [pre, ScreeningPotentialSection.operator_reindex, K] using h₀) h₁).symm
  let S₀ := ((screeningProductSteps (Ω := Ω) (q ∘ Fin.castSucc)).map fun a ↦ 2 * a.radius.radius⁻¹ ^ 2).sum
  let S₁ := ((screeningProductSteps (Ω := Ω) q).map fun a ↦ 2 * a.radius.radius⁻¹ ^ 2).sum
  let D₀ := B / ε ^ 2 + (|x.1| + 1) + S₀
  let D₁ := B / ε ^ 2 + (|x.1| + 1) + S₁
  let D := D₀ + (|x.2| + 1) * (D₀ + D₁)
  have preBound (C : ℝ) : (pre C).bound = B / ε ^ 2 + |C| + S₀ := by
    unfold pre ScreeningPotentialSection.reindex
    rw [physicalScreeningOnProduct_eq_path, physicalScreeningPath_bound]
    rfl
  have postBound (C : ℝ) : (post C).bound = B / ε ^ 2 + |C| + S₁ := by
    unfold post
    rw [physicalScreeningOnProduct_eq_path, physicalScreeningPath_bound]
    rfl
  have hD₀ : 0 ≤ D₀ := (pre x.1).bound_nonneg.trans (by rw [preBound]; dsimp only [D₀]; linarith)
  have hD₁ : 0 ≤ D₁ := (post x.1).bound_nonneg.trans (by rw [postBound]; dsimp only [D₁]; linarith)
  have hD : 0 ≤ D := add_nonneg hD₀ (mul_nonneg (by positivity) (add_nonneg hD₀ hD₁))
  have hBound : ∀ᶠ y : ℝ × ℝ in 𝓝 x, ∀ p, ‖(U y).operator p‖ ≤ D := by
    have h₀ := continuous_fst.abs.continuousAt.eventually_lt (continuousAt_const (y := |x.1| + 1))
      (lt_add_of_pos_right _ zero_lt_one)
    have h₁ := continuous_snd.abs.continuousAt.eventually_lt (continuousAt_const (y := |x.2| + 1))
      (lt_add_of_pos_right _ zero_lt_one)
    filter_upwards [h₀,h₁] with y hy₀ hy₁
    intro p
    have h₀' : (pre y.1).bound ≤ D₀ := by rw [preBound]; dsimp only [D₀]; linarith only [hy₀.le]
    have h₁' : (post y.1).bound ≤ D₁ := by rw [postBound]; dsimp only [D₁]; linarith only [hy₀.le]
    refine ((U y).operator_norm_le p).trans ?_
    change (pre y.1).bound + |y.2| * ((pre y.1).bound + |(1 : ℝ)| * (post y.1).bound) ≤ D
    rw [abs_one, one_mul]
    exact add_le_add h₀' (mul_le_mul hy₁.le (add_le_add h₀' h₁')
      (add_nonneg (pre y.1).bound_nonneg (post y.1).bound_nonneg) (by positivity))
  exact continuousWithinAt_physicalNormalizedMeanAtTime_of_apply μ m (b.radius ^ 2) hm (sq_pos_of_pos b.radius_pos)
    U f S x hx hc hD hBound hGap hCont

theorem continuousAt_physicalInsertedMeanPath (P : Measure Ω) [IsProbabilityMeasure P] (L m : ℝ) (hm : 0 < m)
    {n : ℕ} (q : Fin (n + 1) → ScreeningRadius) (f : UnitTorusL2) (x : ℝ × ℝ)
    {B : ℝ} (hB : 0 ≤ B) (strength ε : ℝ) (ξ : Ω → C(UnitTorus, ℂ)) (hξ : Measurable ξ)
    {c : ℝ} (hc : 0 < c)
    (hGap : ∀ᶠ y : ℝ × ℝ in 𝓝 x, ∀ᵐ p ∂physicalScreeningProductLaw P L q,
      let U := clampedScreeningInitial hB strength ε y.1 ξ hξ
      let pre := (physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc)).reindex
        (Prod.fst ∘ screeningLastView) (measurable_fst.comp measurable_screeningLastView)
      let post := physicalScreeningOnProduct m hm U q
      let b := q (Fin.last n)
      ∀ u : UnitTorusDomain, c * ‖(u : UnitTorusL2)‖ ^ 2 ≤
        (⟪(u : UnitTorusL2), screenedOperator m (b.radius ^ 2) hm (sq_pos_of_pos b.radius_pos)
          ((pre.subtractScaled (pre.subtractScaled post 1) y.2).operator p) u⟫_ℂ).re) :
    ContinuousAt (physicalInsertedMeanPath P L m hm q (fun C ↦ clampedScreeningInitial hB strength ε C ξ hξ) f) x := by
  simpa only [nhdsWithin_univ, continuousWithinAt_univ] using
    continuousWithinAt_physicalInsertedMeanPath P L m hm q f Set.univ x (Set.mem_univ _)
      hB strength ε ξ hξ hc (by simpa only [nhdsWithin_univ] using hGap)

end FixedMass
