import FixedMass.ScreeningJumpBudget
import FixedMass.ScreeningRareSupport
import FixedMass.ScreeningJumpFlowAE

/-! The v9 mean derivative bound at a physical modification, with the
exact screen-support probability from the fresh marked Poisson draw. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000 in
theorem physical_jump_rate_of_local_energy_and_oneCentre_rarity
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω)
    (L B rate C N : ℝ) (hB : 0 ≤ B) (hδ : 0 < q.delta)
    (hWidth : q.width = B * q.radius) (hWide : q.radius ≤ q.width / 16) (hSmall : q.width ≤ 8)
    (z : I → UnitTorus) (hCover : ∀ x, ∃ i, x ∈ Metric.closedBall (z i) (q.radius / 2))
    (hCount : q.radius ^ 4 * (Fintype.card I : ℝ) ≤ N)
    (hRare : ∀ x, P {ω | screeningEnergy m hm q U ω x < 5 * q.delta} ≤
      ENNReal.ofReal (Real.exp (-(rate * L))))
    (u : Ω × UnitTorusCandidate → UnitTorusL2)
    (hEnergy : ∀ p i, (∫ x in Metric.closedBall (z i) (q.radius / 2), ‖u p x‖ ^ 2) ≤ (C * q.radius ^ 2) ^ 2) :
    let μ := P.prod (poissonCandidates unitTorusMarkedCentreLaw (q.poissonRate L))
    let a (p : Ω × UnitTorusCandidate) (x : UnitTorus) :=
      physicalScreeningIncrement m hm q (U.reindex Prod.fst measurable_fst) Prod.snd (p, x)
    ∀ (mean : ℝ → ℝ) (v : ℝ),
      AEStronglyMeasurable (fun p ↦ ∫ x, a p x * ‖u p x‖ ^ 2) μ →
      HasDerivAt mean (-(q.radius ^ 2 * ∫ p, (∫ x, a p x * ‖u p x‖ ^ 2) ∂μ)) v →
      |deriv mean v| ≤ 2 * C ^ 2 * N * (((2 * (1 + 2 * B)) ^ 4 * L ^ 2) * Real.exp (-(rate * L)) +
        Real.exp (-((B / 8) ^ 4 * L ^ 2))) := by
  intro μ a mean v hMeas hDeriv
  let Q (i : I) := Metric.closedBall (z i) (q.radius / 2)
  let E (i : I) := screeningCellException m hm q U (z i) q.radius
  let V := (U.reindex Prod.fst measurable_fst).incrementSection m hm q Prod.snd measurable_snd
  let bound := ((2 * (1 + 2 * B)) ^ 4 * L ^ 2) * Real.exp (-(rate * L)) + Real.exp (-((B / 8) ^ 4 * L ^ 2))
  letI : IsProbabilityMeasure (poissonCandidates unitTorusMarkedCentreLaw (q.poissonRate L)) :=
    poissonCandidates_isProbabilityMeasure unitTorusMarkedCentreLaw (q.poissonRate L)
  have hE (i : I) : MeasurableSet (E i) := measurableSet_screeningCellException m hm q U (z i) q.radius
  have ha (p : Ω × UnitTorusCandidate) : Measurable (a p) :=
    V.measurable_value.comp (measurable_const.prodMk measurable_id)
  have hA (p : Ω × UnitTorusCandidate) (x : UnitTorus) : a p x ∈ Icc 0 (2 * q.radius⁻¹ ^ 2) := by
    have h₀ : 0 ≤ a p x := by dsimp only [a, physicalScreeningIncrement]; exact addScreeningPotential_nonneg ..
    refine ⟨h₀, ?_⟩
    have h := V.abs_le_bound (p, x)
    change |a p x| ≤ 2 * q.radius⁻¹ ^ 2 at h
    rwa [abs_of_nonneg h₀] at h
  have hSupp (i : I) (p : Ω × UnitTorusCandidate) (hp : p ∉ E i) (x : UnitTorus) (hx : x ∈ Q i) : a p x = 0 := by
    by_contra hn
    apply hp
    exact topologicalSupport_physicalScreeningIncrement_mem_cellException m hm q U hδ (z i) hWide p hx
      (subset_closure hn)
  have hJ := norm_screening_mean_derivative_le_cover μ q.radius_pos Q
    (fun _ ↦ Metric.isClosed_closedBall.measurableSet) hCover E hE a ha hA u hSupp hEnergy hMeas mean hDeriv
  have hEach (i : I) : μ.real (E i) ≤ bound := by
    have h := measure_screeningCellException_radius_le P m hm q U L B (z i)
      (ENNReal.ofReal (Real.exp (-(rate * L)))) hB hWidth hSmall (fun x _ ↦ hRare x)
    have h₀ : 0 ≤ (2 * (1 + 2 * B)) ^ 4 * L ^ 2 := by positivity
    rw [← ENNReal.ofReal_mul h₀, ← ENNReal.ofReal_add (mul_nonneg h₀ (Real.exp_pos _).le) (Real.exp_pos _).le] at h
    have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rw [ENNReal.toReal_ofReal (by positivity)] at hReal
    exact hReal
  have hSum : (∑ i, μ.real (E i)) ≤ (Fintype.card I : ℝ) * bound := by
    refine (Finset.sum_le_sum fun i _ ↦ hEach i).trans_eq ?_
    simp
  calc
    _ ≤ 2 * C ^ 2 * q.radius ^ 4 * ∑ i, μ.real (E i) := hJ
    _ ≤ 2 * C ^ 2 * q.radius ^ 4 * ((Fintype.card I : ℝ) * bound) :=
      mul_le_mul_of_nonneg_left hSum (by positivity)
    _ = (2 * C ^ 2) * (q.radius ^ 4 * (Fintype.card I : ℝ)) * bound := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCount (by positivity)) (by dsimp [bound]; positivity)

theorem ScreeningPotentialSection.re_inner_operator {Ω : Type*} [MeasurableSpace Ω]
    (U : ScreeningPotentialSection Ω) (p : Ω) (u : UnitTorusL2) :
    (⟪u, U.operator p u⟫_ℂ).re = ∫ x, U.value (p, x) * ‖u x‖ ^ 2 := by
  unfold ScreeningPotentialSection.operator
  exact real_inner_boundedTorusMultiplication _ _ u

def physicalOneStepMean {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω) (L : ℝ)
    (f : UnitTorusDomain) (v : ℝ) : ℝ :=
  let U₀ : ScreeningPotentialSection (Ω × UnitTorusCandidate) := U.reindex Prod.fst measurable_fst
  let M := U₀.incrementSection m hm q Prod.snd measurable_snd
  let τ := q.radius ^ 2
  let K := cutoffGreen m τ hm (sq_pos_of_pos q.radius_pos)
  τ * ∫ p, (⟪(f : UnitTorusL2), effectivePotential K (U₀.operator p - v • M.operator p) f⟫_ℂ).re
    ∂(P.prod (poissonCandidates unitTorusMarkedCentreLaw (q.poissonRate L)))

def physicalOneStepResponse {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω)
    (f : UnitTorusDomain) (v : ℝ) (p : Ω × UnitTorusCandidate) : UnitTorusL2 :=
  let U₀ : ScreeningPotentialSection (Ω × UnitTorusCandidate) := U.reindex Prod.fst measurable_fst
  let M := U₀.incrementSection m hm q Prod.snd measurable_snd
  let τ := q.radius ^ 2
  let hτ := sq_pos_of_pos q.radius_pos
  screenedInverse m τ hm hτ (U₀.operator p - v • M.operator p) (regularizedFree m τ hm hτ f)

set_option maxHeartbeats 850000 in
theorem physicalOneStepMean_hasDerivAt_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : ℝ) (hm : 0 < m) (q : ScreeningRadius)
    (U : ScreeningPotentialSection Ω) (L : ℝ) (f : UnitTorusDomain) {c v δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hGap : ∀ᵐ p : Ω × UnitTorusCandidate
      ∂(P.prod (poissonCandidates unitTorusMarkedCentreLaw (q.poissonRate L))),
      ∀ t ∈ Metric.ball v δ, ∀ (u : UnitTorusDomain),
      let U₀ : ScreeningPotentialSection (Ω × UnitTorusCandidate) := U.reindex Prod.fst measurable_fst
      let M := U₀.incrementSection m hm q Prod.snd measurable_snd
      c * ‖(u : UnitTorusL2)‖ ^ 2 ≤
        (⟪(u : UnitTorusL2), screenedOperator m (q.radius ^ 2) hm (sq_pos_of_pos q.radius_pos)
          (U₀.operator p - t • M.operator p) u⟫_ℂ).re) :
    let μ := P.prod (poissonCandidates unitTorusMarkedCentreLaw (q.poissonRate L))
    let a (p : Ω × UnitTorusCandidate) (x : UnitTorus) :=
      physicalScreeningIncrement m hm q (U.reindex Prod.fst measurable_fst) Prod.snd (p, x)
    let w := physicalOneStepResponse m hm q U f v
    AEStronglyMeasurable (fun p ↦ ∫ x, a p x * ‖w p x‖ ^ 2) μ ∧
      HasDerivAt (physicalOneStepMean P m hm q U L f)
        (-(q.radius ^ 2 * ∫ p, (∫ x, a p x * ‖w p x‖ ^ 2) ∂μ)) v := by
  intro μ a w
  let U₀ : ScreeningPotentialSection (Ω × UnitTorusCandidate) := U.reindex Prod.fst measurable_fst
  let M := U₀.incrementSection m hm q Prod.snd measurable_snd
  let W (t : ℝ) (p : Ω × UnitTorusCandidate) := U₀.operator p - t • M.operator p
  let b := U₀.bound + (|v| + δ) * M.bound
  have hb : 0 ≤ b := add_nonneg U₀.bound_nonneg (mul_nonneg (by positivity) M.bound_nonneg)
  letI : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
  letI : IsProbabilityMeasure (poissonCandidates unitTorusMarkedCentreLaw (q.poissonRate L)) :=
    poissonCandidates_isProbabilityMeasure unitTorusMarkedCentreLaw (q.poissonRate L)
  have hMeas (t : ℝ) (u : UnitTorusL2) : Measurable (fun p ↦ W t p u) := by
    change Measurable (fun p ↦ U₀.operator p u - t • M.operator p u)
    exact (U₀.operator_measurable u).sub (measurable_const.smul (M.operator_measurable u))
  have hNorm (t : ℝ) (ht : t ∈ Metric.ball v δ) (p : Ω × UnitTorusCandidate) : ‖W t p‖ ≤ b := by
    have ht' : |t| ≤ |v| + δ := by
      have h := abs_add (t - v) v
      rw [sub_add_cancel] at h
      exact h.trans (by linarith only [show |t - v| < δ from by simpa [Metric.mem_ball, Real.dist_eq] using ht])
    refine (norm_sub_le _ _).trans (add_le_add (U₀.operator_norm_le p) ?_)
    refine (ContinuousLinearMap.opNorm_smul_le t (M.operator p)).trans ?_
    rw [Real.norm_eq_abs]
    exact mul_le_mul ht' (M.operator_norm_le p) (norm_nonneg _) (by positivity)
  have hSym (t : ℝ) (p : Ω × UnitTorusCandidate) (u z : UnitTorusL2) :
      ⟪W t p u,z⟫_ℂ = ⟪u,W t p z⟫_ℂ := by
    change ⟪U₀.operator p u - (t : ℂ) • M.operator p u,z⟫_ℂ =
      ⟪u,U₀.operator p z - (t : ℂ) • M.operator p z⟫_ℂ
    rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      U₀.operator_inner_symmetric p, M.operator_inner_symmetric p]
  have hDeriv := expected_screened_mean_screening_derivative_ae μ hm (sq_pos_of_pos q.radius_pos) hc hb hδ
    U₀.operator M.operator f hMeas M.operator_measurable M.operator_norm_le hNorm (fun t _ ↦ hSym t) hGap
  have hDensity (p : Ω × UnitTorusCandidate) : (⟪w p, M.operator p (w p)⟫_ℂ).re = ∫ x, a p x * ‖w p x‖ ^ 2 :=
    M.re_inner_operator p (w p)
  have hR := measurable_screenedInverse_of_apply (W v) hb (hNorm v (Metric.mem_ball_self hδ))
    (hMeas v) m (q.radius ^ 2) hm (sq_pos_of_pos q.radius_pos)
  have hw : Measurable w := hR.apply_continuousLinearMap (regularizedFree m (q.radius ^ 2) hm (sq_pos_of_pos q.radius_pos) f)
  have hPair : Continuous (fun z : UnitTorusL2 × UnitTorusL2 ↦ (⟪z.1,z.2⟫_ℂ).re) :=
    Complex.continuous_re.comp (continuous_fst.inner continuous_snd)
  have hDensityMeas := hPair.measurable.comp (hw.prodMk
    (measurable_operator_apply_random M.operator M.operator_measurable hw))
  refine ⟨?_, ?_⟩
  · simp_rw [← hDensity]
    exact hDensityMeas.aestronglyMeasurable
  · change HasDerivAt (fun t ↦ q.radius ^ 2 * ∫ p,
      (⟪(f : UnitTorusL2), effectivePotential (cutoffGreen m (q.radius ^ 2) hm (sq_pos_of_pos q.radius_pos))
        (U₀.operator p - t • M.operator p) (f : UnitTorusL2)⟫_ℂ).re ∂μ) _ v
    simp_rw [← hDensity]
    exact hDeriv

theorem physicalOneStepMean_hasDerivAt {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : ℝ) (hm : 0 < m) (q : ScreeningRadius)
    (U : ScreeningPotentialSection Ω) (L : ℝ) (f : UnitTorusDomain) {c v δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hGap : ∀ t ∈ Metric.ball v δ, ∀ (p : Ω × UnitTorusCandidate) (u : UnitTorusDomain),
      let U₀ : ScreeningPotentialSection (Ω × UnitTorusCandidate) := U.reindex Prod.fst measurable_fst
      let M := U₀.incrementSection m hm q Prod.snd measurable_snd
      c * ‖(u : UnitTorusL2)‖ ^ 2 ≤
        (⟪(u : UnitTorusL2), screenedOperator m (q.radius ^ 2) hm (sq_pos_of_pos q.radius_pos)
          (U₀.operator p - t • M.operator p) u⟫_ℂ).re) :
    let μ := P.prod (poissonCandidates unitTorusMarkedCentreLaw (q.poissonRate L))
    let a (p : Ω × UnitTorusCandidate) (x : UnitTorus) :=
      physicalScreeningIncrement m hm q (U.reindex Prod.fst measurable_fst) Prod.snd (p, x)
    let w := physicalOneStepResponse m hm q U f v
    AEStronglyMeasurable (fun p ↦ ∫ x, a p x * ‖w p x‖ ^ 2) μ ∧
      HasDerivAt (physicalOneStepMean P m hm q U L f)
        (-(q.radius ^ 2 * ∫ p, (∫ x, a p x * ‖w p x‖ ^ 2) ∂μ)) v :=
  physicalOneStepMean_hasDerivAt_ae P m hm q U L f hc hδ
    (Filter.Eventually.of_forall fun p t ht ↦ hGap t ht p)

theorem physicalOneStepMean_deriv_bound {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : ℝ) (hm : 0 < m) (q : ScreeningRadius)
    (U : ScreeningPotentialSection Ω) (L B rate C N : ℝ) (f : UnitTorusDomain) {c v δ : ℝ}
    (hc : 0 < c) (hδ : 0 < δ) (hB : 0 ≤ B) (hδScreen : 0 < q.delta)
    (hWidth : q.width = B * q.radius) (hWide : q.radius ≤ q.width / 16) (hSmall : q.width ≤ 8)
    (z : I → UnitTorus) (hCover : ∀ x, ∃ i, x ∈ Metric.closedBall (z i) (q.radius / 2))
    (hCount : q.radius ^ 4 * (Fintype.card I : ℝ) ≤ N)
    (hRare : ∀ x, P {ω | screeningEnergy m hm q U ω x < 5 * q.delta} ≤ ENNReal.ofReal (Real.exp (-(rate * L))))
    (hGap : ∀ t ∈ Metric.ball v δ, ∀ (p : Ω × UnitTorusCandidate) (u : UnitTorusDomain),
      let U₀ : ScreeningPotentialSection (Ω × UnitTorusCandidate) := U.reindex Prod.fst measurable_fst
      let M := U₀.incrementSection m hm q Prod.snd measurable_snd
      c * ‖(u : UnitTorusL2)‖ ^ 2 ≤
        (⟪(u : UnitTorusL2), screenedOperator m (q.radius ^ 2) hm (sq_pos_of_pos q.radius_pos)
          (U₀.operator p - t • M.operator p) u⟫_ℂ).re)
    (hEnergy : ∀ p i, (∫ x in Metric.closedBall (z i) (q.radius / 2),
      ‖physicalOneStepResponse m hm q U f v p x‖ ^ 2) ≤ (C * q.radius ^ 2) ^ 2) :
    |deriv (physicalOneStepMean P m hm q U L f) v| ≤
      2 * C ^ 2 * N * (((2 * (1 + 2 * B)) ^ 4 * L ^ 2) * Real.exp (-(rate * L)) +
        Real.exp (-((B / 8) ^ 4 * L ^ 2))) := by
  obtain ⟨hMeas, hDeriv⟩ := physicalOneStepMean_hasDerivAt P m hm q U L f hc hδ hGap
  exact physical_jump_rate_of_local_energy_and_oneCentre_rarity P m hm q U L B rate C N hB hδScreen
    hWidth hWide hSmall z hCover hCount hRare (physicalOneStepResponse m hm q U f v) hEnergy
    (physicalOneStepMean P m hm q U L f) v hMeas hDeriv

set_option maxHeartbeats 1000000 in
theorem physicalOneStepMean_deriv_bound_ae {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : ℝ) (hm : 0 < m) (q : ScreeningRadius)
    (U : ScreeningPotentialSection Ω) (L B rate C N : ℝ) (f : UnitTorusDomain) {c v δ : ℝ}
    (hc : 0 < c) (hδ : 0 < δ) (hB : 0 ≤ B) (hδScreen : 0 < q.delta)
    (hWidth : q.width = B * q.radius) (hWide : q.radius ≤ q.width / 16) (hSmall : q.width ≤ 8)
    (z : I → UnitTorus) (hCover : ∀ x, ∃ i, x ∈ Metric.closedBall (z i) (q.radius / 2))
    (hCount : q.radius ^ 4 * (Fintype.card I : ℝ) ≤ N)
    (hRare : ∀ x, P {ω | screeningEnergy m hm q U ω x < 5 * q.delta} ≤
      ENNReal.ofReal (Real.exp (-(rate * L))))
    (hGap : ∀ᵐ p : Ω × UnitTorusCandidate
      ∂(P.prod (poissonCandidates unitTorusMarkedCentreLaw (q.poissonRate L))),
      ∀ t ∈ Metric.ball v δ, ∀ (u : UnitTorusDomain),
      let U₀ : ScreeningPotentialSection (Ω × UnitTorusCandidate) := U.reindex Prod.fst measurable_fst
      let M := U₀.incrementSection m hm q Prod.snd measurable_snd
      c * ‖(u : UnitTorusL2)‖ ^ 2 ≤
        (⟪(u : UnitTorusL2), screenedOperator m (q.radius ^ 2) hm (sq_pos_of_pos q.radius_pos)
          (U₀.operator p - t • M.operator p) u⟫_ℂ).re)
    (hEnergy : ∀ᵐ p ∂(P.prod (poissonCandidates unitTorusMarkedCentreLaw (q.poissonRate L))),
      ∀ i, (∫ x in Metric.closedBall (z i) (q.radius / 2),
      ‖physicalOneStepResponse m hm q U f v p x‖ ^ 2) ≤ (C * q.radius ^ 2) ^ 2) :
    |deriv (physicalOneStepMean P m hm q U L f) v| ≤
      2 * C ^ 2 * N * (((2 * (1 + 2 * B)) ^ 4 * L ^ 2) * Real.exp (-(rate * L)) +
        Real.exp (-((B / 8) ^ 4 * L ^ 2))) := by
  classical
  let μ := P.prod (poissonCandidates unitTorusMarkedCentreLaw (q.poissonRate L))
  let a (p : Ω × UnitTorusCandidate) (x : UnitTorus) :=
    physicalScreeningIncrement m hm q (U.reindex Prod.fst measurable_fst) Prod.snd (p, x)
  let w := physicalOneStepResponse m hm q U f v
  obtain ⟨hMeas, hDeriv⟩ := physicalOneStepMean_hasDerivAt_ae P m hm q U L f hc hδ hGap
  obtain ⟨E,_,hFull,hLocal⟩ := exists_measurable_full_subset_of_ae hEnergy
  let u (p : Ω × UnitTorusCandidate) : UnitTorusL2 := if p ∈ E then w p else 0
  have hU (p : Ω × UnitTorusCandidate) (i : I) :
      (∫ x in Metric.closedBall (z i) (q.radius / 2), ‖u p x‖ ^ 2) ≤ (C * q.radius ^ 2) ^ 2 := by
    by_cases hp : p ∈ E
    · simpa only [u,if_pos hp] using hLocal p hp i
    · rw [show u p = 0 from if_neg hp]
      have hZero : (fun x : UnitTorus ↦ ‖(0 : UnitTorusL2) x‖ ^ 2) =ᵐ[
          volume.restrict (Metric.closedBall (z i) (q.radius / 2))] (fun _ ↦ (0 : ℝ)) := by
        have hCoe : ⇑(0 : UnitTorusL2) =ᵐ[(volume : Measure UnitTorus)]
            (fun _ : UnitTorus ↦ (0 : ℂ)) := Lp.coeFn_zero _ _ _
        apply (ae_restrict_of_ae hCoe).mono
        intro x hx
        change ‖(0 : UnitTorusL2) x‖ ^ 2 = (0 : ℝ)
        change (0 : UnitTorusL2) x = 0 at hx
        rw [hx,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)]
      rw [integral_congr_ae hZero,integral_zero]
      exact sq_nonneg _
  have hDensity : (fun p ↦ ∫ x, a p x * ‖w p x‖ ^ 2) =ᵐ[μ]
      (fun p ↦ ∫ x, a p x * ‖u p x‖ ^ 2) := by
    filter_upwards [hFull] with p hp
    change (∫ x, a p x * ‖w p x‖ ^ 2) = ∫ x, a p x * ‖u p x‖ ^ 2
    rw [show u p = w p from if_pos hp]
  have hMeas' : AEStronglyMeasurable (fun p ↦ ∫ x, a p x * ‖u p x‖ ^ 2) μ :=
    hMeas.congr hDensity
  have hDeriv' : HasDerivAt (physicalOneStepMean P m hm q U L f)
      (-(q.radius ^ 2 * ∫ p, (∫ x, a p x * ‖u p x‖ ^ 2) ∂μ)) v := by
    rw [← integral_congr_ae hDensity]
    exact hDeriv
  exact physical_jump_rate_of_local_energy_and_oneCentre_rarity P m hm q U L B rate C N hB hδScreen
    hWidth hWide hSmall z hCover hCount hRare u hU
    (physicalOneStepMean P m hm q U L f) v hMeas' hDeriv'

end FixedMass
