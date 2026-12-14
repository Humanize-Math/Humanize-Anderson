import FixedMass.ScreeningGridComponents
import FixedMass.PhysicalJumpRate

/-! The screened gap controls the actual constant response in the
mean derivative, including the scale-cube cover in v9, §9.1. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω]

def ScreeningPotentialSection.subtractScaled (U V : ScreeningPotentialSection Ω) (θ : ℝ) :
    ScreeningPotentialSection Ω where
  value p := U.value p - θ * V.value p
  measurable_value := U.measurable_value.sub (measurable_const.mul V.measurable_value)
  bound := U.bound + |θ| * V.bound
  bound_nonneg := add_nonneg U.bound_nonneg (mul_nonneg (abs_nonneg _) V.bound_nonneg)
  abs_le_bound p := (abs_sub _ _).trans (add_le_add (U.abs_le_bound p) (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (V.abs_le_bound p) (abs_nonneg _)))

theorem ScreeningPotentialSection.subtractScaled_operator (U V : ScreeningPotentialSection Ω) (θ : ℝ) (p : Ω) :
    (U.subtractScaled V θ).operator p = U.operator p - θ • V.operator p := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  let g := U.operator p f
  let h := V.operator p f
  have hSub : ⇑(g - θ • h) =ᵐ[(volume : Measure UnitTorus)] fun x ↦ g x - θ • h x := by
    filter_upwards [Lp.coeFn_sub g (θ • h), Lp.coeFn_smul θ h] with x h₁ h₂
    rw [h₁, Pi.sub_apply, h₂, Pi.smul_apply]
  filter_upwards [(U.subtractScaled V θ).operator_coe p f, U.operator_coe p f, V.operator_coe p f, hSub]
    with x h₁ h₂ h₃ h₄
  change ((U.subtractScaled V θ).operator p f) x = (g - θ • h) x
  rw [h₁, h₄, show g x = _ from h₂, show h x = _ from h₃]
  change ((U.value (p,x) - θ * V.value (p,x) : ℝ) : ℂ) * f x =
    (U.value (p,x) : ℂ) * f x - (θ : ℂ) * ((V.value (p,x) : ℂ) * f x)
  push_cast
  ring

theorem restrictedTorusL2_norm_sq {E : Set UnitTorus} (hE : MeasurableSet E) (u : UnitTorusL2) :
    ‖restrictedTorusL2 E hE u‖ ^ 2 = ∫ x in E, ‖u x‖ ^ 2 := by
  rw [← complexL2_integral_norm_sq, ← integral_indicator hE]
  have hR : ⇑(restrictedTorusL2 E hE u) =ᵐ[(volume : Measure UnitTorus)] E.indicator u := MemLp.coeFn_toLp _
  apply integral_congr_ae
  filter_upwards [hR] with x hx
  rw [hx]
  by_cases h : x ∈ E
  · rw [indicator_of_mem h, indicator_of_mem h]
  · rw [indicator_of_not_mem h, indicator_of_not_mem h, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]

set_option maxHeartbeats 850000 in
theorem exists_physicalOneStepMean_constant_deriv_bound_ae {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (q : ScreeningRadius) (U : ScreeningPotentialSection Ω) (L B rate : ℝ),
      0 ≤ B → 0 < q.delta → q.width = B * q.radius → q.radius ≤ q.width / 16 → q.width ≤ 8 →
      q.radius ≤ 1 → 2 * Real.pi * q.radius ≤ 1 →
      (∀ x, P {ω | screeningEnergy m hm q U ω x < 5 * q.delta} ≤ ENNReal.ofReal (Real.exp (-(rate * L)))) →
      ∀ {v η : ℝ}, 0 < η →
        (∀ᵐ p : Ω × UnitTorusCandidate ∂(P.prod (poissonCandidates unitTorusMarkedCentreLaw (q.poissonRate L))),
          ∀ t ∈ Metric.ball v η,
          let U₀ : ScreeningPotentialSection (Ω × UnitTorusCandidate) := U.reindex Prod.fst measurable_fst
          let M := U₀.incrementSection m hm q Prod.snd measurable_snd
          physicalScreeningGapAt m hm q.radius_pos δ ((U₀.subtractScaled M t).operator p)) →
        |deriv (physicalOneStepMean P m hm q U L unitTorusConstantDomain) v| ≤
          C * (((2 * (1 + 2 * B)) ^ 4 * L ^ 2) * Real.exp (-(rate * L)) +
            Real.exp (-((B / 8) ^ 4 * L ^ 2))) := by
  obtain ⟨A,hA,hEnergy⟩ := exists_norm_screenedInverse_constant_response_le hm hδ
  refine ⟨2 * A ^ 2 * 81, by positivity, ?_⟩
  intro Ω _ P _ q U L B rate hB hδScreen hWidth hWide hSmall hr₁ hStep hRare v η hη hGap
  let r := q.radius
  have hr : 0 < r := q.radius_pos
  let N := ⌈2 / r⌉₊
  let centre := unitScreeningGridCentre N
  have hNlo : 2 / r ≤ (N : ℝ) := Nat.le_ceil _
  have hNpos : 0 < (N : ℝ) := (div_pos (by norm_num) hr).trans_le hNlo
  have hN : 0 < N := by exact_mod_cast hNpos
  have hCover (x : UnitTorus) : ∃ i, x ∈ Metric.closedBall (centre i) (r / 2) := by
    obtain ⟨i,hi⟩ := unitScreeningGrid_cover hN x
    refine ⟨i, Metric.closedBall_subset_closedBall ?_ hi⟩
    have h := (div_le_iff₀ hr).mp hNlo
    apply (div_le_iff₀ hNpos).mpr
    linarith only [h, show r / 2 * (N : ℝ) = ((N : ℝ) * r) / 2 by ring]
  have hCount : r ^ 4 * (Fintype.card (Fin 4 → Fin N) : ℝ) ≤ 81 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, ← mul_pow]
    have h := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 / r)).le hr.le
    rw [add_mul, div_mul_cancel₀ _ hr.ne'] at h
    have h' : r * (N : ℝ) ≤ 3 := by
      rw [mul_comm]
      linarith only [h, hr₁]
    exact (pow_le_pow_left₀ (by positivity) h' 4).trans_eq (by norm_num)
  let U₀ : ScreeningPotentialSection (Ω × UnitTorusCandidate) := U.reindex Prod.fst measurable_fst
  let M := U₀.incrementSection m hm q Prod.snd measurable_snd
  let V := U₀.subtractScaled M v
  have hCon : ∀ᵐ p : Ω × UnitTorusCandidate ∂(P.prod (poissonCandidates unitTorusMarkedCentreLaw (q.poissonRate L))),
      ∀ t ∈ Metric.ball v η, ∀ u : UnitTorusDomain,
      (δ * r⁻¹ ^ 2) * ‖(u : UnitTorusL2)‖ ^ 2 ≤
        (⟪(u : UnitTorusL2), screenedOperator m (q.radius ^ 2) hm (sq_pos_of_pos q.radius_pos)
          (U₀.operator p - t • M.operator p) u⟫_ℂ).re := by
    filter_upwards [hGap] with p hp
    intro t ht u
    have h := hp t ht u
    change (δ / r ^ 2) * ‖(u : UnitTorusL2)‖ ^ 2 ≤
      (⟪(u : UnitTorusL2), screenedOperator m (q.radius ^ 2) hm (sq_pos_of_pos q.radius_pos)
        ((U₀.subtractScaled M t).operator p) u⟫_ℂ).re at h
    simpa only [ScreeningPotentialSection.subtractScaled_operator, div_eq_mul_inv, inv_pow] using h
  have hLocal : ∀ᵐ p : Ω × UnitTorusCandidate ∂(P.prod (poissonCandidates unitTorusMarkedCentreLaw (q.poissonRate L))),
      ∀ i : Fin 4 → Fin N,
      (∫ x in Metric.closedBall (centre i) (r / 2),
        ‖physicalOneStepResponse m hm q U unitTorusConstantDomain v p x‖ ^ 2) ≤ (A * r ^ 2) ^ 2 := by
    filter_upwards [hGap] with p hp
    intro i
    have hNorm := hEnergy hr hr₁ hStep V p (hp v (Metric.mem_ball_self hη)) (centre i)
    rw [show V.operator p = U₀.operator p - v • M.operator p from U₀.subtractScaled_operator M v p] at hNorm
    have hNorm' : ‖restrictedTorusL2 (Metric.closedBall (centre i) r) Metric.isClosed_closedBall.measurableSet
        (physicalOneStepResponse m hm q U unitTorusConstantDomain v p)‖ ≤ A * r ^ 2 := hNorm
    rw [← restrictedTorusL2_norm_sq Metric.isClosed_closedBall.measurableSet]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_restrictedTorusL2_mono
      Metric.isClosed_closedBall.measurableSet Metric.isClosed_closedBall.measurableSet
      (Metric.closedBall_subset_closedBall (by linarith only [hr.le])) _).trans hNorm') _
  exact physicalOneStepMean_deriv_bound_ae P m hm q U L B rate A 81 unitTorusConstantDomain
    (mul_pos hδ (sq_pos_of_pos (inv_pos.mpr hr))) hη hB hδScreen hWidth hWide hSmall centre hCover hCount hRare hCon hLocal

set_option maxHeartbeats 850000 in
theorem exists_physicalOneStepMean_constant_deriv_bound {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (q : ScreeningRadius) (U : ScreeningPotentialSection Ω) (L B rate : ℝ),
      0 ≤ B → 0 < q.delta → q.width = B * q.radius → q.radius ≤ q.width / 16 → q.width ≤ 8 →
      q.radius ≤ 1 → 2 * Real.pi * q.radius ≤ 1 →
      (∀ x, P {ω | screeningEnergy m hm q U ω x < 5 * q.delta} ≤ ENNReal.ofReal (Real.exp (-(rate * L)))) →
      ∀ {v η : ℝ}, 0 < η →
        (∀ t ∈ Metric.ball v η, ∀ (p : Ω × UnitTorusCandidate),
          let U₀ : ScreeningPotentialSection (Ω × UnitTorusCandidate) := U.reindex Prod.fst measurable_fst
          let M := U₀.incrementSection m hm q Prod.snd measurable_snd
          physicalScreeningGapAt m hm q.radius_pos δ ((U₀.subtractScaled M t).operator p)) →
        |deriv (physicalOneStepMean P m hm q U L unitTorusConstantDomain) v| ≤
          C * (((2 * (1 + 2 * B)) ^ 4 * L ^ 2) * Real.exp (-(rate * L)) +
            Real.exp (-((B / 8) ^ 4 * L ^ 2))) := by
  obtain ⟨C,hC,h⟩ := exists_physicalOneStepMean_constant_deriv_bound_ae hm hδ
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ q U L B rate hB hδScreen hWidth hWide hSmall hr₁ hStep hRare v η hη hGap
  exact h P q U L B rate hB hδScreen hWidth hWide hSmall hr₁ hStep hRare hη
    (Filter.Eventually.of_forall fun p t ht ↦ hGap t ht p)

theorem physicalScreeningGapAt_subtractScaled_near_uniform {m r δ : ℝ} (hm : 0 < m) (hr : 0 < r)
    (hδ : 0 < δ) (U V : ScreeningPotentialSection Ω) (v : ℝ) :
    ∃ η > 0, ∀ p, physicalScreeningGapAt m hm hr δ ((U.subtractScaled V v).operator p) →
      ∀ t ∈ Metric.ball v η, physicalScreeningGapAt m hm hr (δ / 2) ((U.subtractScaled V t).operator p) := by
  let c := δ / r ^ 2
  have hc : 0 < c := div_pos hδ (sq_pos_of_pos hr)
  let η := (c / 2) / (1 + V.bound)
  have hB : 0 < 1 + V.bound := by linarith only [V.bound_nonneg]
  have hη : 0 < η := div_pos (half_pos hc) hB
  refine ⟨η,hη,?_⟩
  intro p hp t ht u
  have hv := hp u
  change c * ‖(u : UnitTorusL2)‖ ^ 2 ≤
    (⟪(u : UnitTorusL2), screenedOperator m (r ^ 2) hm (pow_pos hr 2) ((U.subtractScaled V v).operator p) u⟫_ℂ).re at hv
  let z := (u : UnitTorusL2)
  let Q := regularizedFree m (r ^ 2) hm (pow_pos hr 2) u
  let J := (⟪z, V.operator p z⟫_ℂ).re
  have hJ : |J| ≤ V.bound * ‖z‖ ^ 2 := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans ?_)
    refine (mul_le_mul_of_nonneg_left (((V.operator p).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (V.operator_norm_le p) (norm_nonneg _))) (norm_nonneg _)).trans_eq ?_
    ring
  have hD : |t - v| ≤ η := (show |t - v| < η by simpa only [Metric.mem_ball, Real.dist_eq] using ht).le
  have hSmall : η * V.bound ≤ c / 2 := by
    calc
      _ ≤ η * (1 + V.bound) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hη.le
      _ = _ := div_mul_cancel₀ _ hB.ne'
  have hErr : |(t - v) * J| ≤ c / 2 * ‖z‖ ^ 2 := by
    rw [abs_mul]
    refine (mul_le_mul hD hJ (abs_nonneg _) hη.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hSmall (sq_nonneg _)
  have hForm (w : ℝ) :
      (⟪z, screenedOperator m (r ^ 2) hm (pow_pos hr 2) ((U.subtractScaled V w).operator p) u⟫_ℂ).re =
        (⟪z, Q - U.operator p z⟫_ℂ).re + w * J := by
    rw [ScreeningPotentialSection.subtractScaled_operator]
    change (⟪z, Q - (U.operator p z - (w : ℂ) • V.operator p z)⟫_ℂ).re = _
    rw [show Q - (U.operator p z - (w : ℂ) • V.operator p z) =
      (Q - U.operator p z) + (w : ℂ) • V.operator p z by abel,
      inner_add_right, inner_smul_right, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  change (δ / 2 / r ^ 2) * ‖z‖ ^ 2 ≤
    (⟪z, screenedOperator m (r ^ 2) hm (pow_pos hr 2) ((U.subtractScaled V t).operator p) u⟫_ℂ).re
  rw [hForm t, show δ / 2 / r ^ 2 = c / 2 by dsimp only [c]; ring]
  rw [hForm v] at hv
  nlinarith only [hv, (abs_le.mp hErr).1]

theorem physicalScreeningGapAt_subtractScaled_near {m r δ : ℝ} (hm : 0 < m) (hr : 0 < r)
    (hδ : 0 < δ) (U V : ScreeningPotentialSection Ω) {v : ℝ}
    (hGap : ∀ p, physicalScreeningGapAt m hm hr δ ((U.subtractScaled V v).operator p)) :
    ∃ η > 0, ∀ t ∈ Metric.ball v η, ∀ p,
      physicalScreeningGapAt m hm hr (δ / 2) ((U.subtractScaled V t).operator p) := by
  obtain ⟨η,hη,h⟩ := physicalScreeningGapAt_subtractScaled_near_uniform hm hr hδ U V v
  exact ⟨η,hη,fun t ht p ↦ h p (hGap p) t ht⟩

theorem physicalScreeningGapAt_subtractScaled_near_ae (μ : Measure Ω)
    {m r δ : ℝ} (hm : 0 < m) (hr : 0 < r)
    (hδ : 0 < δ) (U V : ScreeningPotentialSection Ω) {v : ℝ}
    (hGap : ∀ᵐ p ∂μ, physicalScreeningGapAt m hm hr δ ((U.subtractScaled V v).operator p)) :
    ∃ η > 0, ∀ᵐ p ∂μ, ∀ t ∈ Metric.ball v η,
      physicalScreeningGapAt m hm hr (δ / 2) ((U.subtractScaled V t).operator p) := by
  obtain ⟨η,hη,h⟩ := physicalScreeningGapAt_subtractScaled_near_uniform hm hr hδ U V v
  exact ⟨η,hη,hGap.mono h⟩

set_option maxHeartbeats 1300000 in
theorem exists_physicalOneStepMean_constant_variation_bound_ae {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (q : ScreeningRadius) (U : ScreeningPotentialSection Ω) (L B rate : ℝ),
      0 ≤ B → 0 < q.delta → q.width = B * q.radius → q.radius ≤ q.width / 16 → q.width ≤ 8 →
      q.radius ≤ 1 → 2 * Real.pi * q.radius ≤ 1 →
      (∀ x, P {ω | screeningEnergy m hm q U ω x < 5 * q.delta} ≤ ENNReal.ofReal (Real.exp (-(rate * L)))) →
      (∀ᵐ p : Ω × UnitTorusCandidate ∂(P.prod (poissonCandidates unitTorusMarkedCentreLaw (q.poissonRate L))),
        ∀ t ∈ Icc (0 : ℝ) 1,
        let U₀ : ScreeningPotentialSection (Ω × UnitTorusCandidate) := U.reindex Prod.fst measurable_fst
        let M := U₀.incrementSection m hm q Prod.snd measurable_snd
        physicalScreeningGapAt m hm q.radius_pos δ ((U₀.subtractScaled M t).operator p)) →
      ∀ v ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1,
        let F := physicalOneStepMean P m hm q U L unitTorusConstantDomain
        |F w - F v| ≤ C * (((2 * (1 + 2 * B)) ^ 4 * L ^ 2) * Real.exp (-(rate * L)) +
          Real.exp (-((B / 8) ^ 4 * L ^ 2))) * |w - v| := by
  obtain ⟨C,hC,hDerivBound⟩ := exists_physicalOneStepMean_constant_deriv_bound_ae hm (half_pos hδ)
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ q U L B rate hB hδScreen hWidth hWide hSmall hr₁ hStep hRare hGap v hv w hw
  let F := physicalOneStepMean P m hm q U L unitTorusConstantDomain
  let U₀ : ScreeningPotentialSection (Ω × UnitTorusCandidate) := U.reindex Prod.fst measurable_fst
  let M := U₀.incrementSection m hm q Prod.snd measurable_snd
  let D := C * (((2 * (1 + 2 * B)) ^ 4 * L ^ 2) * Real.exp (-(rate * L)) +
    Real.exp (-((B / 8) ^ 4 * L ^ 2)))
  have hDeriv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : DifferentiableAt ℝ F t ∧ |deriv F t| ≤ D := by
    let μ := P.prod (poissonCandidates unitTorusMarkedCentreLaw (q.poissonRate L))
    have hT : ∀ᵐ p ∂μ, physicalScreeningGapAt m hm q.radius_pos δ ((U₀.subtractScaled M t).operator p) :=
      hGap.mono (fun p hp ↦ hp t ht)
    obtain ⟨η,hη,hN⟩ := physicalScreeningGapAt_subtractScaled_near_ae μ hm q.radius_pos hδ U₀ M hT
    have hGap' : ∀ᵐ p ∂μ, ∀ w ∈ Metric.ball t η, ∀ u : UnitTorusDomain,
        (δ / 2 / q.radius ^ 2) * ‖(u : UnitTorusL2)‖ ^ 2 ≤
          (⟪(u : UnitTorusL2), screenedOperator m (q.radius ^ 2) hm (sq_pos_of_pos q.radius_pos)
            (U₀.operator p - w • M.operator p) u⟫_ℂ).re := by
      filter_upwards [hN] with p hp
      intro w hw u
      have h := hp w hw u
      change (δ / 2 / q.radius ^ 2) * ‖(u : UnitTorusL2)‖ ^ 2 ≤
        (⟪(u : UnitTorusL2), screenedOperator m (q.radius ^ 2) hm (sq_pos_of_pos q.radius_pos)
          ((U₀.subtractScaled M w).operator p) u⟫_ℂ).re at h
      rwa [ScreeningPotentialSection.subtractScaled_operator] at h
    have hd := (physicalOneStepMean_hasDerivAt_ae P m hm q U L unitTorusConstantDomain
      (div_pos (half_pos hδ) (sq_pos_of_pos q.radius_pos)) hη hGap').2
    exact ⟨hd.differentiableAt, hDerivBound P q U L B rate hB hδScreen hWidth hWide hSmall hr₁ hStep hRare hη hN⟩
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := F) (C := D)
    (fun t ht ↦ (hDeriv t ht).1) (fun t ht ↦ by simpa only [Real.norm_eq_abs] using (hDeriv t ht).2)
    (convex_Icc 0 1) hv hw
  simpa only [Real.norm_eq_abs] using h

set_option maxHeartbeats 1300000 in
theorem exists_physicalOneStepMean_constant_variation_bound {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (q : ScreeningRadius) (U : ScreeningPotentialSection Ω) (L B rate : ℝ),
      0 ≤ B → 0 < q.delta → q.width = B * q.radius → q.radius ≤ q.width / 16 → q.width ≤ 8 →
      q.radius ≤ 1 → 2 * Real.pi * q.radius ≤ 1 →
      (∀ x, P {ω | screeningEnergy m hm q U ω x < 5 * q.delta} ≤ ENNReal.ofReal (Real.exp (-(rate * L)))) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ (p : Ω × UnitTorusCandidate),
        let U₀ : ScreeningPotentialSection (Ω × UnitTorusCandidate) := U.reindex Prod.fst measurable_fst
        let M := U₀.incrementSection m hm q Prod.snd measurable_snd
        physicalScreeningGapAt m hm q.radius_pos δ ((U₀.subtractScaled M t).operator p)) →
      ∀ v ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1,
        let F := physicalOneStepMean P m hm q U L unitTorusConstantDomain
        |F w - F v| ≤ C * (((2 * (1 + 2 * B)) ^ 4 * L ^ 2) * Real.exp (-(rate * L)) +
          Real.exp (-((B / 8) ^ 4 * L ^ 2))) * |w - v| := by
  obtain ⟨C,hC,h⟩ := exists_physicalOneStepMean_constant_variation_bound_ae hm hδ
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ q U L B rate hB hδScreen hWidth hWide hSmall hr₁ hStep hRare hGap
  exact h P q U L B rate hB hδScreen hWidth hWide hSmall hr₁ hStep hRare
    (Filter.Eventually.of_forall fun p t ht ↦ hGap t ht p)

end FixedMass
