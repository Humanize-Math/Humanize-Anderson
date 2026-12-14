import FixedMass.ScreeningCorrectionMoment
import FixedMass.ScreeningPhysicalPartition
import FixedMass.ScreeningPhysicalFreshMarks
import FixedMass.ScreenedInverse

/-! The physical spectral gap at the geometric updates, between them,
and along partial modifications. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ComplexConjugate ContinuousMap ENNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 800000

def physicalScreeningGapAt (m : ℝ) (hm : 0 < m) {r : ℝ} (hr : 0 < r)
    (δ : ℝ) (U : UnitTorusOperator) : Prop :=
  ∀ u : UnitTorusDomain, (δ / r ^ 2) * ‖(u : UnitTorusL2)‖ ^ 2 ≤
    (⟪(u : UnitTorusL2),screenedOperator m (r ^ 2) hm (pow_pos hr 2) U u⟫_ℂ).re

theorem physicalScreeningGapAt_of_initial_clamp {m B strength ε c C δ : ℝ} (hm : 0 < m)
    (hB : 0 ≤ B) (hε : 0 < ε) (hc : 0 < c) (hδ : δ ≤ 1 / 4)
    (hLocal : B * c ^ 2 ≤ 1 / 8) (hCounterterm : |C| * (c * ε) ^ 2 ≤ 1 / 8)
    (ξ : C(UnitTorus, ℂ)) :
    physicalScreeningGapAt m hm (mul_pos hc hε) (3 * δ) (initialEffectivePotential B strength ε C ξ) := by
  intro u
  have hτ : 0 < (c * ε) ^ 2 := pow_pos (mul_pos hc hε) 2
  have h := microscopic_initial_gap hm hB hε hc hLocal hCounterterm strength ξ u
  refine (mul_le_mul_of_nonneg_right ?_ (sq_nonneg ‖(u : UnitTorusL2)‖)).trans h
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (by linarith only [hδ]) hτ.le

theorem physicalScreeningGapAt_between {m r s δ : ℝ} (hm : 0 < m) (hr : 0 < r) (hs : 0 < s)
    (hδ : 0 < δ) (hrs : r ≤ s) (hRatio : s ^ 2 ≤ (1 + δ / 2) * r ^ 2)
    (U : UnitTorusOperator) (hPre : physicalScreeningGapAt m hm hr (3 * δ) U) :
    physicalScreeningGapAt m hm hs δ U :=
  screenedOperator_gap_between_scales hm (pow_pos hr 2) (pow_le_pow_left₀ hr.le hrs 2) hδ hRatio U hPre

theorem physicalScreeningGapAt_partial {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω)
    (c : Ω → UnitTorusCandidate) (hc : Measurable c) (sample : Ω)
    {δ θ : ℝ} (hθ : 0 ≤ θ) (hPre : physicalScreeningGapAt m hm q.radius_pos δ (U.operator sample)) :
    physicalScreeningGapAt m hm q.radius_pos δ
      (U.operator sample - (θ : ℂ) • (U.incrementSection m hm q c hc).operator sample) := by
  intro u
  let T := (U.incrementSection m hm q c hc).operator sample
  have hPos : 0 ≤ (⟪(u : UnitTorusL2),T (u : UnitTorusL2)⟫_ℂ).re :=
    (U.incrementSection m hm q c hc).operator_inner_nonneg sample _
      (U.incrementSection_value_nonneg m hm q c hc sample)
  have hA : screenedOperator m (q.radius ^ 2) hm (pow_pos q.radius_pos 2)
      (U.operator sample - (θ : ℂ) • T) u =
        screenedOperator m (q.radius ^ 2) hm (pow_pos q.radius_pos 2) (U.operator sample) u +
          (θ : ℂ) • T (u : UnitTorusL2) := by
    change (regularizedFree m (q.radius ^ 2) hm (pow_pos q.radius_pos 2) u -
      (U.operator sample - (θ : ℂ) • T) (u : UnitTorusL2)) =
      (regularizedFree m (q.radius ^ 2) hm (pow_pos q.radius_pos 2) u - U.operator sample (u : UnitTorusL2)) + _
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply]
    abel
  rw [hA, inner_add_right, Complex.add_re, inner_smul_right, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact (hPre u).trans (le_add_of_nonneg_right (mul_nonneg hθ hPos))

theorem physicalScreeningPath_append {Ω : Type*} [MeasurableSpace Ω] (m : ℝ) (hm : 0 < m)
    (U : ScreeningPotentialSection Ω) (xs ys : List (ScreeningStep Ω)) :
    physicalScreeningPath m hm U (xs ++ ys) = physicalScreeningPath m hm (physicalScreeningPath m hm U xs) ys := by
  induction xs generalizing U with
  | nil => rfl
  | cons s xs ih => exact ih _

theorem physicalScreeningPath_take_succ {Ω : Type*} [MeasurableSpace Ω] (m : ℝ) (hm : 0 < m)
    (U : ScreeningPotentialSection Ω) (steps : List (ScreeningStep Ω)) {j : ℕ} (hj : j < steps.length) :
    physicalScreeningPath m hm U (steps.take (j + 1)) =
      (physicalScreeningPath m hm U (steps.take j)).advance m hm steps[j].radius
        steps[j].candidates steps[j].measurable_candidates := by
  rw [List.take_succ_eq_append_getElem hj, physicalScreeningPath_append]
  rfl

def geometricPhysicalScreeningPath {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) {r₀ a rFinal : ℝ} (hr : 0 < r₀) (ha : 1 < a) (B δ : ℝ)
    (U : ScreeningPotentialSection Ω)
    (c : Fin (screeningCount r₀ a rFinal) → Ω → UnitTorusCandidate)
    (hc : ∀ i, Measurable (c i)) (j : ℕ) : ScreeningPotentialSection Ω :=
  physicalScreeningPath m hm U ((List.ofFn fun i =>
    { radius := geometricScreeningSteps hr ha (rFinal := rFinal) B δ i
      candidates := c i
      measurable_candidates := hc i }).take j)

theorem geometricPhysicalScreeningPath_succ {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) {r₀ a rFinal : ℝ} (hr : 0 < r₀) (ha : 1 < a) (B δ : ℝ)
    (U : ScreeningPotentialSection Ω)
    (c : Fin (screeningCount r₀ a rFinal) → Ω → UnitTorusCandidate)
    (hc : ∀ i, Measurable (c i)) (i : Fin (screeningCount r₀ a rFinal)) :
    geometricPhysicalScreeningPath m hm hr ha B δ U c hc (i.1 + 1) =
      (geometricPhysicalScreeningPath m hm hr ha B δ U c hc i.1).advance m hm
        (geometricScreeningSteps hr ha B δ i) (c i) (hc i) := by
  unfold geometricPhysicalScreeningPath
  rw [physicalScreeningPath_take_succ m hm U _ (by simpa only [List.length_ofFn] using i.isLt)]
  rw [List.getElem_ofFn]

private theorem screeningRadius_monotone {r₀ a : ℝ} (hr : 0 < r₀) (ha : 1 < a) :
    Monotone (screeningRadius r₀ a) := by
  intro j k hjk
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha.le hjk) hr.le

private theorem screeningRadius_sq_succ (r₀ a : ℝ) (j : ℕ) :
    screeningRadius r₀ a (j + 1) ^ 2 = a ^ 2 * screeningRadius r₀ a j ^ 2 := by
  simp only [screeningRadius, pow_succ]
  ring

/-- Choose the geometric width uniformly in the realization. Each
completed modification has the strengthened gap, and the same path has
the required pre-gap between updates and at partial modifications. -/
theorem exists_geometricPhysicalScreening_gap_width_ge {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδSmall : 3 * δ ≤ 2) :
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {r₀ a rFinal B : ℝ}
      (hBwidth : B₀ ≤ B)
      (hr : 0 < r₀) (ha : 1 < a) (hFinal : r₀ ≤ rFinal),
      a ^ 2 ≤ 1 + δ / 2 → rFinal ≤ 1 → 2 * Real.pi * rFinal ≤ 1 → B * rFinal ≤ 1 →
      ∀ (U : ScreeningPotentialSection Ω)
        (c : Fin (screeningCount r₀ a rFinal) → Ω → UnitTorusCandidate)
        (hc : ∀ i, Measurable (c i)) (sample : Ω),
      (∀ i j, ((c i sample).2 j).2 ≤ 1) → physicalScreeningGapAt m hm hr (3 * δ) (U.operator sample) →
      let S := geometricPhysicalScreeningPath m hm hr ha B δ U c hc
      let R := screeningRadius r₀ a
      let N := screeningCount r₀ a rFinal
      (∀ j ≤ N, physicalScreeningGapAt m hm (screeningRadius_pos hr (zero_lt_one.trans ha) j) (3 * δ)
        ((S j).operator sample)) ∧
      (∀ j ≤ N, ∀ {r : ℝ} (hr' : 0 < r), R j ≤ r → r ≤ R (j + 1) →
        physicalScreeningGapAt m hm hr' δ ((S j).operator sample)) ∧
      (∀ i : Fin N, ∀ {θ : ℝ}, 0 ≤ θ →
        physicalScreeningGapAt m hm (screeningRadius_pos hr (zero_lt_one.trans ha) (i.1 + 1)) δ
          ((S i.1).operator sample - (θ : ℂ) • ((S i.1).incrementSection m hm
            (geometricScreeningSteps hr ha B δ i) (c i) (hc i)).operator sample)) := by
  obtain ⟨M,hM,hMoment⟩ := exists_freeCorrectionKernel_secondMoment_bound hm
  obtain ⟨B₀,hB₀,hStep⟩ := exists_physicalScreening_gap_of_kernelMoment_width_ge hδ hδSmall hM
  refine ⟨B₀,hB₀,?_⟩
  intro Ω _ r₀ a rFinal B hBwidth hr ha hFinal haSmall hFinal₁ hFinal₂ hWidth U c hc sample hMarks hInitial
  have hB : 0 < B := hB₀.trans_le hBwidth
  dsimp only
  let S := geometricPhysicalScreeningPath m hm hr ha B δ U c hc
  let R := screeningRadius r₀ a
  let N := screeningCount r₀ a rFinal
  have hPos (j : ℕ) : 0 < R j := screeningRadius_pos hr (zero_lt_one.trans ha) j
  have hMono : Monotone R := screeningRadius_monotone hr ha
  have hFinalR (j : ℕ) (hj : j ≤ N) : R j ≤ rFinal :=
    (hMono hj).trans (screeningCount_brackets hr ha hFinal).1
  have hBetween (j : ℕ) {r : ℝ} (hr' : 0 < r) (hr₁ : R j ≤ r) (hr₂ : r ≤ R (j + 1))
      (hBefore : physicalScreeningGapAt m hm (hPos j) (3 * δ) ((S j).operator sample)) :
      physicalScreeningGapAt m hm hr' δ ((S j).operator sample) := by
    apply physicalScreeningGapAt_between hm (hPos j) hr' hδ hr₁ _ _ hBefore
    refine (pow_le_pow_left₀ hr'.le hr₂ 2).trans ?_
    change screeningRadius r₀ a (j + 1) ^ 2 ≤ (1 + δ / 2) * screeningRadius r₀ a j ^ 2
    rw [screeningRadius_sq_succ]
    exact mul_le_mul_of_nonneg_right haSmall (sq_nonneg _)
  have hPost (j : ℕ) (hj : j ≤ N) : physicalScreeningGapAt m hm (hPos j) (3 * δ) ((S j).operator sample) := by
    induction j with
    | zero =>
      have hR : R 0 = r₀ := by simp [R,screeningRadius]
      simpa only [physicalScreeningGapAt, hR, S, geometricPhysicalScreeningPath, List.take_zero, physicalScreeningPath] using hInitial
    | succ j ih =>
      let i : Fin N := ⟨j,hj⟩
      let q := geometricScreeningSteps hr ha B δ i
      have hBefore : physicalScreeningGapAt m hm q.radius_pos δ ((S j).operator sample) :=
        hBetween j (hPos (j + 1)) (hMono (Nat.le_succ j)) le_rfl (ih (Nat.le_of_succ_le hj))
      have hMon : q.radius ≤ rFinal := hFinalR (j + 1) hj
      have hWidth' : q.width ≤ 1 :=
        (mul_le_mul_of_nonneg_left hMon hB.le).trans hWidth
      have hMom : freeCorrectionKernel_secondMoment m (q.radius ^ 2) ≤ M := hMoment q.radius_pos
        (hMon.trans hFinal₁) ((mul_le_mul_of_nonneg_left hMon (by positivity)).trans hFinal₂)
      have hWidthFloor : B₀*q.radius ≤ q.width := mul_le_mul_of_nonneg_right hBwidth q.radius_pos.le
      have h := hStep hm q (S j) (c i) (hc i) sample hWidthFloor hWidth' rfl hMom (hMarks i) hBefore
      rw [show S (j + 1) = (S j).advance m hm q (c i) (hc i) from
        geometricPhysicalScreeningPath_succ m hm hr ha B δ U c hc i]
      exact h
  refine ⟨hPost, ?_, ?_⟩
  · intro j hj r hr' hL hR
    exact hBetween j hr' hL hR (hPost j hj)
  · intro i θ hθ
    have hBefore := hBetween i.1 (hPos (i.1 + 1)) (hMono (Nat.le_succ i.1)) le_rfl (hPost i.1 i.isLt.le)
    exact physicalScreeningGapAt_partial m hm (geometricScreeningSteps hr ha B δ i)
      (S i.1) (c i) (hc i) sample hθ hBefore

theorem exists_geometricPhysicalScreening_gap {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδSmall : 3 * δ ≤ 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {r₀ a rFinal : ℝ}
      (hr : 0 < r₀) (ha : 1 < a) (hFinal : r₀ ≤ rFinal),
      a ^ 2 ≤ 1 + δ / 2 → rFinal ≤ 1 → 2 * Real.pi * rFinal ≤ 1 → B * rFinal ≤ 1 →
      ∀ (U : ScreeningPotentialSection Ω)
        (c : Fin (screeningCount r₀ a rFinal) → Ω → UnitTorusCandidate)
        (hc : ∀ i, Measurable (c i)) (sample : Ω),
      (∀ i j, ((c i sample).2 j).2 ≤ 1) → physicalScreeningGapAt m hm hr (3 * δ) (U.operator sample) →
      let S := geometricPhysicalScreeningPath m hm hr ha B δ U c hc
      let R := screeningRadius r₀ a
      let N := screeningCount r₀ a rFinal
      (∀ j ≤ N, physicalScreeningGapAt m hm (screeningRadius_pos hr (zero_lt_one.trans ha) j) (3 * δ)
        ((S j).operator sample)) ∧
      (∀ j ≤ N, ∀ {r : ℝ} (hr' : 0 < r), R j ≤ r → r ≤ R (j + 1) →
        physicalScreeningGapAt m hm hr' δ ((S j).operator sample)) ∧
      (∀ i : Fin N, ∀ {θ : ℝ}, 0 ≤ θ →
        physicalScreeningGapAt m hm (screeningRadius_pos hr (zero_lt_one.trans ha) (i.1 + 1)) δ
          ((S i.1).operator sample - (θ : ℂ) • ((S i.1).incrementSection m hm
            (geometricScreeningSteps hr ha B δ i) (c i) (hc i)).operator sample)) := by
  obtain ⟨B,hB,h⟩ := exists_geometricPhysicalScreening_gap_width_ge hm hδ hδSmall
  refine ⟨B,hB,?_⟩
  intro Ω _ r₀ a rFinal hr ha hFinal
  exact h (B := B) le_rfl hr ha hFinal

private theorem geometricPhysicalScreeningPath_eq_terminal {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) {r₀ a rFinal : ℝ} (hr : 0 < r₀) (ha : 1 < a) (B δ : ℝ)
    (U : ScreeningPotentialSection Ω) :
    let N := screeningCount r₀ a rFinal
    let q := geometricScreeningSteps (rFinal := rFinal) hr ha B δ
    geometricPhysicalScreeningPath m hm hr ha B δ (U.pullback Prod.fst measurable_fst)
      (fun i (p : Ω × (Fin N → UnitTorusCandidate)) => p.2 i)
      (fun i => (measurable_pi_apply i).comp measurable_snd) N = physicalScreeningOnProduct m hm U q := by
  dsimp only
  unfold geometricPhysicalScreeningPath
  rw [physicalScreeningOnProduct_eq_path]
  unfold screeningProductSteps
  rw [List.take_of_length_le (by rw [List.length_ofFn])]

/-- The final gap of the actual marked Poisson path holds almost surely. -/
theorem exists_physicalScreeningOnProduct_terminal_gap_width_ge {m δ : ℝ} (hm : 0 < m)
    (hδ : 0 < δ) (hδSmall : 3 * δ ≤ 2) :
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {r₀ a rFinal B : ℝ}
      (hBwidth : B₀ ≤ B)
      (P : Measure Ω) [IsProbabilityMeasure P] (L : ℝ)
      (hr : 0 < r₀) (ha : 1 < a) (hFinal : r₀ ≤ rFinal),
      a ^ 2 ≤ 1 + δ / 2 → rFinal ≤ 1 → 2 * Real.pi * rFinal ≤ 1 → B * rFinal ≤ 1 →
      ∀ U : ScreeningPotentialSection Ω,
      (∀ ω, physicalScreeningGapAt m hm hr (3 * δ) (U.operator ω)) →
      let q := geometricScreeningSteps (rFinal := rFinal) hr ha B δ
      let S := physicalScreeningOnProduct m hm U q
      ∀ᵐ p ∂physicalScreeningProductLaw P L q,
        physicalScreeningGapAt m hm (hr.trans_le hFinal) δ (S.operator p) := by
  obtain ⟨B₀,hB₀,hGap⟩ := exists_geometricPhysicalScreening_gap_width_ge hm hδ hδSmall
  refine ⟨B₀,hB₀,?_⟩
  intro Ω _ r₀ a rFinal B hBwidth P _ L hr ha hFinal haSmall hFinal₁ hFinal₂ hWidth U hInitial
  dsimp only
  let N := screeningCount r₀ a rFinal
  let q := geometricScreeningSteps (rFinal := rFinal) hr ha B δ
  let S := physicalScreeningOnProduct m hm U q
  let hrf : 0 < rFinal := hr.trans_le hFinal
  filter_upwards [physicalScreeningProductLaw_marks_mem P L q] with p hp
  let U' := U.pullback Prod.fst (measurable_fst : Measurable (Prod.fst : Ω × (Fin N → UnitTorusCandidate) → Ω))
  let c (i : Fin N) (p : Ω × (Fin N → UnitTorusCandidate)) := p.2 i
  have hc (i : Fin N) : Measurable (c i) := (measurable_pi_apply i).comp measurable_snd
  have hMarks (i : Fin N) (j : Fin (c i p).1) : ((c i p).2 j).2 ≤ 1 := (hp i j).2
  have hAll := hGap hBwidth hr ha hFinal haSmall hFinal₁ hFinal₂ hWidth U' c hc p hMarks (hInitial p.1)
  obtain ⟨hLo,hHi⟩ := screeningCount_brackets hr ha hFinal
  have hFin := hAll.2.1 N le_rfl hrf hLo hHi.le
  rwa [geometricPhysicalScreeningPath_eq_terminal m hm hr ha B δ U] at hFin

/-- The final gap of the actual marked Poisson path holds almost surely. -/
theorem exists_physicalScreeningOnProduct_terminal_gap {m δ : ℝ} (hm : 0 < m)
    (hδ : 0 < δ) (hδSmall : 3 * δ ≤ 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {r₀ a rFinal : ℝ}
      (P : Measure Ω) [IsProbabilityMeasure P] (L : ℝ)
      (hr : 0 < r₀) (ha : 1 < a) (hFinal : r₀ ≤ rFinal),
      a ^ 2 ≤ 1 + δ / 2 → rFinal ≤ 1 → 2 * Real.pi * rFinal ≤ 1 → B * rFinal ≤ 1 →
      ∀ U : ScreeningPotentialSection Ω,
      (∀ ω, physicalScreeningGapAt m hm hr (3 * δ) (U.operator ω)) →
      let q := geometricScreeningSteps (rFinal := rFinal) hr ha B δ
      let S := physicalScreeningOnProduct m hm U q
      ∀ᵐ p ∂physicalScreeningProductLaw P L q,
        physicalScreeningGapAt m hm (hr.trans_le hFinal) δ (S.operator p) := by
  obtain ⟨B,hB,h⟩ := exists_physicalScreeningOnProduct_terminal_gap_width_ge hm hδ hδSmall
  refine ⟨B,hB,?_⟩
  intro Ω _ r₀ a rFinal P _ L hr ha hFinal
  exact h (B := B) le_rfl P L hr ha hFinal

/-- The final screened inverse of the actual marked Poisson path exists
almost surely and obeys the norm bound at the final radius. -/
theorem exists_physicalScreeningOnProduct_terminal_inverse {m δ : ℝ} (hm : 0 < m)
    (hδ : 0 < δ) (hδSmall : 3 * δ ≤ 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {r₀ a rFinal : ℝ}
      (P : Measure Ω) [IsProbabilityMeasure P] (L : ℝ)
      (hr : 0 < r₀) (ha : 1 < a) (hFinal : r₀ ≤ rFinal),
      a ^ 2 ≤ 1 + δ / 2 → rFinal ≤ 1 → 2 * Real.pi * rFinal ≤ 1 → B * rFinal ≤ 1 →
      ∀ U : ScreeningPotentialSection Ω,
      (∀ ω, physicalScreeningGapAt m hm hr (3 * δ) (U.operator ω)) →
      let q := geometricScreeningSteps (rFinal := rFinal) hr ha B δ
      let S := physicalScreeningOnProduct m hm U q
      let hτ := pow_pos (hr.trans_le hFinal) 2
      ∀ᵐ p ∂physicalScreeningProductLaw P L q,
        IsDomainInverse (screenedOperator m (rFinal ^ 2) hm hτ (S.operator p))
          (screenedInverse m (rFinal ^ 2) hm hτ (S.operator p)) ∧
        ‖screenedInverse m (rFinal ^ 2) hm hτ (S.operator p)‖ ≤ rFinal ^ 2 / δ := by
  obtain ⟨B,hB,hGap⟩ := exists_physicalScreeningOnProduct_terminal_gap hm hδ hδSmall
  refine ⟨B,hB,?_⟩
  intro Ω _ r₀ a rFinal P _ L hr ha hFinal haSmall hFinal₁ hFinal₂ hWidth U hInitial
  dsimp only
  have hτ : 0 < rFinal ^ 2 := pow_pos (hr.trans_le hFinal) 2
  let S := physicalScreeningOnProduct m hm U (geometricScreeningSteps (rFinal := rFinal) hr ha B δ)
  filter_upwards [hGap P L hr ha hFinal haSmall hFinal₁ hFinal₂ hWidth U hInitial] with p hp
  have hInv := screenedInverse_of_positive_gap hm hτ (div_pos hδ hτ)
    (S.operator p) (S.operator_inner_symmetric p) hp
  exact ⟨hInv.1,by simpa only [inv_div] using hInv.2⟩

end FixedMass

