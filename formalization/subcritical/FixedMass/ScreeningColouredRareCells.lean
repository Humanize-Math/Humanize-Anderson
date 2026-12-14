import FixedMass.ScreeningCellColouring
import FixedMass.ScreeningIndependentRareCells
import FixedMass.ActivationWeightedCount

/-! Physical support envelopes are independent within each colour of
the torus grid at the last screening scale. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000

theorem iIndepSet_of_iIndepFun_real_indicators {Ω J : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (E : J → Set Ω) (hE : ∀ j, MeasurableSet (E j))
    (h : iIndepFun (fun j ↦ (E j).indicator (fun _ ↦ (1 : ℝ))) P) :
    iIndepSet E P := by
  have hPreimage (j : J) : (E j).indicator (fun _ ↦ (1 : ℝ)) ⁻¹' ({1} : Set ℝ) = E j := by
    ext p
    by_cases hp : p ∈ E j <;> simp [hp]
  apply (iIndepSet_iff_meas_biInter hE).mpr
  intro S
  simpa only [hPreimage] using h.measure_inter_preimage_eq_mul S
    (sets := fun _ ↦ ({1} : Set ℝ)) (fun _ _ ↦ measurableSet_singleton _)

theorem exists_colouring_indep_physicalScreeningLastJumpCellException
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m : ℝ) (hm : 0 < m) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε)
    (strength counterterm L : ℝ) {n : ℕ} (q : Fin (n + 1) → ScreeningRadius)
    {N : ℕ} (hN : 0 < N) (k : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (hScale : 2 * (R + (q (Fin.last n)).inputReach +
      screeningScheduleInputReach (q ∘ Fin.castSucc) + ε * φ.radius) ≤ (k : ℝ) / (N : ℝ)) :
    let U := clampedScreeningInitial hB strength ε counterterm (φ.sample W ε)
      (φ.measurable_sample W ε)
    ∃ c : (Fin 4 → Fin N) → Fin ((2 * k + 1) ^ 4), ∀ colour,
      iIndepFun (fun j : {i // c i = colour} ↦
        (physicalScreeningLastJumpCellException m hm U q (unitScreeningGridCentre N j.1) R).indicator
          (fun _ ↦ (1 : ℝ))) (physicalScreeningProductLaw P L q) := by
  let Q := q (Fin.last n)
  let q₀ := q ∘ Fin.castSucc
  let M := R + Q.inputReach + screeningScheduleInputReach q₀
  have hNonneg : 0 ≤ screeningScheduleInputReach q₀ :=
    Finset.sum_nonneg fun i _ ↦ (q₀ i).inputReach_nonneg
  obtain ⟨c,hc⟩ := exists_unitScreeningGrid_colouring hN k
  refine ⟨c,fun colour ↦ ?_⟩
  let J := {i // c i = colour}
  let z (j : J) := unitScreeningGridCentre N j.1
  let C (j : J) (_i : Fin (n + 1)) := Metric.closedBall (z j) M
  have hDis : Pairwise fun i j : J ↦ Disjoint
      (Metric.closedBall (z i) (M + ε * φ.radius))
      (Metric.closedBall (z j) (M + ε * φ.radius)) := by
    intro i j hij
    exact disjoint_screeningGrid_balls_of_colour c hc (fun h ↦ hij (Subtype.ext h))
      (i.2.trans j.2.symm) (by linarith only [hScale])
  have hDisC : Pairwise fun i j : J ↦ ∀ k, Disjoint (C i k) (C j k) := by
    intro i j hij k
    have hSub (j : J) : Metric.closedBall (z j) M ⊆
        Metric.closedBall (z j) (M + ε * φ.radius) :=
      Metric.closedBall_subset_closedBall (le_add_of_nonneg_right (mul_nonneg hε.le φ.radius_nonneg))
    exact (hDis hij).mono (hSub i) (hSub j)
  refine iIndepFun_physicalScreeningLastJumpCellException φ W m hm hB hε strength counterterm L q
    z (fun _ ↦ R) (fun _ ↦ M) (fun _ ↦ hR) (fun _ ↦ le_rfl) hDis C
    (fun _ _ ↦ Metric.isClosed_closedBall.measurableSet) ?_ ?_ ?_ hDisC
  · intro j i
    exact Metric.closedBall_subset_closedBall
      (add_le_add_left (screeningScheduleCentreReach_le_inputReach q₀ i) _)
  · intro j
    exact Metric.closedBall_subset_closedBall
      ((add_le_add_left Q.centreReach_le_inputReach R).trans (le_add_of_nonneg_right hNonneg))
  · intro j
    apply Metric.closedBall_subset_closedBall
    have hWidth : Q.width / 16 ≤ Q.inputReach := by
      unfold ScreeningRadius.inputReach
      linarith only [le_max_left 0 Q.width, le_max_right 0 Q.width]
    dsimp only [M]
    linarith

/-- The Chernoff count on one grid colour, using the actual screening
envelopes and the one-centre Rayleigh rarity. -/
theorem exists_colouring_weighted_physicalScreeningLastJumpCellException_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m : ℝ) (hm : 0 < m) {D B ε : ℝ} (hD : 0 ≤ D) (hB : 0 ≤ B) (hε : 0 < ε)
    (strength counterterm L : ℝ) {n : ℕ} (q : Fin (n + 1) → ScreeningRadius)
    {N : ℕ} (hN : 0 < N) (k : ℕ)
    (hScale : 2 * ((q (Fin.last n)).radius + (q (Fin.last n)).inputReach +
      screeningScheduleInputReach (q ∘ Fin.castSucc) + ε * φ.radius) ≤ (k : ℝ) / (N : ℝ))
    (hWidth : (q (Fin.last n)).width = B * (q (Fin.last n)).radius)
    (hSmall : (q (Fin.last n)).width ≤ 8) {a : ℝ} (ha : 0 ≤ a)
    (hRare :
      let Q := q (Fin.last n)
      let U := clampedScreeningInitial hD strength ε counterterm (φ.sample W ε)
        (φ.measurable_sample W ε)
      physicalScreeningProductLaw P L (q ∘ Fin.castSucc)
        {p | screeningEnergy m hm Q (physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc))
          p 0 < 5 * Q.delta} ≤ ENNReal.ofReal a) :
    let μ := physicalScreeningProductLaw P L q
    let U := clampedScreeningInitial hD strength ε counterterm (φ.sample W ε)
      (φ.measurable_sample W ε)
    let Q := q (Fin.last n)
    let bound := ((2 * (1 + 2 * B)) ^ 4 * L ^ 2) * a + Real.exp (-((B / 8) ^ 4 * L ^ 2))
    ∃ c : (Fin 4 → Fin N) → Fin ((2 * k + 1) ^ 4), ∀ colour
      (w : {i // c i = colour} → ℝ), (∀ j, w j ∈ Icc 0 1) → ∀ t : ℝ,
        μ.real {p | t ≤ ∑ j : {i // c i = colour},
          (physicalScreeningLastJumpCellException m hm U q (unitScreeningGridCentre N j.1)
            Q.radius).indicator (fun _ ↦ w j) p} ≤
          Real.exp ((Real.exp 1 - 1) * ((∑ j, w j) * bound) - t) := by
  intro μ U Q bound
  obtain ⟨c,hInd⟩ := exists_colouring_indep_physicalScreeningLastJumpCellException
    φ W m hm hD hε strength counterterm L q hN k Q.radius_pos.le hScale
  refine ⟨c,fun colour w hw t ↦ ?_⟩
  let S (j : {i // c i = colour}) := physicalScreeningLastJumpCellException m hm U q
    (unitScreeningGridCentre N j.1) Q.radius
  have hS (j) : MeasurableSet (S j) := measurableSet_physicalScreeningLastJumpCellException m hm U q
    (unitScreeningGridCentre N j.1) Q.radius
  have hIndS : iIndepSet S μ := iIndepSet_of_iIndepFun_real_indicators S hS (hInd colour)
  have hProb (j) : μ.real (S j) ≤ bound := by
    have h := measure_physicalScreeningLastJumpCellException_le_of_origin φ W m hm hD hB hε
      strength counterterm L q hWidth hSmall (unitScreeningGridCentre N j.1) (.ofReal a) hRare
    have hCoeff : 0 ≤ (2 * (1 + 2 * B)) ^ 4 * L ^ 2 := by positivity
    rw [← ENNReal.ofReal_mul hCoeff,
      ← ENNReal.ofReal_add (mul_nonneg hCoeff ha) (Real.exp_pos _).le] at h
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
      (ENNReal.toReal_ofReal (add_nonneg (mul_nonneg hCoeff ha) (Real.exp_pos _).le))
  have hTail := measure_weighted_independent_events_ge μ S w Finset.univ t hS hIndS
    (fun j ↦ (hw j).1) (fun j ↦ (hw j).2)
  simp only [Finset.mem_univ, Finset.sum_const_zero] at hTail
  refine hTail.trans (Real.exp_le_exp.mpr (sub_le_sub_right ?_ _))
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (Real.one_le_exp_iff.mpr zero_le_one))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hProb j) (hw j).1

end FixedMass
