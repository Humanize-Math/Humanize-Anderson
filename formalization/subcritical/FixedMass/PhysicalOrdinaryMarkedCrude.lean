import FixedMass.PhysicalCumulantWeightedOrder

/-! The two literal cumulant norms of v9, §4.1, with their different
scale powers and the same weak-coupling order. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem cumulantScalePower_ordinary (k : ℕ) (hk : 0 < k) :
    cumulantScalePower (2*k-1) (fun _ : Fin k ↦ false) = 4 - 2 * (k : ℤ) := by
  simp [cumulantScalePower,cumulantSlotCount]
  omega

private theorem cumulantSlotCount_singleMarked_true (k : ℕ) :
    cumulantSlotCount (fun i : Fin (k+1) ↦ decide (i = 0)) true = 1 := by
  classical
  simp [cumulantSlotCount,Finset.filter_eq']

theorem cumulantSlotCount_singleMarked_false (k : ℕ) :
    cumulantSlotCount (fun i : Fin (k+1) ↦ decide (i = 0)) false = k := by
  have h := cumulantSlotCount_add (fun i : Fin (k+1) ↦ decide (i = 0))
  rw [cumulantSlotCount_singleMarked_true,Fintype.card_fin] at h
  omega

theorem cumulantScalePower_singleMarked (k : ℕ) :
    cumulantScalePower (2*k+1) (fun i : Fin (k+1) ↦ decide (i = 0)) = -(2 * (k : ℤ)) := by
  simp only [cumulantScalePower,cumulantSlotCount_singleMarked_true,cumulantSlotCount_singleMarked_false,
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  ring

set_option maxHeartbeats 1500000 in
theorem exists_physicalOrdinaryCumulantNorm_polylog_of_rough
    {m δ α A c strength : ℝ} {k k₀ : ℕ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hA : 0 ≤ A)
    (hc : 0 < c) (hstrength : 0 < strength) (hk₀ : 1 ≤ k₀) (hk : 0 < k)
    (e : Fin k × Bool ≃ Fin ((2*k-1) + 1)) :
    ∃ C L₀ : ℝ, 0 ≤ C ∧ 1 ≤ L₀ ∧
      ∀ {n : ℕ} (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {Bclamp ε r L : ℝ} (hBclamp : 0 ≤ Bclamp) (hε : 0 < ε) (hr : 0 < r),
      L₀ ≤ L → r ≤ 1 → 2 * Real.pi * r ≤ 1 → 4 * (α * r ^ 2) ≤ 1 →
      ∀ (counterterm : ℝ) (q : Fin n → ScreeningRadius),
      screeningScheduleInputReach q + ε * φ.radius ≤ A * r →
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
      let K := cutoffGreen m (r ^ 2) hm (pow_pos hr 2)
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let V := fun p ↦ effectivePotential K (U.operator p)
      let z := roughThreshold strength L k₀
      (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hr δ (U.operator p)) →
      (∀ x : UnitTorus, μ (physicalRoughKernelGood ht r z V x)ᶜ ≤
        ENNReal.ofReal (Real.exp (-(c * L * z ^ 2)))) →
      ordinaryCumulantNorm k r (physicalRelativeCumulant μ ht (fun _ ↦ V) e) ≤
        C * (1 + Real.log L) ^ (k * k₀ + 4 * (2*k-1) + 8) * (strength * L ^ (-1 / 2 : ℝ)) ^ k := by
  obtain ⟨C,L₀,hC,hL₀,h⟩ := exists_physicalRelativeScreenedCumulant_weighted_polylog_of_rough
    (P := P) hm hδ hα hA hc hstrength hk₀ (by simpa only [Fintype.card_fin] using hk) e (fun _ ↦ false)
  refine ⟨C,L₀,hC,hL₀,?_⟩
  intro n φ W Bclamp ε r L hBclamp hε hr hL hr₁ hπr hTime counterterm q hReach
    μ U K ht V z hGap hTail
  have h' := h φ W hBclamp hε hr hL hr₁ hπr hTime counterterm q hReach hGap hTail
  have hCount : cumulantSlotCount (fun _ : Fin k ↦ false) false = k := by simp [cumulantSlotCount]
  simpa only [ordinaryCumulantNorm,cumulantScalePower_ordinary k hk,hCount,
    Bool.false_eq_true,if_false] using h'

set_option maxHeartbeats 1500000 in
theorem exists_physicalMarkedCumulantNorm_polylog_of_rough
    {m δ α A c strength : ℝ} {k k₀ : ℕ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hA : 0 ≤ A)
    (hc : 0 < c) (hstrength : 0 < strength) (hk₀ : 1 ≤ k₀)
    (e : Fin (k+1) × Bool ≃ Fin ((2*k+1) + 1)) :
    ∃ C L₀ : ℝ, 0 ≤ C ∧ 1 ≤ L₀ ∧
      ∀ {n : ℕ} (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {Bclamp ε r L : ℝ} (hBclamp : 0 ≤ Bclamp) (hε : 0 < ε) (hr : 0 < r),
      L₀ ≤ L → r ≤ 1 → 2 * Real.pi * r ≤ 1 → 4 * (α * r ^ 2) ≤ 1 →
      ∀ (counterterm : ℝ) (q : Fin n → ScreeningRadius),
      screeningScheduleInputReach q + ε * φ.radius ≤ A * r →
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
      let K := cutoffGreen m (r ^ 2) hm (pow_pos hr 2)
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let V := fun p ↦ effectivePotential K (U.operator p)
      let F := fun (i : Fin (k+1)) p ↦ if i = 0 then effectiveMarked K (U.operator p) else V p
      let z := roughThreshold strength L k₀
      (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hr δ (U.operator p)) →
      (∀ x : UnitTorus, μ (physicalRoughKernelGood ht r z V x)ᶜ ≤
        ENNReal.ofReal (Real.exp (-(c * L * z ^ 2)))) →
      markedCumulantNorm k r (physicalRelativeCumulant μ ht F e) ≤
        C * (1 + Real.log L) ^ (k * k₀ + 4 * (2*k+1) + 8) * (strength * L ^ (-1 / 2 : ℝ)) ^ k := by
  obtain ⟨C,L₀,hC,hL₀,h⟩ := exists_physicalRelativeScreenedCumulant_weighted_polylog_of_rough
    (P := P) hm hδ hα hA hc hstrength hk₀ (by simp only [Fintype.card_fin]; omega) e
    (fun i ↦ decide (i = 0))
  refine ⟨C,L₀,hC,hL₀,?_⟩
  intro n φ W Bclamp ε r L hBclamp hε hr hL hr₁ hπr hTime counterterm q hReach
    μ U K ht V F z hGap hTail
  have h' := h φ W hBclamp hε hr hL hr₁ hπr hTime counterterm q hReach hGap hTail
  simpa only [markedCumulantNorm,cumulantScalePower_singleMarked,cumulantSlotCount_singleMarked_false,
    decide_eq_true_eq,F,V] using h'

end FixedMass
