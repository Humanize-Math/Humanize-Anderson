import FixedMass.PhysicalCandidateGrid
import FixedMass.ScreeningIndependentRareCells

/-! A logarithmic neighbourhood is unaffected by the last modification
outside a measurable event bounded by the local Poisson cell estimate. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}

theorem measurePreserving_screeningLastPrefixView (P : Measure Ω) [IsProbabilityMeasure P]
    (L : ℝ) (q : Fin (n+1) → ScreeningRadius) :
    MeasurePreserving (Prod.fst ∘ screeningLastView) (physicalScreeningProductLaw P L q)
      (physicalScreeningProductLaw P L (q ∘ Fin.castSucc)) := by
  let ν := poissonCandidates unitTorusMarkedCentreLaw ((q (Fin.last n)).poissonRate L)
  let μ := physicalScreeningProductLaw P L (q ∘ Fin.castSucc)
  letI : IsProbabilityMeasure ν := poissonCandidates_isProbabilityMeasure unitTorusMarkedCentreLaw _
  have h : MeasurePreserving Prod.fst (μ.prod ν) μ := by
    refine ⟨measurable_fst,?_⟩
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  exact h.comp (measurePreserving_screeningLastView P L q)

set_option maxHeartbeats 1500000 in
theorem exists_physicalLastJump_local_exception
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m Bclamp B ε R : ℝ} (hm : 0 < m) (hBclamp : 0 ≤ Bclamp) (hB : 16 ≤ B) (hε : 0 < ε)
    (strength counterterm L : ℝ) (q : Fin (n+1) → ScreeningRadius)
    (x : UnitTorus) (a : ℝ≥0∞) :
    let Q := q (Fin.last n)
    let U := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
    let μ := physicalScreeningProductLaw P L q
    let μ₀ := physicalScreeningProductLaw P L (q ∘ Fin.castSucc)
    let U₀ := physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc)
    Q.width = B * Q.radius → Q.width ≤ 8 → 0 < Q.delta → Q.radius / 2 ≤ 1 → Q.radius / 2 ≤ R →
    μ₀ {p | screeningEnergy m hm Q U₀ p 0 < 5 * Q.delta} ≤ a →
    ∃ E, MeasurableSet E ∧
      (∀ p ∉ E, ∀ y ∈ Metric.closedBall x R, physicalScreeningLastJump m hm U q p y = 0) ∧
      μ E ≤ ENNReal.ofReal ((22*(R/Q.radius))^4) *
        (ENNReal.ofReal ((2*(1+2*B))^4 * L^2) * a + ENNReal.ofReal (Real.exp (-((B/8)^4*L^2)))) := by
  intro Q U μ μ₀ U₀ hWidth hSmall hDelta hb₁ hbR hRare
  have hb : 0 < Q.radius/2 := div_pos Q.radius_pos (by norm_num)
  have hR : 0 ≤ R := hb.le.trans hbR
  have hWidth' : Q.radius ≤ Q.width / 16 := by
    rw [le_div_iff₀ (by norm_num : 0 < (16 : ℝ)),hWidth,mul_comm Q.radius 16]
    exact mul_le_mul_of_nonneg_right hB Q.radius_pos.le
  obtain ⟨N,S,_,_,_,hCover,hCount⟩ := exists_unitScreeningGrid_local_cover hb hb₁ hbR x
  let E (i : Fin 4 → Fin N) := physicalScreeningLastJumpCellException m hm U q (unitScreeningGridCentre N i) Q.radius
  let p₀ := ENNReal.ofReal ((2*(1+2*B))^4 * L^2) * a + ENNReal.ofReal (Real.exp (-((B/8)^4*L^2)))
  refine ⟨⋃ i ∈ S, E i,S.measurableSet_biUnion (fun i _ ↦
    measurableSet_physicalScreeningLastJumpCellException m hm U q _ _),?_,?_⟩
  · intro p hp y hy
    obtain ⟨i,hi,hy'⟩ := hCover y hy
    by_contra hJump
    have hCell : p ∈ E i := by
      apply nonzero_physicalScreeningIncrement_mem_cellException m hm Q U₀ hDelta
        (unitScreeningGridCentre N i) hWidth' (screeningLastView p)
      · exact Metric.closedBall_subset_closedBall (by linarith only [Q.radius_pos]) hy'
      · exact hJump
    exact hp (mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨hi,hCell⟩⟩)
  · calc
      _ ≤ ∑ i ∈ S, μ (E i) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _i ∈ S, p₀ := Finset.sum_le_sum fun i _ ↦
        measure_physicalScreeningLastJumpCellException_le_of_origin φ W m hm hBclamp (by linarith) hε
          strength counterterm L q hWidth hSmall (unitScreeningGridCentre N i) a hRare
      _ = (S.card : ℝ≥0∞) * p₀ := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := by
        have hScale : 11 * (R / (Q.radius / 2)) = 22 * (R / Q.radius) := by ring
        rw [hScale] at hCount
        exact mul_le_mul_right' (by exact_mod_cast (ENNReal.ofReal_le_ofReal hCount)) p₀

end FixedMass
