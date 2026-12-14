import FixedMass.PhysicalCoupledResidualEnvelope
import FixedMass.PhysicalCoupledRawMarkProjection

/-! The squared score envelope can be dominated by actual raw Poisson
counts before applying the exceptional-score tail estimate. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators FixedMass NNReal

namespace FixedMass
noncomputable section

local instance physicalCoupledResidualCountBound_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem physicalScheduleRareCandidateCount_le_total
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (m : ℝ) (hm : 0 < m)
    (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius)
    {r : ℝ} (hr : 0 < r) (hq : ∀ i, (q i).radius ≤ r)
    (E : Set UnitTorus) (p : Ω × (Fin n → UnitTorusCandidate)) :
    0 ≤ physicalScheduleRareCandidateCount m hm U q r E p ∧
      physicalScheduleRareCandidateCount m hm U q r E p ≤ ∑ i, ((p.2 i).1 : ℝ) := by
  classical
  let N (i : Fin n) := physicalLastRareCandidateCount m hm U (physicalStagePrefix q i) E
    (screeningPrefixView i.isLt p)
  have hC (i : Fin n) : 0 ≤ N i ∧ N i ≤ ((p.2 i).1 : ℝ) := by
    dsimp only [N,physicalLastRareCandidateCount,physicalRareCandidateCount]
    constructor
    · exact Finset.sum_nonneg fun _ _ ↦ by split <;> norm_num
    · have hJ : (screeningLastView (screeningPrefixView i.isLt p)).2.1 = (p.2 i).1 := rfl
      rw [← hJ]
      calc
        _ ≤ ∑ _ : Fin ((screeningLastView (screeningPrefixView i.isLt p)).2.1), (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ ↦ by split <;> norm_num
        _ = _ := by simp
  unfold physicalScheduleRareCandidateCount
  constructor
  · exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (hC i).1
  · apply Finset.sum_le_sum
    intro i _
    have hR : 0 ≤ (q i).radius/r := div_nonneg (q i).radius_pos.le hr.le
    have hSq : ((q i).radius/r)^2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ hR ((div_le_one hr).mpr (hq i)) 2
    exact (mul_le_of_le_one_left (hC i).1 hSq).trans (hC i).2

def physicalRawScheduleTotal {n : ℕ} (p : PhysicalResidualScheduleInput n) : ℝ :=
  ∑ i, (2*((p.2.1 i).1 : ℝ)+((p.2.2 i).1 : ℝ))

theorem measurable_physicalRawScheduleTotal {n : ℕ} : Measurable (physicalRawScheduleTotal (n := n)) := by
  unfold physicalRawScheduleTotal
  apply Finset.measurable_sum
  intro i _
  have h₀ : Measurable (fun p : PhysicalResidualScheduleInput n ↦ (p.2.1 i).1) :=
    measurable_candidate_length.comp ((measurable_pi_apply i).comp measurable_snd.fst)
  have h₁ : Measurable (fun p : PhysicalResidualScheduleInput n ↦ (p.2.2 i).1) :=
    measurable_candidate_length.comp ((measurable_pi_apply i).comp measurable_snd.snd)
  have hCast : Measurable (fun k : ℕ ↦ (k : ℝ)) := measurable_of_countable _
  exact ((hCast.comp h₀).const_mul 2).add (hCast.comp h₁)

private theorem restrict_count_le {X : Type*} [MeasurableSpace X] (D : Set X) (w : CandidateConfiguration X) :
    (restrictCandidates D w).1 ≤ w.1 := by
  simpa only [Fintype.card_fin] using
    Fintype.card_le_of_injective (retainedCandidateIndex D w) (retainedCandidateIndex D w).injective

theorem physicalResidual_samples_total_le_raw {n : ℕ}
    (d : C(UnitTorus, ℂ)) (A : Set UnitTorus) (S : Fin n → Set UnitTorus)
    (p : PhysicalResidualScheduleInput n) :
    (∑ i, (((physicalResidualOriginalSample d p).2 i).1 : ℝ)) +
      (∑ i, (((physicalResidualReplacementSample d A S p).2 i).1 : ℝ)) ≤ physicalRawScheduleTotal p := by
  unfold physicalRawScheduleTotal
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  change ((p.2.1 i).1 : ℝ)+((physicalRawPoissonResampling A (S i) (p.2.1 i,p.2.2 i)).1 : ℝ) ≤
    2*((p.2.1 i).1 : ℝ)+((p.2.2 i).1 : ℝ)
  let D : Set (UnitTorus × ℝ) := Prod.fst ⁻¹' A
  let v := mapCandidates (selectedUnitTorusMark (S i)) (p.2.1 i)
  have hN : (physicalRawPoissonResampling A (S i) (p.2.1 i,p.2.2 i)).1 ≤ (p.2.2 i).1+(p.2.1 i).1 :=
    Nat.add_le_add (restrict_count_le D (p.2.2 i)) (restrict_count_le Dᶜ v)
  have hR : ((physicalRawPoissonResampling A (S i) (p.2.1 i,p.2.2 i)).1 : ℝ) ≤
      ((p.2.2 i).1 : ℝ)+((p.2.1 i).1 : ℝ) := by exact_mod_cast hN
  linarith only [hR]

theorem physicalResidualGeometricScore_le_raw
    {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (strength ε counterterm m : ℝ) (hm : 0 < m) (q : Fin n → ScreeningRadius)
    {r : ℝ} (hr : 0 < r) (hq : ∀ i, (q i).radius ≤ r) (v c₀ : ℝ)
    {c₁ : ℝ} (hc : 0 ≤ c₁) (d : C(UnitTorus, ℂ))
    (A : Set UnitTorus) (S : Fin n → Set UnitTorus) (E : Set UnitTorus) (p : PhysicalResidualScheduleInput n) :
    physicalResidualGeometricScore hB strength ε counterterm m hm q r v c₀ c₁ d A S E p ≤
      |p.1.2| / v+c₀+c₁*physicalRawScheduleTotal p := by
  let U := clampedScreeningInitial hB strength ε counterterm
    (id : C(UnitTorus, ℂ) → C(UnitTorus, ℂ)) measurable_id
  have hL := (physicalScheduleRareCandidateCount_le_total m hm U q hr hq E (physicalResidualOriginalSample d p)).2
  have hR := (physicalScheduleRareCandidateCount_le_total m hm U q hr hq E (physicalResidualReplacementSample d A S p)).2
  unfold physicalResidualGeometricScore
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ hc
  exact (add_le_add hL hR).trans (physicalResidual_samples_total_le_raw d A S p)

end
end FixedMass
