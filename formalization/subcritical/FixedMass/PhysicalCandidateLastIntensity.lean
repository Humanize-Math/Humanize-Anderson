import FixedMass.PhysicalCandidateScheduleBound
import FixedMass.PoissonInsertionMonotone

/-! The physical rare-candidate tail remains valid when the last
Poisson stage is diluted during the interpolation of v9, §10.2. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal NNReal FixedMass

noncomputable section
namespace FixedMass

local instance physicalCandidateLastIntensity_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

def screeningLastJoin (p : (Ω × (Fin n → UnitTorusCandidate)) × UnitTorusCandidate) :
    Ω × (Fin (n+1) → UnitTorusCandidate) :=
  (p.1.1, Fin.snoc p.1.2 p.2)

theorem measurable_screeningLastJoin : Measurable (screeningLastJoin (Ω := Ω) (n := n)) := by
  apply (measurable_fst.comp measurable_fst).prodMk
  apply measurable_pi_lambda
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa only [Fin.snoc_last] using
      (measurable_snd : Measurable (Prod.snd : (Ω × (Fin n → UnitTorusCandidate)) × UnitTorusCandidate → _))
  · simpa only [Fin.snoc_castSucc] using (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)

theorem screeningLastJoin_view (p : Ω × (Fin (n+1) → UnitTorusCandidate)) :
    screeningLastJoin (screeningLastView p) = p := by
  apply Prod.ext
  · rfl
  · funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
      simp only [screeningLastJoin,screeningLastView,Fin.snoc_last,Fin.snoc_castSucc,Function.comp_apply]

theorem screeningLastView_join (p : (Ω × (Fin n → UnitTorusCandidate)) × UnitTorusCandidate) :
    screeningLastView (screeningLastJoin p) = p := by
  rcases p with ⟨⟨ω,u⟩,w⟩
  simp only [screeningLastJoin,screeningLastView,Fin.snoc_last,Prod.mk.injEq,true_and,and_true]
  funext j
  exact Fin.snoc_castSucc _ _ _

theorem measurePreserving_screeningLastJoin (P : Measure Ω) [SFinite P] (L : ℝ)
    (q : Fin (n+1) → ScreeningRadius) :
    MeasurePreserving screeningLastJoin
      ((physicalScreeningProductLaw P L (q ∘ Fin.castSucc)).prod
        (poissonCandidates unitTorusMarkedCentreLaw ((q (Fin.last n)).poissonRate L)))
      (physicalScreeningProductLaw P L q) := by
  refine ⟨measurable_screeningLastJoin,?_⟩
  rw [← (measurePreserving_screeningLastView P L q).map_eq,
    Measure.map_map measurable_screeningLastJoin measurable_screeningLastView,
    show screeningLastJoin ∘ screeningLastView = id from funext screeningLastJoin_view,Measure.map_id]

theorem physicalRareCandidateCount_le_insert
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω)
    (E : Set UnitTorus) (p : Ω) (w : UnitTorusCandidate) (x : UnitTorus × ℝ) :
    physicalRareCandidateCount m hm q U E (p,w) ≤
      physicalRareCandidateCount m hm q U E (p,insertCandidate x w) := by
  classical
  let f (z : UnitTorus × ℝ) : ℝ := if z.1 ∈ E ∧
      screeningEnergy m hm q U p z.1 < 5*q.delta then 1 else 0
  have hf : 0 ≤ f x := by dsimp only [f]; split_ifs <;> norm_num
  change (∑ j : Fin w.1, f (w.2 j)) ≤ ∑ j : Fin (insertCandidate x w).1, f ((insertCandidate x w).2 j)
  rw [sum_insertCandidate]
  exact le_add_of_nonneg_left hf

private theorem screeningPrefixView_join_early (i : Fin n) (p : Ω × (Fin n → UnitTorusCandidate))
    (w : UnitTorusCandidate) :
    screeningPrefixView i.castSucc.isLt (screeningLastJoin (p,w)) = screeningPrefixView i.isLt p := by
  apply Prod.ext
  · rfl
  · funext j
    simp only [screeningPrefixView,screeningLastJoin,Function.comp_apply]
    rw [show Fin.castLE i.castSucc.isLt j = (Fin.castLE i.isLt j).castSucc from Fin.ext rfl,Fin.snoc_castSucc]

private theorem screeningPrefixView_last_eq (p : Ω × (Fin (n+1) → UnitTorusCandidate)) :
    screeningPrefixView (Fin.last n).isLt p = p := by
  apply Prod.ext rfl
  funext j
  simp only [screeningPrefixView,Function.comp_apply]

set_option maxHeartbeats 850000 in
theorem physicalScheduleRareCandidateCount_le_insert_last
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (q : Fin (n+1) → ScreeningRadius)
    (r : ℝ) (E : Set UnitTorus) (p : Ω × (Fin n → UnitTorusCandidate))
    (w : UnitTorusCandidate) (x : UnitTorus × ℝ) :
    physicalScheduleRareCandidateCount m hm U q r E (screeningLastJoin (p,w)) ≤
      physicalScheduleRareCandidateCount m hm U q r E (screeningLastJoin (p,insertCandidate x w)) := by
  unfold physicalScheduleRareCandidateCount
  apply Finset.sum_le_sum
  intro i _
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · have hQ : physicalStagePrefix q (Fin.last n) = q := by
      funext j
      congr 1
    rw [hQ,screeningPrefixView_last_eq,screeningPrefixView_last_eq]
    simp only [physicalLastRareCandidateCount,screeningLastView_join]
    exact mul_le_mul_of_nonneg_left
      (physicalRareCandidateCount_le_insert m hm _ _ E p w x) (sq_nonneg _)
  · rw [screeningPrefixView_join_early,screeningPrefixView_join_early]

theorem measurable_physicalScheduleRareCandidateCount
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius)
    (r : ℝ) {E : Set UnitTorus} (hE : MeasurableSet E) :
    Measurable (physicalScheduleRareCandidateCount m hm U q r E) := by
  apply Finset.measurable_sum
  intro i _
  refine measurable_const.mul ((measurable_physicalLastRareCandidateCount m hm U
    (physicalStagePrefix q i) hE).comp ?_)
  exact measurable_fst.prodMk (measurable_pi_lambda _ fun j ↦
    (measurable_pi_apply (Fin.castLE i.isLt j)).comp measurable_snd)

set_option maxHeartbeats 950000 in
theorem measureReal_physicalScheduleRareCandidateCount_dilute_last_le
    (P : Measure Ω) [IsProbabilityMeasure P] (L m : ℝ) (hm : 0 < m)
    (U : ScreeningPotentialSection Ω) (q : Fin (n+1) → ScreeningRadius)
    (r t : ℝ) {E : Set UnitTorus} (hE : MeasurableSet E) {v : ℝ≥0} (hv : v ≤ 1) :
    ((physicalScreeningProductLaw P L (q ∘ Fin.castSucc)).prod
      (poissonCandidates unitTorusMarkedCentreLaw (v*((q (Fin.last n)).poissonRate L)))).real
        {p | t < physicalScheduleRareCandidateCount m hm U q r E (screeningLastJoin p)} ≤
      (physicalScreeningProductLaw P L q).real {p | t < physicalScheduleRareCandidateCount m hm U q r E p} := by
  let μ := physicalScreeningProductLaw P L (q ∘ Fin.castSucc)
  let rate := (q (Fin.last n)).poissonRate L
  let S := {p : Ω × (Fin (n+1) → UnitTorusCandidate) |
    t < physicalScheduleRareCandidateCount m hm U q r E p}
  have hS : MeasurableSet S := measurableSet_lt measurable_const
    (measurable_physicalScheduleRareCandidateCount m hm U q r hE)
  letI : IsProbabilityMeasure μ := physicalScreeningProductLaw_isProbabilityMeasure P L _
  have hMono := measureReal_prod_poissonCandidates_monotone_of_insert unitTorusMarkedCentreLaw μ
    (measurable_screeningLastJoin hS) (fun p x w h ↦
      lt_of_lt_of_le h (physicalScheduleRareCandidateCount_le_insert_last m hm U q r E p w x))
  have hRate : v*rate ≤ rate := mul_le_of_le_one_left (zero_le rate) hv
  refine (hMono hRate).trans_eq ?_
  change (μ.prod (poissonCandidates unitTorusMarkedCentreLaw rate)).real
    (screeningLastJoin ⁻¹' S) = (physicalScreeningProductLaw P L q).real S
  exact congrArg ENNReal.toReal
    ((measurePreserving_screeningLastJoin P L q).measure_preimage hS.nullMeasurableSet)

end FixedMass
