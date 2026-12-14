import FixedMass.PhysicalCandidateCount
import FixedMass.ScreeningColouredRareCells
import FixedMass.PhysicalScreeningRareCount

/-! Single-stage weighted counting of the actual rare candidates, with
independence used separately in each spatial colour. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators Classical ENNReal NNReal FixedMass
noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalLastRareCandidateCount {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (q : Fin (n + 1) → ScreeningRadius)
    (E : Set UnitTorus) (p : Ω × (Fin (n + 1) → UnitTorusCandidate)) : ℝ :=
  physicalRareCandidateCount m hm (q (Fin.last n))
    (physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc)) E (screeningLastView p)

set_option maxHeartbeats 850000 in
theorem measurable_physicalRareCandidateCount {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω)
    {E : Set UnitTorus} (hE : MeasurableSet E) : Measurable (physicalRareCandidateCount m hm q U E) := by
  let R (j : ℕ) : Set (Ω × UnitTorusCandidate) :=
    {p | j < p.2.1} ∩ {p | candidateCentreAt p.2 j ∈ E ∧
      screeningEnergy m hm q U p.1 (candidateCentreAt p.2 j) < 5 * q.delta}
  have hR (j : ℕ) : MeasurableSet (R j) := by
    have hC : Measurable (fun p : Ω × UnitTorusCandidate ↦ candidateCentreAt p.2 j) :=
      (measurable_candidateCentreAt j).comp measurable_snd
    let M (p : Ω × UnitTorusCandidate) := (p.1,candidateCentreAt p.2 j)
    have hM : Measurable M := measurable_fst.prodMk hC
    let A : Set (Ω × UnitTorus) := {p | screeningEnergy m hm q U p.1 p.2 < 5 * q.delta}
    have hA : MeasurableSet A := measurableSet_lt (measurable_screeningEnergy m hm q U) measurable_const
    change MeasurableSet ((Prod.snd : Ω × UnitTorusCandidate → UnitTorusCandidate) ⁻¹'
      {w : UnitTorusCandidate | j < w.1} ∩ ((fun p : Ω × UnitTorusCandidate ↦ candidateCentreAt p.2 j) ⁻¹' E ∩ M ⁻¹' A))
    exact (measurable_snd (measurableSet_candidateCount_gt j)).inter ((hC hE).inter (hM hA))
  have hEq (p : Ω × UnitTorusCandidate) : physicalRareCandidateCount m hm q U E p =
      (∑' j, (R j).indicator (fun _ ↦ (1 : ℝ≥0∞)) p).toReal := by
    rw [tsum_eq_sum (s := Finset.range p.2.1)]
    · rw [ENNReal.toReal_sum (fun j _ ↦ by by_cases hj : p ∈ R j <;> simp [hj]),
        ← Fin.sum_univ_eq_sum_range]
      unfold physicalRareCandidateCount
      apply Finset.sum_congr rfl
      intro i _
      simp only [R,Set.indicator,mem_inter_iff,mem_setOf_eq,i.isLt,true_and,candidateCentreAt,dif_pos]
      split <;> simp
    · intro j hj
      have hN : ¬ j < p.2.1 := fun h ↦ hj (Finset.mem_range.mpr h)
      simp [R,hN]
  change Measurable (fun p ↦ physicalRareCandidateCount m hm q U E p)
  simp_rw [hEq]
  exact (Measurable.ennreal_tsum (fun j ↦ measurable_const.indicator (hR j))).ennreal_toReal

theorem measurable_physicalLastRareCandidateCount {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (q : Fin (n + 1) → ScreeningRadius)
    {E : Set UnitTorus} (hE : MeasurableSet E) : Measurable (physicalLastRareCandidateCount m hm U q E) :=
  (measurable_physicalRareCandidateCount m hm _ _ hE).comp measurable_screeningLastView

theorem measureReal_physicalLastCandidateOccupancy_ge {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (q : Fin (n+1) → ScreeningRadius)
    {L : ℝ} (hL : 1 ≤ L) (hLarge : 32 ≤ L * Real.log L) (z : UnitTorus) :
    let b := q (Fin.last n)
    (physicalScreeningProductLaw P L q).real {p | L ^ 4 ≤
      candidateOccupancy (Metric.closedBall z b.radius ×ˢ (univ : Set ℝ)) (screeningLastView p).2} ≤
        Real.exp (-(L ^ 4 * Real.log L) / 2) := by
  intro b
  let F := Metric.closedBall z b.radius ×ˢ (univ : Set ℝ)
  have hF : MeasurableSet F := Metric.isClosed_closedBall.measurableSet.prod MeasurableSet.univ
  let A := {w : UnitTorusCandidate | L ^ 4 ≤ candidateOccupancy F w}
  have hA : MeasurableSet A := measurableSet_le measurable_const (measurable_candidateOccupancy F hF)
  let ν := poissonCandidates unitTorusMarkedCentreLaw (b.poissonRate L)
  let μ := physicalScreeningProductLaw P L (q ∘ Fin.castSucc)
  have hLaw : MeasurePreserving (Prod.snd ∘ screeningLastView) (physicalScreeningProductLaw P L q) ν := by
    have hS : MeasurePreserving Prod.snd (μ.prod ν) ν := by
      refine ⟨measurable_snd,?_⟩
      rw [Measure.map_snd_prod,measure_univ,one_smul]
    exact hS.comp (measurePreserving_screeningLastView P L q)
  have hVol : unitTorusMarkedCentreLaw.real F ≤ (2 * b.radius) ^ 4 := by
    change (unitTorusMarkedCentreLaw F).toReal ≤ _
    dsimp only [F,unitTorusMarkedCentreLaw]
    rw [Measure.prod_prod,measure_univ,mul_one]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (unitTorus_volume_closedBall_le z b.radius_pos.le)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hRate : ((b.poissonRate L : ℝ≥0) : ℝ) * unitTorusMarkedCentreLaw.real F ≤ 16 * L ^ 2 := by
    change L ^ 2 * b.radius⁻¹ ^ 4 * _ ≤ _
    refine (mul_le_mul_of_nonneg_left hVol (by positivity)).trans_eq ?_
    field_simp [b.radius_pos.ne']
    ring
  have h := poissonCandidates_occupancy_v9_tail unitTorusMarkedCentreLaw (b.poissonRate L) F hF (C := 16) hL hRate
    (by norm_num; exact hLarge)
  change (physicalScreeningProductLaw P L q).real ((Prod.snd ∘ screeningLastView) ⁻¹' A) ≤ _
  rw [Measure.real,hLaw.measure_preimage hA.nullMeasurableSet]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal (Real.exp_nonneg _))

theorem measureReal_physicalLastCandidateOccupancy_union_ge {Ω I : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (q : Fin (n+1) → ScreeningRadius)
    {L : ℝ} (hL : 1 ≤ L) (hLarge : 32 ≤ L * Real.log L) (J : Finset I) (z : I → UnitTorus) :
    let b := q (Fin.last n)
    (physicalScreeningProductLaw P L q).real {p | ∃ i ∈ J, L ^ 4 ≤
      candidateOccupancy (Metric.closedBall (z i) b.radius ×ˢ (univ : Set ℝ)) (screeningLastView p).2} ≤
        (J.card : ℝ) * Real.exp (-(L ^ 4 * Real.log L) / 2) := by
  intro b
  let E (i : I) := {p : Ω × (Fin (n+1) → UnitTorusCandidate) | L ^ 4 ≤
    candidateOccupancy (Metric.closedBall (z i) b.radius ×ˢ (univ : Set ℝ)) (screeningLastView p).2}
  have hUnion : {p | ∃ i ∈ J, p ∈ E i} = ⋃ i ∈ J, E i := by ext p; simp
  change (physicalScreeningProductLaw P L q).real {p | ∃ i ∈ J, p ∈ E i} ≤ _
  rw [hUnion]
  refine (measureReal_biUnion_finset_le J E).trans ?_
  have h := Finset.sum_le_sum (s := J) (fun i _ ↦ measureReal_physicalLastCandidateOccupancy_ge P q hL hLarge (z i))
  simpa only [Finset.sum_const,nsmul_eq_mul] using h

set_option maxHeartbeats 1500000 in
theorem measure_weighted_physicalLastRareCandidateCount_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m : ℝ) (hm : 0 < m) {D B ε : ℝ} (hD : 0 ≤ D) (hB : 0 ≤ B) (hε : 0 < ε)
    (strength counterterm L : ℝ) {n : ℕ} (q : Fin (n + 1) → ScreeningRadius)
    {N : ℕ} (hN : 0 < N) (k : ℕ)
    (hScale : 2 * ((q (Fin.last n)).radius + (q (Fin.last n)).inputReach +
      screeningScheduleInputReach (q ∘ Fin.castSucc) + ε * φ.radius) ≤ (k : ℝ) / (N : ℝ))
    (hWidth : (q (Fin.last n)).width = B * (q (Fin.last n)).radius)
    (hSmall : (q (Fin.last n)).width ≤ 8) {a : ℝ} (ha : 0 ≤ a)
    (hRare :
      let Q := q (Fin.last n)
      let U := clampedScreeningInitial hD strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      physicalScreeningProductLaw P L (q ∘ Fin.castSucc)
        {p | screeningEnergy m hm Q (physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc))
          p 0 < 5 * Q.delta} ≤ ENNReal.ofReal a)
    (E : Set UnitTorus) (J : Finset (Fin 4 → Fin N))
    (hCover : ∀ z ∈ E, ∃ i ∈ J, z ∈ Metric.closedBall (unitScreeningGridCentre N i) (q (Fin.last n)).radius)
    {w cap : ℝ} (hw : w ∈ Icc 0 1) (hcap : 0 ≤ cap) (t : ℝ) :
    let μ := physicalScreeningProductLaw P L q
    let U := clampedScreeningInitial hD strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
    let Q := q (Fin.last n)
    let colours := ((2 * k + 1) ^ 4 : ℕ)
    let bound := ((2 * (1 + 2 * B)) ^ 4 * L ^ 2) * a + Real.exp (-((B / 8) ^ 4 * L ^ 2))
    let bad := {p : Ω × (Fin (n + 1) → UnitTorusCandidate) | ∃ i ∈ J,
      cap ≤ candidateOccupancy (Metric.closedBall (unitScreeningGridCentre N i) Q.radius ×ˢ (univ : Set ℝ))
        (screeningLastView p).2}
    μ.real {p | cap * (colours : ℝ) * t < w * physicalLastRareCandidateCount m hm U q E p} ≤
      μ.real bad + (colours : ℝ) * Real.exp ((Real.exp 1 - 1) * ((J.card : ℝ) * w * bound) - t) := by
  intro μ U Q colours bound bad
  classical
  let Z := Ω × (Fin (n + 1) → UnitTorusCandidate)
  let I := Fin 4 → Fin N
  obtain ⟨colour,hTail⟩ := exists_colouring_weighted_physicalScreeningLastJumpCellException_tail
    φ W m hm hD hB hε strength counterterm L q hN k hScale hWidth hSmall ha hRare
  let S (i : I) := physicalScreeningLastJumpCellException m hm U q (unitScreeningGridCentre N i) Q.radius
  let v (i : I) := if i ∈ J then w else 0
  let X (i : I) := (S i).indicator (fun _ ↦ v i)
  let A (j : Fin colours) (p : Z) := ∑ i : {i // colour i = j}, X i.1 p
  have hv (i : I) : v i ∈ Icc 0 1 := by
    unfold v
    split_ifs
    · exact hw
    · exact ⟨le_rfl,zero_le_one⟩
  have hVsum (j : Fin colours) : (∑ i : {i // colour i = j}, v i.1) ≤ (J.card : ℝ) * w := by
    let b (c : Fin colours) := ∑ i : {i // colour i = c}, v i.1
    have hb (c : Fin colours) : 0 ≤ b c := Finset.sum_nonneg fun i _ ↦ (hv i.1).1
    calc
      b j ≤ ∑ c, b c := Finset.single_le_sum (fun c _ ↦ hb c) (Finset.mem_univ _)
      _ = ∑ i : I, v i :=
        (Fintype.sum_sigma (fun i : Sigma fun c : Fin colours ↦ {i // colour i = c} ↦ v i.2.1)).symm.trans
          ((Equiv.sigmaFiberEquiv colour).sum_comp v)
      _ = _ := by
        unfold v
        rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  have hColourSum (p : Z) : (∑ j, A j p) = ∑ i, X i p := by
    unfold A
    exact (Fintype.sum_sigma (fun i : Sigma fun j : Fin colours ↦ {i // colour i = j} ↦ X i.2.1 p)).symm.trans
      ((Equiv.sigmaFiberEquiv colour).sum_comp (fun i : I ↦ X i p))
  have hCount (p : Z) (hp : p ∉ bad) : w * physicalLastRareCandidateCount m hm U q E p ≤ cap * ∑ j, A j p := by
    have hOcc (i : J) : candidateOccupancy (Metric.closedBall (unitScreeningGridCentre N i.1) Q.radius ×ˢ
        (univ : Set ℝ)) (screeningLastView p).2 ≤ cap := (lt_of_not_ge (fun h ↦ hp ⟨i.1,i.2,h⟩)).le
    have h := physicalRareCandidateCount_le_cellOccupancy m hm Q (physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc))
      E (screeningLastView p) (fun i : J ↦ unitScreeningGridCentre N i.1) Q.radius
      (fun z hz ↦ let ⟨i,hi,hiz⟩ := hCover z hz; ⟨⟨i,hi⟩,hiz⟩) hOcc
    rw [hColourSum]
    refine (mul_le_mul_of_nonneg_left h hw.1).trans_eq ?_
    rw [mul_left_comm,Finset.mul_sum]
    congr 1
    have hEq (i : J) : w * (screeningCellException m hm Q
        (physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc)) (unitScreeningGridCentre N i.1) Q.radius).indicator
        (fun _ ↦ (1 : ℝ)) (screeningLastView p) = X i.1 p := by
      by_cases hi : p ∈ S i.1
      · have hi' := hi
        change screeningLastView p ∈ screeningCellException m hm Q
          (physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc)) (unitScreeningGridCentre N i.1) Q.radius at hi'
        simp only [X,v,indicator_of_mem hi,indicator_of_mem hi',i.2,if_true,mul_one]
      · have hi' := hi
        change screeningLastView p ∉ screeningCellException m hm Q
          (physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc)) (unitScreeningGridCentre N i.1) Q.radius at hi'
        simp only [X,indicator_of_not_mem hi,indicator_of_not_mem hi',mul_zero]
    simp_rw [hEq]
    rw [Finset.univ_eq_attach J]
    refine (Finset.sum_attach J (fun i ↦ X i p)).trans ?_
    refine Finset.sum_subset (Finset.subset_univ J) ?_
    intro i _ hi
    simp only [X,v,hi,if_false,indicator_zero]
  let BadColour (j : Fin colours) : Set Z := {p | t ≤ A j p}
  have hInc : {p | cap * (colours : ℝ) * t < w * physicalLastRareCandidateCount m hm U q E p} ⊆
      bad ∪ ⋃ j, BadColour j := by
    intro p hp
    by_cases h : p ∈ bad
    · exact Or.inl h
    · right
      apply Classical.byContradiction
      intro hn
      have hA (j : Fin colours) : A j p ≤ t := (lt_of_not_ge (fun hj ↦ hn (mem_iUnion.mpr ⟨j,hj⟩))).le
      have hA' : (∑ j, A j p) ≤ (colours : ℝ) * t := by
        simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
          Finset.sum_le_sum (s := Finset.univ) (fun j (_ : j ∈ (Finset.univ : Finset (Fin colours))) ↦ hA j)
      exact (not_lt_of_ge ((hCount p h).trans ((mul_le_mul_of_nonneg_left hA' hcap).trans_eq (mul_assoc _ _ _).symm))) hp
  have hb : 0 ≤ bound := by dsimp only [bound]; positivity
  have hProb (j : Fin colours) : μ.real (BadColour j) ≤
      Real.exp ((Real.exp 1 - 1) * ((J.card : ℝ) * w * bound) - t) :=
    (hTail j (fun i ↦ v i.1) (fun i ↦ hv i.1) t).trans (Real.exp_le_exp.mpr (sub_le_sub_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hVsum j) hb)
        (sub_nonneg.mpr (Real.one_le_exp zero_le_one))) t))
  calc
    _ ≤ μ.real (bad ∪ ⋃ j, BadColour j) := measureReal_mono hInc
    _ ≤ μ.real bad + μ.real (⋃ j, BadColour j) := measureReal_union_le _ _
    _ ≤ μ.real bad + ∑ j, μ.real (BadColour j) := add_le_add_left (measureReal_iUnion_fintype_le BadColour) _
    _ ≤ _ := add_le_add_left (by
      simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
        Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ hProb j)) _

end FixedMass
