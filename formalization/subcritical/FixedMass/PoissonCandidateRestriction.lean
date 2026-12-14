import FixedMass.PoissonCandidateOccupancy
import FixedMass.PoissonCandidateSymmetry
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Probability.Independence.Basic

/-! Borel restriction of an actual ordered Poisson candidate
configuration, retaining the relative order of candidates. -/

open Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

noncomputable section
namespace FixedMass

variable {X J : Type*} [MeasurableSpace X]

private def hitIndices (A : Set X) {n : ℕ} (u : Fin n → X) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i ↦ u i ∈ A

omit [MeasurableSpace X] in
@[simp] private theorem mem_hitIndices (A : Set X) {n : ℕ} (u : Fin n → X) (i : Fin n) :
    i ∈ hitIndices A u ↔ u i ∈ A := by classical simp [hitIndices]

omit [MeasurableSpace X] in
private theorem hitIndices_compl (A : Set X) {n : ℕ} (u : Fin n → X) :
    hitIndices Aᶜ u = (hitIndices A u)ᶜ := by
  ext i
  simp

private def selectCandidates {n : ℕ} (s : Finset (Fin n)) (u : Fin n → X) :
    CandidateConfiguration X :=
  candidateMk s.card (fun j ↦ u (s.orderIsoOfFin rfl j).1)

private theorem measurable_selectCandidates {n : ℕ} (s : Finset (Fin n)) :
    Measurable (selectCandidates (X := X) s) :=
  (measurable_candidate_mk s.card).comp
    (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)

/-- Retain exactly those candidates in the region, including marks. -/
def restrictCandidates (A : Set X) (w : CandidateConfiguration X) : CandidateConfiguration X :=
  selectCandidates (hitIndices A w.2) w.2

omit [MeasurableSpace X] in
/-- A candidate satisfying a predicate appears in the retained list
exactly when it belonged to the original list and to the region. -/
theorem exists_restrictCandidates_iff (A : Set X) (w : CandidateConfiguration X) (p : X → Prop) :
    (∃ i, p ((restrictCandidates A w).2 i)) ↔ ∃ i, w.2 i ∈ A ∧ p (w.2 i) := by
  let s := hitIndices A w.2
  let e : Fin s.card ≃o s := s.orderIsoOfFin rfl
  change (∃ i : Fin s.card, p (w.2 (e i).1)) ↔ ∃ i, w.2 i ∈ A ∧ p (w.2 i)
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨(e i).1, (mem_hitIndices A w.2 _).mp (e i).2, hi⟩
  · rintro ⟨i, hA, hi⟩
    obtain ⟨j, hj⟩ := e.surjective ⟨i, (mem_hitIndices A w.2 _).mpr hA⟩
    exact ⟨j, by simpa only [hj] using hi⟩

/-- Two configurations have the same entries if the same predicates
are realized by at least one entry. -/
def CandidateConfiguration.sameEntries (w v : CandidateConfiguration X) : Prop :=
  ∀ p : X → Prop, (∃ i : Fin w.1, p (w.2 i)) ↔ ∃ i : Fin v.1, p (v.2 i)

private def maskCell (A : Set X) {n : ℕ} (s : Finset (Fin n)) : Set (Fin n → X) :=
  {u | hitIndices A u = s}

omit [MeasurableSpace X] in
private theorem maskCell_eq_pi (A : Set X) {n : ℕ} (s : Finset (Fin n)) :
    maskCell A s = Set.pi univ (fun j ↦ if j ∈ s then A else Aᶜ) := by
  ext u
  simp only [maskCell, mem_setOf_eq, mem_univ_pi]
  constructor
  · intro h j
    by_cases hj : j ∈ s
    · simpa only [hj, if_true] using (mem_hitIndices A u j).mp (h ▸ hj)
    · simpa only [hj, if_false, mem_compl_iff] using
        (fun hA ↦ hj (h ▸ (mem_hitIndices A u j).mpr hA) : u j ∉ A)
  · intro h
    ext j
    specialize h j
    by_cases hj : j ∈ s
    · simp [hj] at h ⊢
      exact h
    · simp [hj] at h ⊢
      exact h

private theorem measurableSet_maskCell {A : Set X} (hA : MeasurableSet A)
    {n : ℕ} (s : Finset (Fin n)) : MeasurableSet (maskCell A s) := by
  rw [maskCell_eq_pi]
  exact .pi (to_countable _) fun i _ ↦ by
    split_ifs
    · exact hA
    · exact hA.compl

theorem measurable_restrictCandidates {A : Set X} (hA : MeasurableSet A) :
    Measurable (restrictCandidates A) := by
  intro S hS
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  change MeasurableSet ((fun u : Fin n → X ↦ selectCandidates (hitIndices A u) u) ⁻¹' S)
  have hEq : (fun u : Fin n → X ↦ selectCandidates (hitIndices A u) u) ⁻¹' S =
      ⋃ s : Finset (Fin n), maskCell A s ∩ (selectCandidates s ⁻¹' S) := by
    ext u
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, maskCell, mem_setOf_eq]
    exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨s, hs, h⟩ ↦ hs.symm ▸ h⟩
  rw [hEq]
  exact MeasurableSet.iUnion fun s ↦ (measurableSet_maskCell hA s).inter
    (measurable_selectCandidates s hS)

/-- Empty events in disjoint regions are independent under the
physical marked Poisson law. -/
theorem iIndepSet_avoids_poissonCandidates (μ : Measure X) [IsProbabilityMeasure μ]
    (r : ℝ≥0) (A : J → Set X) (hA : ∀ i, MeasurableSet (A i))
    (hDis : Pairwise fun i j ↦ Disjoint (A i) (A j)) :
    iIndepSet (fun i ↦ avoids (A i)) (poissonCandidates μ r) := by
  apply (iIndepSet_iff_meas_biInter fun i ↦ measurableSet_avoids (hA i)).mpr
  intro s
  have hEvent : (⋂ i ∈ s, avoids (A i)) = avoids (⋃ i ∈ s, A i) := by
    ext w
    simp only [mem_iInter, avoids, mem_setOf_eq, mem_iUnion, not_exists]
    exact ⟨fun h j i hi ↦ h i hi j, fun h i hi j ↦ h j i hi⟩
  have hUnion : MeasurableSet (⋃ i ∈ s, A i) :=
    s.measurableSet_biUnion fun i _ ↦ hA i
  have hMeasure : μ.real (⋃ i ∈ s, A i) = ∑ i ∈ s, μ.real (A i) := by
    simp only [Measure.real_def]
    rw [measure_biUnion_finset (fun i _ j _ hij ↦ hDis hij) (fun i _ ↦ hA i),
      ENNReal.toReal_sum (fun i _ ↦ measure_ne_top μ _)]
  rw [hEvent, poissonCandidates_avoids μ r hUnion, hMeasure]
  simp_rw [poissonCandidates_avoids μ r (hA _)]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le), ← Real.exp_sum]
  congr 2
  simp only [Finset.mul_sum, Finset.sum_neg_distrib]

private def conditionalCandidateLaw (μ : Measure X) (n : ℕ) : Measure (CandidateConfiguration X) :=
  (Measure.pi (fun _ : Fin n ↦ μ)).map (candidateMk n)

private instance (μ : Measure X) [IsFiniteMeasure μ] (n : ℕ) :
    IsFiniteMeasure (conditionalCandidateLaw μ n) :=
  Measure.isFiniteMeasure_map _ _

private theorem selectCandidates_map_of_mask (μ : Measure X) [IsFiniteMeasure μ]
    (A : Set X) {n : ℕ} (s : Finset (Fin n)) :
    ((Measure.pi (fun _ : Fin n ↦ μ)).restrict (maskCell A s)).map
      (fun u ↦ (selectCandidates s u, selectCandidates sᶜ u)) =
      (conditionalCandidateLaw (μ.restrict A) s.card).prod
        (conditionalCandidateLaw (μ.restrict Aᶜ) sᶜ.card) := by
  letI : Fintype {i : Fin n // i ∈ s} := Subtype.fintype (fun i ↦ i ∈ s)
  let ν (i : Fin n) := μ.restrict (if i ∈ s then A else Aᶜ)
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ X) fun i ↦ i ∈ s
  let eL : {i : Fin n // i ∈ s} ≃ Fin s.card := (s.orderIsoOfFin rfl).symm.toEquiv
  let eR : {i : Fin n // i ∉ s} ≃ Fin sᶜ.card :=
    (Equiv.subtypeEquivRight (fun i : Fin n ↦ (Finset.mem_compl (s := s) (a := i)).symm)).trans
      (sᶜ.orderIsoOfFin rfl).symm.toEquiv
  let eL' := MeasurableEquiv.piCongrLeft (fun _ : Fin s.card ↦ X) eL
  let eR' := MeasurableEquiv.piCongrLeft (fun _ : Fin sᶜ.card ↦ X) eR
  let fL := candidateMk s.card ∘ eL'
  let fR := candidateMk sᶜ.card ∘ eR'
  have hL : Measurable fL := (measurable_candidate_mk _).comp eL'.measurable
  have hR : Measurable fR := (measurable_candidate_mk _).comp eR'.measurable
  have he : MeasurePreserving e (Measure.pi ν)
      ((Measure.pi fun i : {i : Fin n // i ∈ s} ↦ ν i).prod
        (Measure.pi fun i : {i : Fin n // i ∉ s} ↦ ν i)) :=
    measurePreserving_piEquivPiSubtypeProd ν _
  have heL : MeasurePreserving eL' (Measure.pi fun i : {i : Fin n // i ∈ s} ↦ ν i)
      (Measure.pi fun _ : Fin s.card ↦ μ.restrict A) := by
    have hν (i : {i : Fin n // i ∈ s}) : ν i = μ.restrict A := by simp [ν, i.2]
    simp_rw [hν]
    exact measurePreserving_piCongrLeft (fun _ : Fin s.card ↦ μ.restrict A) eL
  have heR : MeasurePreserving eR' (Measure.pi fun i : {i : Fin n // i ∉ s} ↦ ν i)
      (Measure.pi fun _ : Fin sᶜ.card ↦ μ.restrict Aᶜ) := by
    have hν (i : {i : Fin n // i ∉ s}) : ν i = μ.restrict Aᶜ := by simp [ν, i.2]
    simp_rw [hν]
    exact measurePreserving_piCongrLeft (fun _ : Fin sᶜ.card ↦ μ.restrict Aᶜ) eR
  have hSplit : (fun u ↦ (selectCandidates s u, selectCandidates sᶜ u)) =
      Prod.map fL fR ∘ e := by
    funext u
    congr 1
    · change candidateMk s.card _ = candidateMk s.card (eL' (e u).1)
      congr 1
      funext i
      simp [selectCandidates, eL', eL, e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    · change candidateMk sᶜ.card _ = candidateMk sᶜ.card (eR' (e u).2)
      congr 1
      funext i
      simp [selectCandidates, eR', eR, e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  rw [maskCell_eq_pi, Measure.restrict_pi_pi, hSplit, ← Measure.map_map
    (hL.prodMap hR) he.measurable, he.map_eq, ← Measure.map_prod_map _ _ hL hR]
  unfold conditionalCandidateLaw
  rw [show fL = candidateMk s.card ∘ eL' from rfl, show fR = candidateMk sᶜ.card ∘ eR' from rfl,
    ← Measure.map_map (measurable_candidate_mk _) eL'.measurable,
    ← Measure.map_map (measurable_candidate_mk _) eR'.measurable, heL.map_eq, heR.map_eq]

private theorem conditionalCandidateLaw_restrict (μ : Measure X) [IsFiniteMeasure μ]
    {A : Set X} (hA : MeasurableSet A) (n : ℕ) {S T : Set (CandidateConfiguration X)}
    (hS : MeasurableSet S) (hT : MeasurableSet T) :
    conditionalCandidateLaw μ n ((restrictCandidates A ⁻¹' S) ∩
      (restrictCandidates Aᶜ ⁻¹' T)) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ≥0∞) *
        (conditionalCandidateLaw (μ.restrict A) k S *
          conditionalCandidateLaw (μ.restrict Aᶜ) (n - k) T) := by
  let ν := Measure.pi (fun _ : Fin n ↦ μ)
  let E (s : Finset (Fin n)) := maskCell A s ∩
    (fun u ↦ (selectCandidates s u, selectCandidates sᶜ u)) ⁻¹' (S ×ˢ T)
  have hE (s : Finset (Fin n)) : MeasurableSet (E s) :=
    (measurableSet_maskCell hA s).inter
      ((measurable_selectCandidates s).prodMk (measurable_selectCandidates sᶜ) (hS.prod hT))
  have hEdis : Pairwise fun i j ↦ Disjoint (E i) (E j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro u hi hj
    exact hij (hi.1.symm.trans hj.1)
  have hPart : candidateMk n ⁻¹' ((restrictCandidates A ⁻¹' S) ∩ (restrictCandidates Aᶜ ⁻¹' T)) =
      ⋃ s : Finset (Fin n), E s := by
    ext u
    simp only [mem_preimage, mem_inter_iff, mem_iUnion]
    constructor
    · rintro ⟨hl, hr⟩
      refine ⟨hitIndices A u, rfl, hl, ?_⟩
      rw [← hitIndices_compl]
      exact hr
    · rintro ⟨s, hs, hl, hr⟩
      change hitIndices A u = s at hs
      subst s
      exact ⟨hl, by rw [← hitIndices_compl] at hr; exact hr⟩
  have hEach (s : Finset (Fin n)) : ν (E s) =
      conditionalCandidateLaw (μ.restrict A) s.card S *
        conditionalCandidateLaw (μ.restrict Aᶜ) sᶜ.card T := by
    let f (u : Fin n → X) := (selectCandidates s u, selectCandidates sᶜ u)
    have hf : Measurable f := (measurable_selectCandidates s).prodMk (measurable_selectCandidates sᶜ)
    change ν (maskCell A s ∩ (f ⁻¹' (S ×ˢ T))) = _
    rw [Set.inter_comm, ← Measure.restrict_apply (hf (hS.prod hT)),
      ← Measure.map_apply hf (hS.prod hT)]
    rw [show ν = Measure.pi (fun _ : Fin n ↦ μ) from rfl, selectCandidates_map_of_mask μ A s]
    exact Measure.prod_prod _ _
  rw [conditionalCandidateLaw, Measure.map_apply (measurable_candidate_mk n)
    (((measurable_restrictCandidates hA) hS).inter ((measurable_restrictCandidates hA.compl) hT)),
    hPart, measure_iUnion hEdis hE, tsum_fintype]
  change (∑ s : Finset (Fin n), ν (E s)) = _
  simp only [hEach, Finset.card_compl, Fintype.card_fin]
  rw [← Finset.powerset_univ]
  simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    (Finset.sum_powerset_apply_card
      (fun k ↦ conditionalCandidateLaw (μ.restrict A) k S *
        conditionalCandidateLaw (μ.restrict Aᶜ) (n - k) T) (x := (Finset.univ : Finset (Fin n))))

private def candidateFactor (r : ℝ≥0) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((r : ℝ) ^ n / n.factorial)

private theorem poissonPMF_mul_choose (r : ℝ≥0) {n k : ℕ} (hk : k ≤ n) :
    poissonPMF r n * (n.choose k : ℝ≥0∞) =
      ENNReal.ofReal (Real.exp (-(r : ℝ))) * candidateFactor r k * candidateFactor r (n - k) := by
  have hC : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hK : 0 < (k.factorial : ℝ) := by positivity
  have hNK : 0 < ((n - k).factorial : ℝ) := by positivity
  have hN : 0 < (n.factorial : ℝ) := by positivity
  change ENNReal.ofReal (poissonPMFReal r n) * (n.choose k : ℝ≥0∞) = _
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul poissonPMFReal_nonneg, candidateFactor,
    candidateFactor, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [poissonPMFReal]
  field_simp
  have hPow : (r : ℝ) ^ k * (r : ℝ) ^ (n - k) = (r : ℝ) ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  linear_combination
    (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n) * hC -
      (Real.exp (-(r : ℝ)) * (n.factorial : ℝ)) * hPow

private theorem ennreal_tsum_sum_antidiagonal (F G : ℕ → ℝ≥0∞) :
    (∑' n : ℕ, ∑ p ∈ Finset.antidiagonal n, F p.1 * G p.2) =
      (∑' n : ℕ, F n) * ∑' n : ℕ, G n := by
  calc
    _ = ∑' p : Σ n : ℕ, (Finset.antidiagonal n : Set (ℕ × ℕ)), F p.2.1.1 * G p.2.1.2 := by
      rw [ENNReal.tsum_sigma' (fun p : Σ n : ℕ, (Finset.antidiagonal n : Set (ℕ × ℕ)) ↦
        F p.2.1.1 * G p.2.1.2)]
      apply tsum_congr
      intro n
      rw [tsum_fintype, ← Finset.sum_finset_coe]
    _ = ∑' p : ℕ × ℕ, F p.1 * G p.2 :=
      (Finset.sigmaAntidiagonalEquivProd.tsum_eq (fun p : ℕ × ℕ ↦ F p.1 * G p.2))
    _ = _ := by
      rw [ENNReal.tsum_prod' (f := fun p : ℕ × ℕ ↦ F p.1 * G p.2)]
      simp_rw [ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_mul_right]

private def restrictionFactor (μ : Measure X) (r : ℝ≥0) (A : Set X)
    (S : Set (CandidateConfiguration X)) : ℝ≥0∞ :=
  ∑' n, candidateFactor r n * conditionalCandidateLaw (μ.restrict A) n S

private theorem poissonCandidates_restrict_rect_factor (μ : Measure X) [IsProbabilityMeasure μ]
    (r : ℝ≥0) {A : Set X} (hA : MeasurableSet A) {S T : Set (CandidateConfiguration X)}
    (hS : MeasurableSet S) (hT : MeasurableSet T) :
    poissonCandidates μ r ((restrictCandidates A ⁻¹' S) ∩ (restrictCandidates Aᶜ ⁻¹' T)) =
      ENNReal.ofReal (Real.exp (-(r : ℝ))) * restrictionFactor μ r A S *
        restrictionFactor μ r Aᶜ T := by
  let F (k : ℕ) := candidateFactor r k * conditionalCandidateLaw (μ.restrict A) k S
  let G (k : ℕ) := candidateFactor r k * conditionalCandidateLaw (μ.restrict Aᶜ) k T
  have hPer (n : ℕ) :
      poissonPMF r n * conditionalCandidateLaw μ n ((restrictCandidates A ⁻¹' S) ∩
          (restrictCandidates Aᶜ ⁻¹' T)) =
        ENNReal.ofReal (Real.exp (-(r : ℝ))) * ∑ p ∈ Finset.antidiagonal n, F p.1 * G p.2 := by
    rw [conditionalCandidateLaw_restrict μ hA n hS hT,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ F i * G j) n,
      Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← mul_assoc, poissonPMF_mul_choose r hkn]
    simp only [F, G]
    ac_rfl
  rw [poissonCandidates, Measure.sum_apply _
    (((measurable_restrictCandidates hA) hS).inter ((measurable_restrictCandidates hA.compl) hT))]
  change (∑' n, poissonPMF r n * conditionalCandidateLaw μ n
    ((restrictCandidates A ⁻¹' S) ∩ (restrictCandidates Aᶜ ⁻¹' T))) = _
  simp_rw [hPer]
  rw [ENNReal.tsum_mul_left, ennreal_tsum_sum_antidiagonal, mul_assoc]
  rfl

/-- In the actual ordered candidate law, the retained configurations
inside and outside a measurable set are independent. -/
theorem indepFun_restrictCandidates_compl (μ : Measure X) [IsProbabilityMeasure μ]
    (r : ℝ≥0) {A : Set X} (hA : MeasurableSet A) :
    IndepFun (restrictCandidates A) (restrictCandidates Aᶜ) (poissonCandidates μ r) := by
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro S T hS hT
  let P := poissonCandidates μ r
  let a := restrictionFactor μ r A S
  let b := restrictionFactor μ r Aᶜ T
  let A₀ := restrictionFactor μ r A Set.univ
  let B₀ := restrictionFactor μ r Aᶜ Set.univ
  let c := ENNReal.ofReal (Real.exp (-(r : ℝ)))
  have hS' : P (restrictCandidates A ⁻¹' S) = c * a * B₀ := by
    simpa only [preimage_univ, inter_univ] using
      poissonCandidates_restrict_rect_factor μ r hA hS MeasurableSet.univ
  have hT' : P (restrictCandidates Aᶜ ⁻¹' T) = c * A₀ * b := by
    simpa only [preimage_univ, univ_inter] using
      poissonCandidates_restrict_rect_factor μ r hA MeasurableSet.univ hT
  have hAll : 1 = c * A₀ * B₀ := by
    simpa only [preimage_univ, univ_inter, measure_univ] using
      poissonCandidates_restrict_rect_factor μ r hA MeasurableSet.univ MeasurableSet.univ
  rw [poissonCandidates_restrict_rect_factor μ r hA hS hT]
  change c * a * b = P (restrictCandidates A ⁻¹' S) * P (restrictCandidates Aᶜ ⁻¹' T)
  rw [hS', hT']
  calc
    c * a * b = (c * a * b) * 1 := (mul_one _).symm
    _ = _ := by rw [hAll]; ac_rfl

omit [MeasurableSpace X] in
private theorem candidateMk_eq_cast {n m : ℕ} (h : n = m) (u : Fin n → X) (v : Fin m → X)
    (hEval : ∀ i, u i = v (Fin.cast h i)) : candidateMk n u = candidateMk m v := by
  subst m
  exact congrArg (candidateMk n) (funext hEval)

omit [MeasurableSpace X] in
theorem restrictCandidates_of_subset {A B : Set X} (h : B ⊆ A) (w : CandidateConfiguration X) :
    restrictCandidates B (restrictCandidates A w) = restrictCandidates B w := by
  rcases w with ⟨n,u⟩
  let s := hitIndices A u
  let eS : Fin s.card ≃o s := s.orderIsoOfFin rfl
  let v (i : Fin s.card) := u (eS i)
  let p := hitIndices B v
  let t := hitIndices B u
  let f (i : p) : t := ⟨(eS i.1).1, (mem_hitIndices B u _).mpr
    ((mem_hitIndices B v i.1).mp i.2)⟩
  have hf : StrictMono f := fun _ _ hlt ↦ eS.strictMono hlt
  have hSurj : Surjective f := by
    intro j
    have hB := (mem_hitIndices B u j.1).mp j.2
    have hA := (mem_hitIndices A u j.1).mpr (h hB)
    obtain ⟨i, hi⟩ := eS.surjective ⟨j.1,hA⟩
    have hi' : (eS i).1 = j.1 := congrArg Subtype.val hi
    refine ⟨⟨i, (mem_hitIndices B v i).mpr ?_⟩, Subtype.ext hi'⟩
    change u (eS i) ∈ B
    rwa [hi']
  let ePT := StrictMono.orderIsoOfSurjective f hf hSurj
  let eP : Fin p.card ≃o p := p.orderIsoOfFin rfl
  let eT : Fin t.card ≃o t := t.orderIsoOfFin rfl
  let e : Fin p.card ≃o Fin t.card := (eP.trans ePT).trans eT.symm
  have hCard : p.card = t.card := by
    simpa only [Fintype.card_fin] using Fintype.card_congr e.toEquiv
  have he : e = Fin.castOrderIso hCard := Subsingleton.elim _ _
  change candidateMk p.card (fun i ↦ v (eP i)) = candidateMk t.card (fun i ↦ u (eT i))
  apply candidateMk_eq_cast hCard
  intro i
  have hCompose : eT (Fin.cast hCard i) = ePT (eP i) := by
    change eT ((Fin.castOrderIso hCard) i) = _
    rw [← he]
    exact eT.apply_symm_apply _
  exact congrArg (fun j : t ↦ u j) hCompose.symm

/-- Candidate configurations restricted to disjoint Borel regions
are independent. All retained marks and their relative order are
preserved. -/
theorem indepFun_restrictCandidates_disjoint (μ : Measure X) [IsProbabilityMeasure μ]
    (r : ℝ≥0) {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hDis : Disjoint A B) :
    IndepFun (restrictCandidates A) (restrictCandidates B) (poissonCandidates μ r) := by
  have h := (indepFun_restrictCandidates_compl μ r hA).comp
    measurable_id (measurable_restrictCandidates hB)
  have hSubset : B ⊆ Aᶜ := disjoint_left.mp hDis.symm
  convert h using 1
  exact funext fun w ↦ (restrictCandidates_of_subset hSubset w).symm

/-- Every family of disjoint Borel regions gives independent
restrictions, since all previously tested regions are measurable
functions of the complementary restriction at the next region. -/
theorem iIndepFun_restrictCandidates_disjoint (μ : Measure X) [IsProbabilityMeasure μ]
    (r : ℝ≥0) (A : J → Set X) (hA : ∀ i, MeasurableSet (A i))
    (hDis : Pairwise fun i j ↦ Disjoint (A i) (A j)) :
    iIndepFun (fun i ↦ restrictCandidates (A i)) (poissonCandidates μ r) := by
  classical
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro s Z hZ
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let E (j : J) := restrictCandidates (A j) ⁻¹' Z j
    let F := ⋂ j ∈ s, E j
    have hF : MeasurableSet F := s.measurableSet_biInter fun j hj ↦
      measurable_restrictCandidates (hA j) (hZ j (Finset.mem_insert_of_mem hj))
    have hPull : restrictCandidates (A i)ᶜ ⁻¹' F = F := by
      ext w
      simp only [mem_preimage, F, mem_iInter, E]
      have hEq (j : J) (hj : j ∈ s) :
          restrictCandidates (A j) (restrictCandidates (A i)ᶜ w) = restrictCandidates (A j) w :=
        restrictCandidates_of_subset
          (disjoint_left.mp (hDis (show j ≠ i by
            intro h
            subst j
            exact hi hj))) w
      exact ⟨fun h j hj ↦ hEq j hj ▸ h j hj, fun h j hj ↦ (hEq j hj).symm ▸ h j hj⟩
    have hSplit := (indepFun_restrictCandidates_compl μ r (hA i)).measure_inter_preimage_eq_mul
      (Z i) F (hZ i (Finset.mem_insert_self i s)) hF
    rw [hPull] at hSplit
    rw [Finset.set_biInter_insert, Finset.prod_insert hi]
    change poissonCandidates μ r (restrictCandidates (A i) ⁻¹' Z i ∩ F) = _
    rw [hSplit, ih (fun j hj ↦ hZ j (Finset.mem_insert_of_mem hj))]

/-- Combine regional white-noise data and marked candidate data on
their independent source spaces. -/
theorem iIndepFun_prodIndependentSources
    {Ω Ξ Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace Y] [MeasurableSpace Z] [Fintype J]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f : J → Ω → Y} {g : J → Ξ → Z}
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i))
    (hF : iIndepFun f P) (hG : iIndepFun g Q) :
    iIndepFun (fun i (ω : Ω × Ξ) ↦ (f i ω.1, g i ω.2)) (P.prod Q) := by
  let F (ω : Ω) (i : J) := f i ω
  let G (ω : Ξ) (i : J) := g i ω
  let hf' : Measurable F := measurable_pi_lambda _ hf
  let hg' : Measurable G := measurable_pi_lambda _ hg
  let e := MeasurableEquiv.arrowProdEquivProdArrow Y Z J
  have hPair (i : J) : Measurable (fun ω : Ω × Ξ ↦ (f i ω.1, g i ω.2)) :=
    ((hf i).comp measurable_fst).prodMk ((hg i).comp measurable_snd)
  have hP := (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hf i).aemeasurable)).mp hF
  have hQ := (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hg i).aemeasurable)).mp hG
  letI (i : J) : IsProbabilityMeasure (P.map (f i)) := isProbabilityMeasure_map (hf i).aemeasurable
  letI (i : J) : IsProbabilityMeasure (Q.map (g i)) := isProbabilityMeasure_map (hg i).aemeasurable
  have he := (measurePreserving_arrowProdEquivProdArrow Y Z J
    (fun i ↦ P.map (f i)) (fun i ↦ Q.map (g i))).symm e
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hPair i).aemeasurable)).mpr
  change (P.prod Q).map (e.symm ∘ Prod.map F G) = _
  rw [← Measure.map_map e.symm.measurable (hf'.prodMap hg'),
    ← Measure.map_prod_map _ _ hf' hg', show P.map F = _ from hP, show Q.map G = _ from hQ,
    he.map_eq]
  congr 1
  funext i
  exact Measure.map_prod_map _ _ (hf i) (hg i)

end FixedMass
