import FixedMass.PhysicalCoupledRawPoissonMarks
import FixedMass.PhysicalFreshMarkProjection
import FixedMass.PhysicalRawLabelArray
import FixedMass.PhysicalCoupledActivationTree

/-! Conditional on the original and replacement centres, the private
and common mark table selects distinct raw uniform marks. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace NNReal

noncomputable section
namespace FixedMass

local instance physicalCoupledRawMarkProjection_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private def retainedIndices {X : Type*} (A : Set X) (w : CandidateConfiguration X) : Finset (Fin w.1) := by
  classical
  exact Finset.univ.filter fun i ↦ w.2 i ∈ A

def retainedCandidateIndex {X : Type*} [MeasurableSpace X] (A : Set X) (w : CandidateConfiguration X) :
    Fin (restrictCandidates A w).1 ↪ Fin w.1 :=
  let e : Fin (retainedIndices A w).card ≃o retainedIndices A w := (retainedIndices A w).orderIsoOfFin rfl
  ⟨fun i ↦ (e i).1,fun _ _ h ↦ e.injective (Subtype.ext h)⟩

theorem retainedCandidateIndex_value_mem {X : Type*} [MeasurableSpace X] (A : Set X)
    (w : CandidateConfiguration X) (i : Fin (restrictCandidates A w).1) :
    w.2 (retainedCandidateIndex A w i) ∈ A := by
  classical
  let e : Fin (retainedIndices A w).card ≃o retainedIndices A w := (retainedIndices A w).orderIsoOfFin rfl
  have h := (e i).2
  change (e i).1 ∈ Finset.univ.filter (fun j ↦ w.2 j ∈ A) at h
  exact (Finset.mem_filter.mp h).2

theorem restrictCandidates_value_eq_retainedCandidateIndex {X : Type*} [MeasurableSpace X]
    (A : Set X) (w : CandidateConfiguration X) (i : Fin (restrictCandidates A w).1) :
    (restrictCandidates A w).2 i = w.2 (retainedCandidateIndex A w i) := rfl

private def embeddingSumOfDisjoint {α β γ : Type*} (a : α ↪ γ) (b : β ↪ γ)
    (h : ∀ i j, a i ≠ b j) : α ⊕ β ↪ γ where
  toFun := Sum.elim a b
  inj' := by
    rintro (i | j) (i' | j') hEq
    · exact congrArg Sum.inl (a.injective hEq)
    · exact (h i j' hEq).elim
    · exact (h i' j hEq.symm).elim
    · exact congrArg Sum.inr (b.injective hEq)

abbrev PhysicalRawMarkIndex (w₀ w₁ : CandidateConfiguration UnitTorus) :=
  (Fin w₀.1 × Bool) ⊕ Fin w₁.1

private def originalRawMarkEmbedding (w₀ w₁ : CandidateConfiguration UnitTorus) (S : Set UnitTorus)
    (b : Bool) : Fin (restrictCandidates S w₀).1 ↪ PhysicalRawMarkIndex w₀ w₁ :=
  ⟨fun i ↦ Sum.inl (retainedCandidateIndex S w₀ i,b),fun _ _ h ↦
    (retainedCandidateIndex S w₀).injective (congrArg Prod.fst (Sum.inl.inj h))⟩

private def replacementRawMarkEmbedding (w₀ w₁ : CandidateConfiguration UnitTorus) (A : Set UnitTorus) :
    Fin (restrictCandidates A w₁).1 ↪ PhysicalRawMarkIndex w₀ w₁ :=
  ⟨fun i ↦ Sum.inr (retainedCandidateIndex A w₁ i),fun _ _ h ↦
    (retainedCandidateIndex A w₁).injective (Sum.inr.inj h)⟩

private def rightRawMarkEmbedding (w₀ w₁ : CandidateConfiguration UnitTorus) (A S : Set UnitTorus) :
    Fin ((restrictCandidates A w₁).1+(restrictCandidates (S∩Aᶜ) w₀).1) ↪ PhysicalRawMarkIndex w₀ w₁ :=
  finSumFinEquiv.symm.toEmbedding.trans
    (embeddingSumOfDisjoint (replacementRawMarkEmbedding w₀ w₁ A)
      (originalRawMarkEmbedding w₀ w₁ (S∩Aᶜ) true) (fun _ _ h ↦ Sum.noConfusion h))

private theorem rightRawMarkEmbedding_ne_originalFalse
    (w₀ w₁ : CandidateConfiguration UnitTorus) (A S T : Set UnitTorus) (i j) :
    rightRawMarkEmbedding w₀ w₁ A S i ≠ originalRawMarkEmbedding w₀ w₁ T false j := by
  unfold rightRawMarkEmbedding
  simp only [Function.Embedding.trans_apply,Equiv.toEmbedding_apply]
  cases finSumFinEquiv.symm i with
  | inl k =>
      exact fun he ↦ Sum.noConfusion he
  | inr k =>
      intro he
      exact Bool.noConfusion (congrArg Prod.snd (Sum.inl.inj he))

private def rawCoupledMarkIndexEmbedding
    (q : ScreeningRadius) (A S : Set UnitTorus) (w₀ w₁ : CandidateConfiguration UnitTorus) :
    let s := physicalCoupledPoissonCentres q A S w₀ w₁
    ((Fin s.leftCount ⊕ Fin s.rightCount) ⊕ Fin s.commonCount) ↪ PhysicalRawMarkIndex w₀ w₁ := by
  intro s
  let eₗ := originalRawMarkEmbedding w₀ w₁ S false
  let eᵣ := rightRawMarkEmbedding w₀ w₁ A S
  let e₀ := originalRawMarkEmbedding w₀ w₁ Sᶜ false
  have hLR (i j) : eₗ i ≠ eᵣ j := Ne.symm
    (rightRawMarkEmbedding_ne_originalFalse w₀ w₁ A S S j i)
  let e := embeddingSumOfDisjoint eₗ eᵣ hLR
  refine embeddingSumOfDisjoint e e₀ ?_
  rintro (i | i) j
  · intro h
    have hIdx : retainedCandidateIndex S w₀ i = retainedCandidateIndex Sᶜ w₀ j :=
      congrArg Prod.fst (Sum.inl.inj h)
    have hₗ := retainedCandidateIndex_value_mem S w₀ i
    have h₀ := retainedCandidateIndex_value_mem Sᶜ w₀ j
    exact h₀ (hIdx ▸ hₗ)
  · exact rightRawMarkEmbedding_ne_originalFalse w₀ w₁ A S Sᶜ i j

/-- Every entry of the grouped mark table uses a distinct raw label;
the error term from dropped factors is bounded by the nominal counts. -/
theorem physicalCoupledPoissonCentres_batchSize_le_rawCount
    (q : ScreeningRadius) (A S : Set UnitTorus) (w₀ w₁ : CandidateConfiguration UnitTorus) :
    (physicalCoupledPoissonCentres q A S w₀ w₁).batchSize ≤ 2*w₀.1+w₁.1 := by
  let e := rawCoupledMarkIndexEmbedding q A S w₀ w₁
  have h := Fintype.card_le_of_injective e e.injective
  simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool] at h
  unfold PhysicalCoupledLocationStage.batchSize
  omega

theorem physicalCoupledPoissonSchedule_batchHistorySize_le_rawCount
    (z : UnitTorus) (A : Set UnitTorus) (R : ℝ)
    (ss : List (ScreeningRadius × CandidateConfiguration UnitTorus × CandidateConfiguration UnitTorus)) :
    PhysicalCoupledLocationStage.batchHistorySize (physicalCoupledPoissonSchedule z A R ss) ≤
      (ss.map fun s ↦ 2*s.2.1.1+s.2.2.1).sum := by
  induction ss generalizing R with
  | nil => exact le_rfl
  | cons p ss ih =>
      rcases p with ⟨q,w₀,w₁⟩
      let S := R+max 0 (q.width/2)
      have h := physicalCoupledPoissonCentres_batchSize_le_rawCount q A (Metric.closedBall z S) w₀ w₁
      have h' := ih (S+q.inputReach)
      exact (add_le_add h' h).trans_eq (Nat.add_comm ..)

def physicalRawCoupledMarkTable (q : ScreeningRadius) (A S : Set UnitTorus)
    (w₀ w₁ : CandidateConfiguration UnitTorus) (u : PhysicalRawMarkIndex w₀ w₁ → ℝ) :
    (physicalCoupledPoissonCentres q A S w₀ w₁).Marks :=
  let e := rawCoupledMarkIndexEmbedding q A S w₀ w₁
  ((fun i ↦ u (e (.inl (.inl i))),fun j ↦ u (e (.inl (.inr j)))),fun k ↦ u (e (.inr k)))

theorem measurePreserving_physicalRawCoupledMarkTable (q : ScreeningRadius) (A S : Set UnitTorus)
    (w₀ w₁ : CandidateConfiguration UnitTorus) :
    MeasurePreserving (physicalRawCoupledMarkTable q A S w₀ w₁)
      (Measure.pi fun _ : PhysicalRawMarkIndex w₀ w₁ ↦ ActivationDecisionTree.uniformMark)
      (physicalCoupledPoissonCentres q A S w₀ w₁).markLaw := by
  let s := physicalCoupledPoissonCentres q A S w₀ w₁
  let ν := ActivationDecisionTree.uniformMark
  let e := rawCoupledMarkIndexEmbedding q A S w₀ w₁
  have h₁ := measurePreserving_pi_comp_embedding ν e
  have h₂ := (measurePreserving_sumPiEquivProdPi_symm
    (fun _ : (Fin s.leftCount ⊕ Fin s.rightCount) ⊕ Fin s.commonCount ↦ ν)).symm
  have h₃ := (measurePreserving_sumPiEquivProdPi_symm
    (fun _ : Fin s.leftCount ⊕ Fin s.rightCount ↦ ν)).symm
  exact (h₃.prod (MeasurePreserving.id _)).comp (h₂.comp h₁)

theorem measurePreserving_physicalRawCoupledMarkTable_from_labels
    (q : ScreeningRadius) (A S : Set UnitTorus) (w₀ w₁ : CandidateConfiguration UnitTorus) :
    let ν := ActivationDecisionTree.uniformMark
    MeasurePreserving ((physicalRawCoupledMarkTable q A S w₀ w₁) ∘
      (physicalRawLabelArray (n := w₀.1) (k := w₁.1)))
      ((Measure.pi fun _ : Fin w₀.1 ↦ ν.prod ν).prod (Measure.pi fun _ : Fin w₁.1 ↦ ν))
      (physicalCoupledPoissonCentres q A S w₀ w₁).markLaw :=
  (measurePreserving_physicalRawCoupledMarkTable q A S w₀ w₁).comp
    (measurePreserving_physicalRawLabelArray w₀.1 w₁.1)

def originalWithPrimaryRawMarks (w₀ w₁ : CandidateConfiguration UnitTorus)
    (u : PhysicalRawMarkIndex w₀ w₁ → ℝ) : UnitTorusCandidate :=
  candidateMk w₀.1 (fun i ↦ (w₀.2 i,u (.inl (i,false))))

def originalWithDoubleRawMarks (w₀ w₁ : CandidateConfiguration UnitTorus)
    (u : PhysicalRawMarkIndex w₀ w₁ → ℝ) : CandidateConfiguration (UnitTorus × (ℝ × ℝ)) :=
  candidateMk w₀.1 (fun i ↦ (w₀.2 i,(u (.inl (i,false)),u (.inl (i,true)))))

def originalWithSecondaryRawMarks (w₀ w₁ : CandidateConfiguration UnitTorus)
    (u : PhysicalRawMarkIndex w₀ w₁ → ℝ) : UnitTorusCandidate :=
  candidateMk w₀.1 (fun i ↦ (w₀.2 i,u (.inl (i,true))))

def replacementWithRawMarks (w₀ w₁ : CandidateConfiguration UnitTorus)
    (u : PhysicalRawMarkIndex w₀ w₁ → ℝ) : UnitTorusCandidate :=
  candidateMk w₁.1 (fun i ↦ (w₁.2 i,u (.inr i)))

theorem physicalRawCoupledMarkTable_left_eq_grouped
    (q : ScreeningRadius) (A S : Set UnitTorus) (w₀ w₁ : CandidateConfiguration UnitTorus)
    (u : PhysicalRawMarkIndex w₀ w₁ → ℝ) :
    let s := physicalCoupledPoissonCentres q A S w₀ w₁
    let v := physicalRawCoupledMarkTable q A S w₀ w₁ u
    let w := originalWithPrimaryRawMarks w₀ w₁ u
    s.left.marked (Fin.addCases v.1.1 v.2) =
      appendCandidates (restrictCandidates (Prod.fst ⁻¹' S) w,restrictCandidates (Prod.fst ⁻¹' S)ᶜ w) := by
  intro s v w
  change candidateMk (s.leftCount+s.commonCount)
    (fun i ↦ (Fin.addCases s.leftCentre s.commonCentre i,Fin.addCases v.1.1 v.2 i)) =
      candidateMk (s.leftCount+s.commonCount)
        (Fin.addCases (restrictCandidates (Prod.fst ⁻¹' S) w).2 (restrictCandidates (Prod.fst ⁻¹' S)ᶜ w).2)
  congr 1
  funext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;>
    simp only [Fin.addCases_left,Fin.addCases_right] <;> rfl

theorem physicalRawCoupledMarkTable_right_eq_grouped
    (q : ScreeningRadius) (A S : Set UnitTorus) (w₀ w₁ : CandidateConfiguration UnitTorus)
    (u : PhysicalRawMarkIndex w₀ w₁ → ℝ) :
    let s := physicalCoupledPoissonCentres q A S w₀ w₁
    let v := physicalRawCoupledMarkTable q A S w₀ w₁ u
    let w := originalWithPrimaryRawMarks w₀ w₁ u
    let d := originalWithSecondaryRawMarks w₀ w₁ u
    let n := replacementWithRawMarks w₀ w₁ u
    s.right.marked (Fin.addCases v.1.2 v.2) = appendCandidates
      (appendCandidates (restrictCandidates (Prod.fst ⁻¹' A) n,
        restrictCandidates (Prod.fst ⁻¹' (S∩Aᶜ)) d),restrictCandidates (Prod.fst ⁻¹' S)ᶜ w) := by
  intro s v w d n
  let a := restrictCandidates (Prod.fst ⁻¹' A) n
  let b := restrictCandidates (Prod.fst ⁻¹' (S∩Aᶜ)) d
  let c := restrictCandidates (Prod.fst ⁻¹' S)ᶜ w
  have hCommon : s.common.marked v.2 = c := rfl
  have hPrivate : s.rightPrivate.marked v.1.2 = appendCandidates (a,b) := by
    change candidateMk (a.1+b.1) (fun i ↦ (Fin.addCases
        (restrictCandidates A w₁).2 (restrictCandidates (S∩Aᶜ) w₀).2 i,v.1.2 i)) =
      candidateMk (a.1+b.1) (Fin.addCases a.2 b.2)
    congr 1
    funext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · have hMark : v.1.2 (j.castAdd b.1) = u (.inr (retainedCandidateIndex A w₁ j)) := by
        have hI : finSumFinEquiv.symm (j.castAdd b.1) = Sum.inl j := finSumFinEquiv_symm_apply_castAdd j
        simp only [v,physicalRawCoupledMarkTable,rawCoupledMarkIndexEmbedding,embeddingSumOfDisjoint,
          Function.Embedding.coeFn_mk,Sum.elim_inl,Sum.elim_inr,rightRawMarkEmbedding,Function.Embedding.trans_apply,
          Equiv.toEmbedding_apply,replacementRawMarkEmbedding]
        exact congrArg (fun i : Fin a.1 ⊕ Fin b.1 ↦ u (Sum.elim
          (replacementRawMarkEmbedding w₀ w₁ A) (originalRawMarkEmbedding w₀ w₁ (S∩Aᶜ) true) i)) hI
      rw [Fin.addCases_left,Fin.addCases_left,hMark]
      rfl
    · have hMark : v.1.2 (j.natAdd a.1) = u (.inl (retainedCandidateIndex (S∩Aᶜ) w₀ j,true)) := by
        have hI : finSumFinEquiv.symm (j.natAdd a.1) = Sum.inr j := finSumFinEquiv_symm_apply_natAdd j
        simp only [v,physicalRawCoupledMarkTable,rawCoupledMarkIndexEmbedding,embeddingSumOfDisjoint,
          Function.Embedding.coeFn_mk,Sum.elim_inl,Sum.elim_inr,rightRawMarkEmbedding,Function.Embedding.trans_apply,
          Equiv.toEmbedding_apply,originalRawMarkEmbedding]
        exact congrArg (fun i : Fin a.1 ⊕ Fin b.1 ↦ u (Sum.elim
          (replacementRawMarkEmbedding w₀ w₁ A) (originalRawMarkEmbedding w₀ w₁ (S∩Aᶜ) true) i)) hI
      rw [Fin.addCases_right,Fin.addCases_right,hMark]
      rfl
  have hOuter : s.right.marked (Fin.addCases v.1.2 v.2) =
      appendCandidates (s.rightPrivate.marked v.1.2,s.common.marked v.2) := by
    change candidateMk (s.rightCount+s.commonCount)
      (fun i ↦ (Fin.addCases s.rightCentre s.commonCentre i,Fin.addCases v.1.2 v.2 i)) =
        candidateMk (s.rightCount+s.commonCount)
          (Fin.addCases (s.rightPrivate.marked v.1.2).2 (s.common.marked v.2).2)
    congr 1
    funext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp only [Fin.addCases_left,Fin.addCases_right] <;> rfl
  rw [hOuter,hPrivate,hCommon]

theorem physicalRawCoupledMarkTable_right_sameEntries_resampling
    (q : ScreeningRadius) (A S : Set UnitTorus) (hAS : A ⊆ S)
    (w₀ w₁ : CandidateConfiguration UnitTorus) (u : PhysicalRawMarkIndex w₀ w₁ → ℝ) :
    let s := physicalCoupledPoissonCentres q A S w₀ w₁
    let v := physicalRawCoupledMarkTable q A S w₀ w₁ u
    (s.right.marked (Fin.addCases v.1.2 v.2)).sameEntries
      (physicalRawPoissonResampling A S (originalWithDoubleRawMarks w₀ w₁ u,replacementWithRawMarks w₀ w₁ u)) := by
  intro s v
  rw [physicalRawCoupledMarkTable_right_eq_grouped q A S w₀ w₁ u]
  intro F
  let w := originalWithPrimaryRawMarks w₀ w₁ u
  let d := originalWithSecondaryRawMarks w₀ w₁ u
  let n := replacementWithRawMarks w₀ w₁ u
  let w' := mapCandidates (selectedUnitTorusMark S) (originalWithDoubleRawMarks w₀ w₁ u)
  let a := restrictCandidates (Prod.fst ⁻¹' A) n
  let b := restrictCandidates (Prod.fst ⁻¹' (S∩Aᶜ)) d
  let c := restrictCandidates (Prod.fst ⁻¹' S)ᶜ w
  let B : Set (UnitTorus × ℝ) := Prod.fst ⁻¹' A
  change (∃ i, F ((appendCandidates (appendCandidates (a,b),c)).2 i)) ↔
      ∃ i, F ((appendCandidates (a,restrictCandidates Bᶜ w')).2 i)
  rw [exists_appendCandidates_iff,exists_appendCandidates_iff,exists_appendCandidates_iff,or_assoc]
  apply or_congr Iff.rfl
  dsimp only [b,c]
  rw [exists_restrictCandidates_iff,exists_restrictCandidates_iff,exists_restrictCandidates_iff]
  have hSec (i : Fin w₀.1) (hi : w₀.2 i ∈ S) : w'.2 i = d.2 i := by
    simp only [w',d,mapCandidates,originalWithDoubleRawMarks,originalWithSecondaryRawMarks,
      selectedUnitTorusMark,candidateMk,hi,if_true]
  have hPri (i : Fin w₀.1) (hi : w₀.2 i ∉ S) : w'.2 i = w.2 i := by
    simp only [w',w,mapCandidates,originalWithDoubleRawMarks,originalWithPrimaryRawMarks,
      selectedUnitTorusMark,candidateMk,hi,if_false]
  constructor
  · rintro (⟨i,hi,hF⟩ | ⟨i,hi,hF⟩)
    · exact ⟨i,hi.2,by rwa [hSec i hi.1]⟩
    · exact ⟨i,fun h ↦ hi (hAS h),by rwa [hPri i hi]⟩
  · rintro ⟨i,hi,hF⟩
    by_cases h : w₀.2 i ∈ S
    · exact Or.inl ⟨i,⟨h,hi⟩,by rwa [hSec i h] at hF⟩
    · exact Or.inr ⟨i,h,by rwa [hPri i h] at hF⟩

theorem physicalRawCoupledMarkTable_left_sum_eq_primary
    (q : ScreeningRadius) (A S : Set UnitTorus) (w₀ w₁ : CandidateConfiguration UnitTorus)
    (u : PhysicalRawMarkIndex w₀ w₁ → ℝ) (F : UnitTorus × ℝ → ℝ) :
    let s := physicalCoupledPoissonCentres q A S w₀ w₁
    let v := physicalRawCoupledMarkTable q A S w₀ w₁ u
    let w := s.left.marked (Fin.addCases v.1.1 v.2)
    let w' := originalWithPrimaryRawMarks w₀ w₁ u
    (∑ i : Fin w.1, F (w.2 i)) = ∑ i : Fin w'.1, F (w'.2 i) := by
  intro s v w w'
  rw [show w = appendCandidates (restrictCandidates (Prod.fst ⁻¹' S) w',
    restrictCandidates (Prod.fst ⁻¹' S)ᶜ w') from physicalRawCoupledMarkTable_left_eq_grouped q A S w₀ w₁ u]
  rw [sum_appendCandidates_eq,sum_restrictCandidates_eq_sum_indicator,
    sum_restrictCandidates_eq_sum_indicator,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : (w'.2 i).1 ∈ S
  · have hi₀ : w'.2 i ∈ Prod.fst ⁻¹' S := hi
    have hi₁ : w'.2 i ∉ (Prod.fst ⁻¹' S)ᶜ := fun h ↦ h hi₀
    simp only [indicator_of_mem hi₀,indicator_of_not_mem hi₁,add_zero]
  · have hi₀ : w'.2 i ∉ Prod.fst ⁻¹' S := hi
    have hi₁ : w'.2 i ∈ (Prod.fst ⁻¹' S)ᶜ := hi
    simp only [indicator_of_not_mem hi₀,indicator_of_mem hi₁,zero_add]

theorem physicalRawCoupledMarkTable_right_sum_eq_resampling
    (q : ScreeningRadius) (A S : Set UnitTorus) (hAS : A ⊆ S)
    (w₀ w₁ : CandidateConfiguration UnitTorus) (u : PhysicalRawMarkIndex w₀ w₁ → ℝ)
    (F : UnitTorus × ℝ → ℝ) :
    let s := physicalCoupledPoissonCentres q A S w₀ w₁
    let v := physicalRawCoupledMarkTable q A S w₀ w₁ u
    let w := s.right.marked (Fin.addCases v.1.2 v.2)
    let w' := physicalRawPoissonResampling A S
      (originalWithDoubleRawMarks w₀ w₁ u,replacementWithRawMarks w₀ w₁ u)
    (∑ i : Fin w.1, F (w.2 i)) = ∑ i : Fin w'.1, F (w'.2 i) := by
  intro s v w w'
  let a := restrictCandidates (Prod.fst ⁻¹' A) (replacementWithRawMarks w₀ w₁ u)
  let b₀ := originalWithSecondaryRawMarks w₀ w₁ u
  let c₀ := originalWithPrimaryRawMarks w₀ w₁ u
  let d₀ := mapCandidates (selectedUnitTorusMark S) (originalWithDoubleRawMarks w₀ w₁ u)
  rw [show w = appendCandidates (appendCandidates (a,restrictCandidates (Prod.fst ⁻¹' (S∩Aᶜ)) b₀),
    restrictCandidates (Prod.fst ⁻¹' S)ᶜ c₀) from physicalRawCoupledMarkTable_right_eq_grouped q A S w₀ w₁ u]
  change _ = ∑ i : Fin (appendCandidates (a,restrictCandidates (Prod.fst ⁻¹' A)ᶜ d₀)).1,
    F ((appendCandidates (a,restrictCandidates (Prod.fst ⁻¹' A)ᶜ d₀)).2 i)
  simp only [sum_appendCandidates_eq,add_assoc]
  congr 1
  rw [sum_restrictCandidates_eq_sum_indicator,sum_restrictCandidates_eq_sum_indicator,
    sum_restrictCandidates_eq_sum_indicator]
  change (∑ i : Fin w₀.1, (Prod.fst ⁻¹' (S∩Aᶜ)).indicator F (b₀.2 i)) +
    (∑ i : Fin w₀.1, ((Prod.fst ⁻¹' S)ᶜ).indicator F (c₀.2 i)) =
    ∑ i : Fin w₀.1, ((Prod.fst ⁻¹' A)ᶜ).indicator F (d₀.2 i)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hD₁ : w₀.2 i ∈ S → d₀.2 i = b₀.2 i := by
    intro hi
    simp only [d₀,b₀,mapCandidates,originalWithDoubleRawMarks,originalWithSecondaryRawMarks,
      selectedUnitTorusMark,candidateMk,hi,if_true]
  have hD₀ : w₀.2 i ∉ S → d₀.2 i = c₀.2 i := by
    intro hi
    simp only [d₀,c₀,mapCandidates,originalWithDoubleRawMarks,originalWithPrimaryRawMarks,
      selectedUnitTorusMark,candidateMk,hi,if_false]
  by_cases hS : w₀.2 i ∈ S
  · rw [hD₁ hS]
    have hc : c₀.2 i ∉ (Prod.fst ⁻¹' S)ᶜ := fun h ↦ h hS
    rw [indicator_of_not_mem hc,add_zero]
    by_cases hA : w₀.2 i ∈ A
    · have hB : b₀.2 i ∉ Prod.fst ⁻¹' (S∩Aᶜ) := fun h ↦ h.2 hA
      have hB' : b₀.2 i ∉ (Prod.fst ⁻¹' A)ᶜ := fun h ↦ h hA
      simp only [indicator_of_not_mem hB,indicator_of_not_mem hB']
    · have hB : b₀.2 i ∈ Prod.fst ⁻¹' (S∩Aᶜ) := ⟨hS,hA⟩
      have hB' : b₀.2 i ∈ (Prod.fst ⁻¹' A)ᶜ := hA
      simp only [indicator_of_mem hB,indicator_of_mem hB']
  · rw [hD₀ hS]
    have hb : b₀.2 i ∉ Prod.fst ⁻¹' (S∩Aᶜ) := fun h ↦ hS h.1
    have hc : c₀.2 i ∈ (Prod.fst ⁻¹' S)ᶜ := hS
    have hc' : c₀.2 i ∈ (Prod.fst ⁻¹' A)ᶜ := fun h ↦ hS (hAS h)
    simp only [indicator_of_not_mem hb,indicator_of_mem hc,indicator_of_mem hc',zero_add]

def PhysicalRawScheduleMarks :
    List (ScreeningRadius × CandidateConfiguration UnitTorus × CandidateConfiguration UnitTorus) → Type
  | [] => Unit
  | (_,w₀,w₁)::ss => (PhysicalRawMarkIndex w₀ w₁ → ℝ) × PhysicalRawScheduleMarks ss

instance physicalRawScheduleMarks_measurableSpace :
    (ss : List (ScreeningRadius × CandidateConfiguration UnitTorus × CandidateConfiguration UnitTorus)) →
      MeasurableSpace (PhysicalRawScheduleMarks ss)
  | [] => inferInstanceAs (MeasurableSpace Unit)
  | (_,w₀,w₁)::ss =>
      letI := physicalRawScheduleMarks_measurableSpace ss
      inferInstanceAs (MeasurableSpace ((PhysicalRawMarkIndex w₀ w₁ → ℝ) × PhysicalRawScheduleMarks ss))

def physicalRawScheduleMarkLaw :
    (ss : List (ScreeningRadius × CandidateConfiguration UnitTorus × CandidateConfiguration UnitTorus)) →
      Measure (PhysicalRawScheduleMarks ss)
  | [] => Measure.dirac ()
  | (_,w₀,w₁)::ss =>
      (Measure.pi (fun _ : PhysicalRawMarkIndex w₀ w₁ ↦ ActivationDecisionTree.uniformMark)).prod
        (physicalRawScheduleMarkLaw ss)

instance physicalRawScheduleMarkLaw_probability :
    (ss : List (ScreeningRadius × CandidateConfiguration UnitTorus × CandidateConfiguration UnitTorus)) →
      IsProbabilityMeasure (physicalRawScheduleMarkLaw ss)
  | [] => inferInstanceAs (IsProbabilityMeasure (Measure.dirac ()))
  | (_,w₀,w₁)::ss =>
      letI : IsProbabilityMeasure (physicalRawScheduleMarkLaw ss) := physicalRawScheduleMarkLaw_probability ss
      letI : IsProbabilityMeasure
        (Measure.pi fun _ : PhysicalRawMarkIndex w₀ w₁ ↦ ActivationDecisionTree.uniformMark) :=
          Measure.pi.instIsProbabilityMeasure _
      inferInstanceAs (IsProbabilityMeasure
        ((Measure.pi (fun _ : PhysicalRawMarkIndex w₀ w₁ ↦ ActivationDecisionTree.uniformMark)).prod
          (physicalRawScheduleMarkLaw ss)))

def physicalRawCoupledScheduleMarkTable (z : UnitTorus) (A : Set UnitTorus) :
    (R : ℝ) →
    (ss : List (ScreeningRadius × CandidateConfiguration UnitTorus × CandidateConfiguration UnitTorus)) →
    PhysicalRawScheduleMarks ss → PhysicalCoupledLocationStage.HistoryMarks (physicalCoupledPoissonSchedule z A R ss)
  | _,[],_ => ()
  | R,(q,w₀,w₁)::ss,u =>
      let S := R+max 0 (q.width/2)
      (physicalRawCoupledMarkTable q A (Metric.closedBall z S) w₀ w₁ u.1,
        physicalRawCoupledScheduleMarkTable z A (S+q.inputReach) ss u.2)

theorem measurePreserving_physicalRawCoupledScheduleMarkTable
    (z : UnitTorus) (A : Set UnitTorus) (R : ℝ)
    (ss : List (ScreeningRadius × CandidateConfiguration UnitTorus × CandidateConfiguration UnitTorus)) :
    MeasurePreserving (physicalRawCoupledScheduleMarkTable z A R ss)
      (physicalRawScheduleMarkLaw ss)
      (PhysicalCoupledLocationStage.historyMarkLaw (physicalCoupledPoissonSchedule z A R ss)) := by
  induction ss generalizing R with
  | nil =>
      have hEq : physicalRawCoupledScheduleMarkTable z A R [] = id := by
        funext u
        cases u
        rfl
      rw [hEq]
      exact MeasurePreserving.id _
  | cons p ss ih =>
      rcases p with ⟨q,w₀,w₁⟩
      let S := R+max 0 (q.width/2)
      exact (measurePreserving_physicalRawCoupledMarkTable q A (Metric.closedBall z S) w₀ w₁).prod
        (ih (S+q.inputReach))

theorem integral_physicalRawCoupledScheduleMarkTable
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    (z : UnitTorus) (A : Set UnitTorus) (R : ℝ)
    (ss : List (ScreeningRadius × CandidateConfiguration UnitTorus × CandidateConfiguration UnitTorus))
    (F : Ω × PhysicalCoupledLocationStage.HistoryMarks (physicalCoupledPoissonSchedule z A R ss) → ℂ)
    (hF : Measurable F) :
    (∫ p : Ω × PhysicalRawScheduleMarks ss, F (p.1,physicalRawCoupledScheduleMarkTable z A R ss p.2)
      ∂μ.prod (physicalRawScheduleMarkLaw ss)) =
      ∫ p, F p ∂μ.prod (PhysicalCoupledLocationStage.historyMarkLaw (physicalCoupledPoissonSchedule z A R ss)) := by
  have h := (MeasurePreserving.id μ).prod (measurePreserving_physicalRawCoupledScheduleMarkTable z A R ss)
  rw [← h.map_eq,integral_map h.measurable.aemeasurable hF.aestronglyMeasurable]
  rfl

end FixedMass
