import FixedMass.PhysicalCandidateLastIntensity
import FixedMass.ActivationFreshMarks

/-! The exact add-one activation at the last stage, with the uncovered
correction omitted during the Poisson interpolation. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal FixedMass

noncomputable section
namespace FixedMass

local instance physicalCandidateOnlyInsertion_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω]

theorem exists_insertCandidate_entry_iff {X : Type*} [MeasurableSpace X]
    (x : X) (w : CandidateConfiguration X) (R : X → Prop) :
    (∃ i : Fin (insertCandidate x w).1, R ((insertCandidate x w).2 i)) ↔
      R x ∨ ∃ i : Fin w.1, R (w.2 i) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (w.1+1) ↦ X) (0 : Fin (w.1+1))).symm
  let g := e (x,w.2)
  have h₀ : g 0 = x := by
    simp only [g,e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Equiv.coe_fn_mk,
      Fin.insertNth_apply_same]
  have hs (i : Fin w.1) : g i.succ = w.2 i := by
    rw [← Fin.succAbove_zero_apply]
    simp only [g,e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Equiv.coe_fn_mk,
      Fin.insertNth_apply_succAbove]
  change (∃ i : Fin (w.1+1), R (g i)) ↔ _
  constructor
  · rintro ⟨i,hi⟩
    refine Fin.cases (fun h ↦ Or.inl (h₀ ▸ h)) (fun j h ↦ Or.inr ⟨j,hs j ▸ h⟩) i hi
  · rintro (h | ⟨i,hi⟩)
    · exact ⟨0,h₀.symm ▸ h⟩
    · exact ⟨i.succ,(hs i).symm ▸ hi⟩

def physicalActiveCandidateRegion (m : ℝ) (hm : 0 < m) (q : ScreeningRadius)
    (U : ScreeningPotentialSection Ω) (p : Ω × UnitTorusCandidate) : Set UnitTorus :=
  {y | ∃ i : Fin p.2.1, (p.2.2 i).2 ≤
      activationProbability q.delta (screeningEnergy m hm q U p.1 (p.2.2 i).1) ∧
      dist y (p.2.2 i).1 ≤ 2*q.width}

theorem physicalActiveCandidateRegion_insert (m : ℝ) (hm : 0 < m) (q : ScreeningRadius)
    (U : ScreeningPotentialSection Ω) (p : Ω) (w : UnitTorusCandidate) (x : UnitTorus) (b : ℝ) :
    let θ := activationProbability q.delta (screeningEnergy m hm q U p x)
    physicalActiveCandidateRegion m hm q U (p,insertCandidate (x,b) w) =
      if b ≤ θ then physicalActiveCandidateRegion m hm q U (p,w) ∪ Metric.closedBall x (2*q.width)
      else physicalActiveCandidateRegion m hm q U (p,w) := by
  intro θ
  classical
  ext y
  change (∃ i : Fin (insertCandidate (x,b) w).1, _) ↔ _
  rw [show (∃ i : Fin (insertCandidate (x,b) w).1, _) ↔
      (b ≤ θ ∧ dist y x ≤ 2*q.width) ∨ y ∈ physicalActiveCandidateRegion m hm q U (p,w) from
    exists_insertCandidate_entry_iff (x,b) w
      (fun z ↦ z.2 ≤ activationProbability q.delta (screeningEnergy m hm q U p z.1) ∧ dist y z.1 ≤ 2*q.width)]
  by_cases hb : b ≤ θ <;> simp [hb,Metric.mem_closedBall,or_comm]

theorem uniformMark_real_Iic (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    ActivationDecisionTree.uniformMark.real (Iic θ) = θ := by
  have hSet : Iic θ ∩ Icc 0 1 = Icc 0 θ := by
    ext u
    exact ⟨fun h ↦ ⟨h.2.1,h.1⟩,fun h ↦ ⟨h.2,h.1,h.2.trans hθ.2⟩⟩
  rw [Measure.real,ActivationDecisionTree.uniformMark,Measure.restrict_apply' measurableSet_Icc,
    hSet,Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal hθ.1]

theorem integral_insert_mark_physicalActiveCandidateRegion (m : ℝ) (hm : 0 < m) (q : ScreeningRadius)
    (U : ScreeningPotentialSection Ω) (p : Ω) (w : UnitTorusCandidate) (x : UnitTorus)
    (H : Set UnitTorus → ℂ) :
    let θ := activationProbability q.delta (screeningEnergy m hm q U p x)
    let S := physicalActiveCandidateRegion m hm q U (p,w)
    (∫ b, H (physicalActiveCandidateRegion m hm q U (p,insertCandidate (x,b) w)) - H S
        ∂ActivationDecisionTree.uniformMark) =
      (θ : ℂ) * (H (S ∪ Metric.closedBall x (2*q.width)) - H S) := by
  intro θ S
  classical
  let c := H (S ∪ Metric.closedBall x (2*q.width)) - H S
  have hθ : θ ∈ Icc (0 : ℝ) 1 := ⟨activationProfile_nonneg _,activationProfile_le_one _⟩
  have hEq (b : ℝ) : H (physicalActiveCandidateRegion m hm q U (p,insertCandidate (x,b) w)) - H S =
      (Iic θ).indicator (fun _ ↦ c) b := by
    rw [physicalActiveCandidateRegion_insert]
    by_cases hb : b ≤ θ <;> simp [hb,θ,S,c]
  rw [integral_congr_ae (ae_of_all _ hEq),integral_indicator_const _ measurableSet_Iic,
    uniformMark_real_Iic θ hθ,Complex.real_smul]

end FixedMass
