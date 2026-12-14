import FixedMass.PhysicalCoupledPoissonCentres

/-! Counting observables of the two private/common location tables,
with candidate multiplicity retained. -/

open Function MeasureTheory Metric PAM4D Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace NNReal

noncomputable section
namespace FixedMass

local instance physicalCoupledCentreCounts_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem sum_restrictCandidates_eq_sum_indicator
    {X : Type*} [MeasurableSpace X] (A : Set X) (w : CandidateConfiguration X) (F : X → ℝ) :
    (∑ i : Fin (restrictCandidates A w).1, F ((restrictCandidates A w).2 i)) =
      ∑ i : Fin w.1, A.indicator F (w.2 i) := by
  classical
  let s : Finset (Fin w.1) := Finset.univ.filter fun i ↦ w.2 i ∈ A
  let e : Fin s.card ≃o s := s.orderIsoOfFin rfl
  change (∑ i : Fin s.card, F (w.2 (e i).1)) = _
  calc
    _ = ∑ i : s, F (w.2 i.1) := Fintype.sum_equiv e.toEquiv _ _ fun _ ↦ rfl
    _ = ∑ i ∈ s, F (w.2 i) := by
      rw [← Finset.sum_attach s]
      rfl
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : w.2 i ∈ A <;> simp [hi]

theorem sum_appendCandidates_eq {X : Type*} [MeasurableSpace X]
    (u v : CandidateConfiguration X) (F : X → ℝ) :
    (∑ i : Fin (appendCandidates (u,v)).1, F ((appendCandidates (u,v)).2 i)) =
      (∑ i : Fin u.1, F (u.2 i)) + ∑ i : Fin v.1, F (v.2 i) := by
  change (∑ i : Fin (u.1+v.1), F (Fin.addCases u.2 v.2 i)) = _
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left,Fin.addCases_right]

theorem physicalCoupledPoissonCentres_left_sum (q : ScreeningRadius) (A S : Set UnitTorus)
    (w₀ w₁ : CandidateConfiguration UnitTorus) (F : UnitTorus → ℝ) :
    let s := (physicalCoupledPoissonCentres q A S w₀ w₁).left
    (∑ i : Fin s.count, F (s.centre i)) = ∑ i : Fin w₀.1, F (w₀.2 i) := by
  intro s
  let u := restrictCandidates S w₀
  let v := restrictCandidates Sᶜ w₀
  change (∑ i : Fin (appendCandidates (u,v)).1, F ((appendCandidates (u,v)).2 i)) = _
  rw [sum_appendCandidates_eq,sum_restrictCandidates_eq_sum_indicator,sum_restrictCandidates_eq_sum_indicator,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : w₀.2 i ∈ S <;> simp [hi]

theorem physicalCoupledPoissonCentres_right_sum (q : ScreeningRadius) (A S : Set UnitTorus)
    (hAS : A ⊆ S) (w₀ w₁ : CandidateConfiguration UnitTorus) (F : UnitTorus → ℝ) :
    let s := (physicalCoupledPoissonCentres q A S w₀ w₁).right
    let w := appendCandidates (restrictCandidates A w₁,restrictCandidates Aᶜ w₀)
    (∑ i : Fin s.count, F (s.centre i)) = ∑ i : Fin w.1, F (w.2 i) := by
  intro s w
  let u := restrictCandidates A w₁
  let v := restrictCandidates (S∩Aᶜ) w₀
  let c := restrictCandidates Sᶜ w₀
  let d := restrictCandidates Aᶜ w₀
  change (∑ i : Fin (appendCandidates (appendCandidates (u,v),c)).1,
      F ((appendCandidates (appendCandidates (u,v),c)).2 i)) =
    ∑ i : Fin (appendCandidates (u,d)).1, F ((appendCandidates (u,d)).2 i)
  simp only [sum_appendCandidates_eq,add_assoc]
  congr 1
  rw [sum_restrictCandidates_eq_sum_indicator,sum_restrictCandidates_eq_sum_indicator,
    sum_restrictCandidates_eq_sum_indicator,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : w₀.2 i ∈ S
  · by_cases hi' : w₀.2 i ∈ A <;> simp [hi,hi']
  · have hi' : w₀.2 i ∉ A := fun h ↦ hi (hAS h)
    simp [hi,hi']

end FixedMass
