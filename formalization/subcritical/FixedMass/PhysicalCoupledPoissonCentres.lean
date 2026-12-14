import FixedMass.PhysicalCoupledHistoryMarks

/-! The two private centre lists and common exterior centre list built
from actual independent Poisson configurations. -/

open Function MeasureTheory Metric PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace NNReal

noncomputable section
namespace FixedMass

local instance physicalCoupledPoissonCentres_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

local instance physicalCoupledPoissonCentres_unitVolume : IsProbabilityMeasure (volume : Measure UnitTorus) where
  measure_univ := by rw [torusVolume4]; norm_num

def physicalCoupledPoissonCentres (q : ScreeningRadius) (A S : Set UnitTorus)
    (w₀ w₁ : CandidateConfiguration UnitTorus) : PhysicalCoupledLocationStage :=
  let l := restrictCandidates S w₀
  let r := appendCandidates (restrictCandidates A w₁,restrictCandidates (S∩Aᶜ) w₀)
  let g := restrictCandidates Sᶜ w₀
  ⟨q,l.1,r.1,g.1,l.2,r.2,g.2⟩

private theorem restrictCandidates_mem (A : Set UnitTorus) (w : CandidateConfiguration UnitTorus)
    (i : Fin (restrictCandidates A w).1) : (restrictCandidates A w).2 i ∈ A := by
  have h : ∃ j : Fin (restrictCandidates A w).1, (restrictCandidates A w).2 j = (restrictCandidates A w).2 i :=
    ⟨i,rfl⟩
  obtain ⟨j,hj,hEq⟩ := (exists_restrictCandidates_iff A w
    (fun x ↦ x = (restrictCandidates A w).2 i)).mp h
  exact hEq ▸ hj

theorem physicalCoupledPoissonCentres_exterior
    (q : ScreeningRadius) (A : Set UnitTorus) (z : UnitTorus) (R : ℝ)
    (hA : A ⊆ Metric.closedBall z R) (w₀ w₁ : CandidateConfiguration UnitTorus) :
    let s := physicalCoupledPoissonCentres q A (Metric.closedBall z R) w₀ w₁
    (∀ i, dist (s.leftCentre i) z ≤ R) ∧ (∀ i, dist (s.rightCentre i) z ≤ R) ∧
      (∀ i, R < dist (s.commonCentre i) z) := by
  intro s
  refine ⟨fun i ↦ restrictCandidates_mem _ w₀ i,?_,fun i ↦ lt_of_not_ge (restrictCandidates_mem _ w₀ i)⟩
  intro i
  let l := restrictCandidates A w₁
  let r := restrictCandidates (Metric.closedBall z R∩Aᶜ) w₀
  change dist ((appendCandidates (l,r)).2 i) z ≤ R
  have h : ∃ j, (appendCandidates (l,r)).2 j = (appendCandidates (l,r)).2 i := ⟨i,rfl⟩
  rcases (exists_appendCandidates_iff l r (fun x ↦ x = (appendCandidates (l,r)).2 i)).mp h with
    ⟨j,hj⟩ | ⟨j,hj⟩
  · rw [← hj]
    exact hA (restrictCandidates_mem A w₁ j)
  · rw [← hj]
    exact (restrictCandidates_mem (Metric.closedBall z R∩Aᶜ) w₀ j).1

def stageCentreConfiguration (s : ScreeningLocationStage) : CandidateConfiguration UnitTorus :=
  candidateMk s.count s.centre

theorem physicalCoupledPoissonCentres_left (q : ScreeningRadius) (A S : Set UnitTorus)
    (w₀ w₁ : CandidateConfiguration UnitTorus) :
    (stageCentreConfiguration (physicalCoupledPoissonCentres q A S w₀ w₁).left).sameEntries w₀ := by
  intro F
  change (∃ i : Fin (appendCandidates (restrictCandidates S w₀,restrictCandidates Sᶜ w₀)).1,
      F ((appendCandidates (restrictCandidates S w₀,restrictCandidates Sᶜ w₀)).2 i)) ↔ _
  exact exists_groupedCandidates_iff S w₀ F

theorem physicalCoupledPoissonCentres_right (q : ScreeningRadius) (A S : Set UnitTorus)
    (hAS : A ⊆ S) (w₀ w₁ : CandidateConfiguration UnitTorus) :
    (stageCentreConfiguration (physicalCoupledPoissonCentres q A S w₀ w₁).right).sameEntries
      (appendCandidates (restrictCandidates A w₁,restrictCandidates Aᶜ w₀)) := by
  intro F
  let a := restrictCandidates A w₁
  let b := restrictCandidates (S∩Aᶜ) w₀
  let c := restrictCandidates Sᶜ w₀
  change (∃ i : Fin (appendCandidates (appendCandidates (a,b),c)).1,
      F ((appendCandidates (appendCandidates (a,b),c)).2 i)) ↔
    ∃ i : Fin (appendCandidates (a,restrictCandidates Aᶜ w₀)).1,
      F ((appendCandidates (a,restrictCandidates Aᶜ w₀)).2 i)
  rw [exists_appendCandidates_iff,exists_appendCandidates_iff,exists_appendCandidates_iff]
  change (((∃ i : Fin a.1, F (a.2 i)) ∨
      ∃ i : Fin b.1, F (b.2 i)) ∨ ∃ i : Fin c.1, F (c.2 i)) ↔
    (∃ i : Fin a.1, F (a.2 i)) ∨
      ∃ i : Fin (restrictCandidates Aᶜ w₀).1, F ((restrictCandidates Aᶜ w₀).2 i)
  rw [or_assoc]
  apply or_congr Iff.rfl
  dsimp only [b,c]
  rw [exists_restrictCandidates_iff,exists_restrictCandidates_iff,exists_restrictCandidates_iff]
  constructor
  · rintro (⟨i,hi,hF⟩ | ⟨i,hi,hF⟩)
    · exact ⟨i,hi.2,hF⟩
    · exact ⟨i,fun h ↦ hi (hAS h),hF⟩
  · rintro ⟨i,hi,hF⟩
    by_cases h : w₀.2 i ∈ S
    · exact Or.inl ⟨i,⟨h,hi⟩,hF⟩
    · exact Or.inr ⟨i,h,hF⟩

theorem map_physicalCoupledPoissonCentres_right
    {Y : Type*} [MeasurableSpace Y]
    (q : ScreeningRadius) (A S : Set UnitTorus) (hA : MeasurableSet A) (hAS : A ⊆ S)
    (rate : ℝ≥0) (F : CandidateConfiguration UnitTorus → Y) (hF : Measurable F)
    (hEntries : ∀ w v, w.sameEntries v → F w = F v) :
    let ν := poissonCandidates (volume : Measure UnitTorus) rate
    (ν.prod ν).map (fun p ↦ F (stageCentreConfiguration (physicalCoupledPoissonCentres q A S p.1 p.2).right)) =
      ν.map F := by
  intro ν
  let G (p : CandidateConfiguration UnitTorus × CandidateConfiguration UnitTorus) :=
    F (appendCandidates (restrictCandidates A p.1,restrictCandidates Aᶜ p.2))
  have hG : Measurable G := hF.comp ((measurable_appendCandidates (0 : UnitTorus)).comp
    ((measurable_restrictCandidates hA).prodMap (measurable_restrictCandidates hA.compl)))
  have hEq : (fun p : CandidateConfiguration UnitTorus × CandidateConfiguration UnitTorus ↦
      F (stageCentreConfiguration (physicalCoupledPoissonCentres q A S p.1 p.2).right)) = G ∘ Prod.swap :=
    funext fun p ↦ hEntries _ _ (physicalCoupledPoissonCentres_right q A S hAS p.1 p.2)
  haveI : IsProbabilityMeasure ν := poissonCandidates_isProbabilityMeasure (volume : Measure UnitTorus) rate
  rw [hEq,← Measure.map_map hG measurable_swap,Measure.measurePreserving_swap.map_eq]
  exact law_resample_poisson_outside (0 : UnitTorus) (volume : Measure UnitTorus) rate A hA F hF
    (fun w ↦ hEntries _ _ (fun h ↦ exists_groupedCandidates_iff A w h))

/-- Process the increasing finite schedule with deterministic larger
regions for the private decisions at successive stages. -/
def physicalCoupledPoissonSchedule (z : UnitTorus) (A : Set UnitTorus) :
    ℝ → List (ScreeningRadius × CandidateConfiguration UnitTorus × CandidateConfiguration UnitTorus) →
      List PhysicalCoupledLocationStage
  | _,[] => []
  | R,(q,w₀,w₁)::ss =>
      let S := R+max 0 (q.width/2)
      physicalCoupledPoissonCentres q A (Metric.closedBall z S) w₀ w₁ ::
        physicalCoupledPoissonSchedule z A (S+q.inputReach) ss

theorem physicalCoupledPoissonSchedule_locations (z : UnitTorus) (A : Set UnitTorus)
    (R : ℝ) (hA : A ⊆ Metric.closedBall z R)
    (ss : List (ScreeningRadius × CandidateConfiguration UnitTorus × CandidateConfiguration UnitTorus)) :
    PhysicalCoupledLocationStage.LocationCondition z (physicalCoupledPoissonSchedule z A R ss) R := by
  induction ss generalizing R with
  | nil => trivial
  | cons s ss ih =>
      rcases s with ⟨q,w₀,w₁⟩
      let S := R+max 0 (q.width/2)
      have hR : R ≤ S := le_add_of_nonneg_right (le_max_left _ _)
      have hS : A ⊆ Metric.closedBall z S := hA.trans (Metric.closedBall_subset_closedBall hR)
      have hNext : A ⊆ Metric.closedBall z (S+q.inputReach) :=
        hS.trans (Metric.closedBall_subset_closedBall (le_add_of_nonneg_right q.inputReach_nonneg))
      obtain ⟨hL,hRight,hShared⟩ := physicalCoupledPoissonCentres_exterior q A z S hS w₀ w₁
      exact ⟨hL,hRight,hShared,ih (S+q.inputReach) hNext⟩

end FixedMass
