import FixedMass.PhysicalCoupledCountedSplit
import FixedMass.PhysicalCandidateScheduleBound

/-! The conditional centre grouping keeps every physical radius and
the exact prefix sum of input reaches. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators FixedMass

namespace FixedMass
noncomputable section

theorem physicalCoupledPoissonSchedule_map_radius (z : UnitTorus) (A : Set UnitTorus) (R : ℝ)
    (ss : List (ScreeningRadius × CandidateConfiguration UnitTorus × CandidateConfiguration UnitTorus)) :
    (physicalCoupledPoissonSchedule z A R ss).map PhysicalCoupledLocationStage.radius = ss.map Prod.fst := by
  induction ss generalizing R with
  | nil => rfl
  | cons u ss ih =>
      rcases u with ⟨q,w₀,w₁⟩
      rw [physicalCoupledPoissonSchedule,List.map_cons,List.map_cons,ih]
      rfl

theorem physicalCountedCoupledPrefix_map_radius
    {n : ℕ} (k₀ k₁ : Fin (n+1) → ℕ) (q : Fin (n+1) → ScreeningRadius)
    (c₀ : ∀ i, Fin (k₀ i) → UnitTorus) (c₁ : ∀ i, Fin (k₁ i) → UnitTorus)
    (z : UnitTorus) (A : Set UnitTorus) (R : ℝ) :
    (physicalCountedCoupledPrefix k₀ k₁ q c₀ c₁ z A R).map PhysicalCoupledLocationStage.radius =
      List.ofFn (q ∘ Fin.castSucc) := by
  rw [physicalCountedCoupledPrefix,physicalCoupledPoissonSchedule_map_radius,
    physicalCountedPoissonCentres_eq_ofFn,List.map_ofFn]
  rfl

theorem physicalCountedCoupledSchedule_split_map_radius
    {n : ℕ} (k₀ k₁ : Fin (n+1) → ℕ) (q : Fin (n+1) → ScreeningRadius)
    (c₀ : ∀ i, Fin (k₀ i) → UnitTorus) (c₁ : ∀ i, Fin (k₁ i) → UnitTorus)
    (z : UnitTorus) (A : Set UnitTorus) (R : ℝ) :
    ((physicalCountedCoupledPrefix k₀ k₁ q c₀ c₁ z A R) ++
      [physicalCountedCoupledLast k₀ k₁ q c₀ c₁ z A R]).map PhysicalCoupledLocationStage.radius =
      List.ofFn q := by
  rw [← physicalCountedCoupledSchedule_split,physicalCoupledPoissonSchedule_map_radius,
    physicalCountedPoissonCentres_eq_ofFn,List.map_ofFn]
  rfl

theorem physicalCountedCoupledSchedule_split_forall
    {n : ℕ} (k₀ k₁ : Fin (n+1) → ℕ) (q : Fin (n+1) → ScreeningRadius)
    (c₀ : ∀ i, Fin (k₀ i) → UnitTorus) (c₁ : ∀ i, Fin (k₁ i) → UnitTorus)
    (z : UnitTorus) (A : Set UnitTorus) (R : ℝ) (P : ScreeningRadius → Prop) (hP : ∀ i, P (q i)) :
    ∀ a ∈ (physicalCountedCoupledPrefix k₀ k₁ q c₀ c₁ z A R) ++ [physicalCountedCoupledLast k₀ k₁ q c₀ c₁ z A R],
      P a.radius := by
  intro a ha
  have h : a.radius ∈ List.ofFn q :=
    physicalCountedCoupledSchedule_split_map_radius k₀ k₁ q c₀ c₁ z A R ▸ List.mem_map_of_mem ha
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp h
  exact hi ▸ hP i

theorem physicalCountedCoupledPrefix_inputReach_sum
    {n : ℕ} (k₀ k₁ : Fin (n+1) → ℕ) (q : Fin (n+1) → ScreeningRadius)
    (c₀ : ∀ i, Fin (k₀ i) → UnitTorus) (c₁ : ∀ i, Fin (k₁ i) → UnitTorus)
    (z : UnitTorus) (A : Set UnitTorus) (R : ℝ) :
    ((physicalCountedCoupledPrefix k₀ k₁ q c₀ c₁ z A R).map fun a ↦ a.radius.inputReach).sum =
      ∑ i : Fin n, (q i.castSucc).inputReach := by
  have hMap := congrArg (List.map ScreeningRadius.inputReach)
    (physicalCountedCoupledPrefix_map_radius k₀ k₁ q c₀ c₁ z A R)
  rw [List.map_map,List.map_ofFn] at hMap
  exact (congrArg List.sum hMap).trans List.sum_ofFn

theorem physicalCountedCoupledPrefix_location_radii
    {n : ℕ} (k₀ k₁ : Fin (n+1) → ℕ) (q : Fin (n+1) → ScreeningRadius)
    (c₀ : ∀ i, Fin (k₀ i) → UnitTorus) (c₁ : ∀ i, Fin (k₁ i) → UnitTorus)
    (z : UnitTorus) (A : Set UnitTorus) (R : ℝ)
    (proj : PhysicalCoupledLocationStage → ScreeningLocationStage)
    (hProj : ∀ a, (proj a).radius = a.radius) :
    let ss := (physicalCountedCoupledPrefix k₀ k₁ q c₀ c₁ z A R).map proj
    ∃ hN : ss.length = n, ∀ i : Fin ss.length, (ss.get i).radius = q (Fin.cast hN i).castSucc := by
  intro ss
  have hMap : ss.map ScreeningLocationStage.radius = List.ofFn (q ∘ Fin.castSucc) := by
    change (List.map proj _).map ScreeningLocationStage.radius = _
    rw [List.map_map]
    have hProj' : ScreeningLocationStage.radius ∘ proj = PhysicalCoupledLocationStage.radius := funext hProj
    rw [hProj']
    exact physicalCountedCoupledPrefix_map_radius k₀ k₁ q c₀ c₁ z A R
  have hN : ss.length = n := by simpa only [List.length_map,List.length_ofFn] using congrArg List.length hMap
  refine ⟨hN,fun i ↦ ?_⟩
  have hj : i.val < (ss.map ScreeningLocationStage.radius).length := by simpa only [List.length_map] using i.isLt
  have hk : i.val < (List.ofFn (q ∘ Fin.castSucc)).length := by simpa only [← hMap] using hj
  have h : (ss.map ScreeningLocationStage.radius)[i.val]'hj =
      (List.ofFn (q ∘ Fin.castSucc))[i.val]'hk := by
    have h' := congrArg (fun l : List ScreeningRadius ↦ l[i.val]?) hMap
    simpa only [List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hk,Option.some.injEq] using h'
  simpa only [List.getElem_map,List.getElem_ofFn,List.get_eq_getElem,comp_apply] using h

end
end FixedMass
