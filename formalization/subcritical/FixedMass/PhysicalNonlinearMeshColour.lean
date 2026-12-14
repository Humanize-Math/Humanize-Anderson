import FixedMass.PhysicalCoarseMesh
import FixedMass.ScreeningCellColouring
import FixedMass.RegionalScreeningObservable
import FixedMass.ScreeningRegionByScale

/-! Independent physical reading regions within each colour of the
equal nonlinear source mesh. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem dist_unitCoarseGridCentre_eq_screeningGridCentre {N : ℕ} (hN₀ : 0 < N)
    (u v : Fin 4 → Fin N) :
    dist (unitCoarseGridCentre N u) (unitCoarseGridCentre N v) =
      dist (unitScreeningGridCentre N u) (unitScreeningGridCentre N v) := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast hN₀.ne'
  let a := torusProjection4 1 (fun _ : Fin 4 ↦ (1/2)/(N : ℝ))
  have hS (i : Fin 4 → Fin N) : unitCoarseGridCentre N i = unitScreeningGridCentre N i+a := by
    funext j
    change (((((i j).val : ℝ)+1/2)/(N : ℝ) : ℝ) : AddCircle (1:ℝ)) =
      (((i j).val/(N:ℝ) : ℝ) : AddCircle (1:ℝ))+(((1/2)/(N:ℝ) : ℝ) : AddCircle (1:ℝ))
    rw [← AddCircle.coe_add,add_div]
  rw [hS,hS,dist_add_right]

set_option maxHeartbeats 850000 in
theorem exists_iIndepFun_physicalMeshInput_subset_colour
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N n : ℕ} (hN : 0 < N) (b : ℕ) {M ε : ℝ} (hε : 0 < ε)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (L : ℝ) (q : Fin n → ScreeningRadius)
    (hColour : 2*(M+ε*φ.radius) ≤ (b : ℝ)/(N : ℝ))
    [∀ u : Fin 4 → Fin N, Nonempty (Metric.closedBall (unitCoarseGridCentre N u) M)]
    (C : (Fin 4 → Fin N) → Fin n → Set UnitTorus)
    (hC : ∀ u i, MeasurableSet (C u i))
    (hCsub : ∀ u i, C u i ⊆ Metric.closedBall (unitCoarseGridCentre N u) (M+ε*φ.radius)) :
    let E (u : Fin 4 → Fin N) := Metric.closedBall (unitCoarseGridCentre N u) M
    let A (u : Fin 4 → Fin N) := Metric.closedBall (unitCoarseGridCentre N u) (M+ε*φ.radius)
    ∃ colour : (Fin 4 → Fin N) → Fin ((2*b+1)^4), ∀ j,
      iIndepFun (fun u : {u // colour u = j} ↦ screeningRegionalInput φ W hε (E u.1) (A u.1)
        Metric.isClosed_closedBall.measurableSet (C u.1)) (physicalScreeningProductLaw P L q) := by
  intro E A
  obtain ⟨colour,hSep⟩ := exists_unitScreeningGrid_colouring hN b
  refine ⟨colour,?_⟩
  intro j
  let I := {u // colour u = j}
  have hSep' (u v : I) (hn : u ≠ v) :
      (b : ℝ)/(N : ℝ) < dist (unitCoarseGridCentre N u.1) (unitCoarseGridCentre N v.1) := by
    rw [dist_unitCoarseGridCentre_eq_screeningGridCentre hN]
    exact hSep u.1 v.1 (fun h ↦ hn (Subtype.ext h)) (u.2.trans v.2.symm)
  have hDisA : Pairwise fun u v : I ↦ Disjoint (A u.1) (A v.1) := by
    intro u v huv
    refine disjoint_left.2 fun p hp hq ↦ ?_
    have h₁ := Metric.mem_closedBall.1 hp
    have h₂ := Metric.mem_closedBall.1 hq
    have h := dist_triangle (unitCoarseGridCentre N u.1) p (unitCoarseGridCentre N v.1)
    rw [dist_comm (unitCoarseGridCentre N u.1) p] at h
    linarith only [h,h₁,h₂,hColour,hSep' u v huv]
  exact iIndepFun_screeningRegionalInput_family φ W hε (fun u : I ↦ E u.1) (fun u : I ↦ A u.1)
    (fun _ ↦ Metric.isClosed_closedBall.measurableSet) hDisA L q (fun u : I ↦ C u.1)
    (fun u i ↦ hC u.1 i)
    (fun u v huv i ↦ (hDisA huv).mono (hCsub u.1 i) (hCsub v.1 i))

set_option maxHeartbeats 1300000 in
theorem exists_iIndepFun_physicalNonlinearMeshInput_colour
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N n : ℕ} (hN : 0 < N) (b : ℕ) {M R ε : ℝ} (_hM : 0 ≤ M) (hε : 0 < ε)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (L : ℝ) (q : Fin n → ScreeningRadius)
    (hReach : R+screeningScheduleInputReach q ≤ M)
    (hColour : 2*(M+ε*φ.radius) ≤ (b : ℝ)/(N : ℝ))
    [∀ u : Fin 4 → Fin N, Nonempty (Metric.closedBall (unitCoarseGridCentre N u) M)] :
    let E (u : Fin 4 → Fin N) := Metric.closedBall (unitCoarseGridCentre N u) M
    let A (u : Fin 4 → Fin N) := Metric.closedBall (unitCoarseGridCentre N u) (M+ε*φ.radius)
    let C (u : Fin 4 → Fin N) (i : Fin n) :=
      Metric.closedBall (unitCoarseGridCentre N u) (R+screeningScheduleCentreReach q i)
    ∃ colour : (Fin 4 → Fin N) → Fin ((2*b+1)^4), ∀ j,
      iIndepFun (fun u : {u // colour u = j} ↦ screeningRegionalInput φ W hε (E u.1) (A u.1)
        Metric.isClosed_closedBall.measurableSet (C u.1)) (physicalScreeningProductLaw P L q) := by
  intro E A C
  have hCsub (u : Fin 4 → Fin N) (i : Fin n) : C u i ⊆ A u := by
    have hi := screeningScheduleCentreReach_le_inputReach q i
    exact Metric.closedBall_subset_closedBall ((add_le_add_left hi R).trans
      (hReach.trans (le_add_of_nonneg_right (mul_nonneg hε.le φ.radius_nonneg))))
  exact exists_iIndepFun_physicalMeshInput_subset_colour hN b hε φ W L q hColour C
    (fun _ _ ↦ Metric.isClosed_closedBall.measurableSet) hCsub

end FixedMass
