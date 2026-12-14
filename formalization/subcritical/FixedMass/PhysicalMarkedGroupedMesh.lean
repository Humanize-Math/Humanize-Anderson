import FixedMass.PhysicalNonlinearMeshColour

/-! Each coloured cell may jointly read any family of smaller Gaussian
and Poisson regions contained in the enclosing mesh neighborhood. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000 in
theorem exists_iIndepFun_physicalMeshInput_grouped_colour
    {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N n : ℕ} (hN : 0 < N) (b : ℕ) {M ε : ℝ} (hε : 0 < ε)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (L : ℝ) (q : Fin n → ScreeningRadius) (hColour : 2*M ≤ (b:ℝ)/(N:ℝ))
    (E A : (Fin 4 → Fin N) → T → Set UnitTorus) [∀ u i, Nonempty (E u i)]
    (hA : ∀ u i, MeasurableSet (A u i))
    (hAwithin : ∀ u i, A u i ⊆ Metric.closedBall (unitCoarseGridCentre N u) M)
    (C : (Fin 4 → Fin N) → T → Fin n → Set UnitTorus)
    (hC : ∀ u i k, MeasurableSet (C u i k))
    (hCwithin : ∀ u i k, C u i k ⊆ Metric.closedBall (unitCoarseGridCentre N u) M) :
    ∃ colour : (Fin 4 → Fin N) → Fin ((2*b+1)^4), ∀ j,
      iIndepFun (fun u : {u // colour u = j} ↦ fun p i ↦
        screeningRegionalInput φ W hε (E u.1 i) (A u.1 i) (hA u.1 i) (C u.1 i) p)
          (physicalScreeningProductLaw P L q) := by
  obtain ⟨colour,hSep⟩ := exists_unitScreeningGrid_colouring hN b
  refine ⟨colour,?_⟩
  intro j
  let I := {u // colour u = j}
  let R (u : I) := Metric.closedBall (unitCoarseGridCentre N u.1) M
  have hDist (u v : I) (hn : u ≠ v) :
      (b : ℝ)/(N : ℝ) < dist (unitCoarseGridCentre N u.1) (unitCoarseGridCentre N v.1) := by
    rw [dist_unitCoarseGridCentre_eq_screeningGridCentre hN]
    exact hSep u.1 v.1 (fun h => hn (Subtype.ext h)) (u.2.trans v.2.symm)
  have hDis : Pairwise fun u v : I => Disjoint (R u) (R v) := by
    intro u v huv
    refine disjoint_left.2 fun p hp hq => ?_
    have h₁ := Metric.mem_closedBall.1 hp
    have h₂ := Metric.mem_closedBall.1 hq
    have h := dist_triangle (unitCoarseGridCentre N u.1) p (unitCoarseGridCentre N v.1)
    rw [dist_comm (unitCoarseGridCentre N u.1) p] at h
    linarith only [h,h₁,h₂,hColour,hDist u v huv]
  exact iIndepFun_screeningRegionalInput_grouped φ W hε
    (fun u : I => E u.1) (fun u : I => A u.1) (fun u => hA u.1) R (fun u => hAwithin u.1) hDis
    L q (fun u : I => C u.1) (fun u => hC u.1) (fun u _ => R u)
    (fun _ _ => Metric.isClosed_closedBall.measurableSet) (fun u => hCwithin u.1) (fun _ _ h _ => hDis h)

end FixedMass
