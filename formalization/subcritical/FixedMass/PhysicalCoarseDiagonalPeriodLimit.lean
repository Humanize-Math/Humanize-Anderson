import FixedMass.PhysicalCoarseTestDilation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The growing-period diagonal norm transfer in v9, §5.1. The input
profiles are controlled on the centered representative cube. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

def centeredCoarsePeriodCell (L : ℝ) : Set (Coordinates 4) :=
  univ.pi (fun _ ↦ Ico (-(L/2)) (L/2))

theorem measurableSet_centeredCoarsePeriodCell (L : ℝ) : MeasurableSet (centeredCoarsePeriodCell L) :=
  MeasurableSet.pi countable_univ fun _ _ ↦ measurableSet_Ico

theorem measurePreserving_torusProjection4_centered (L : ℝ) [Fact (0 < L)] :
    MeasurePreserving (torusProjection4 L) ((volume : Measure (Coordinates 4)).restrict (centeredCoarsePeriodCell L)) volume := by
  have h₁ : ∀ i : Fin 4, MeasurePreserving (fun x : ℝ ↦ (x : AddCircle L))
      (volume.restrict (Ico (-(L/2)) (L/2))) volume := by
    intro _
    rw [restrict_Ico_eq_restrict_Ioc]
    simpa only [show -(L/2)+L = L/2 by ring] using AddCircle.measurePreserving_mk L (-(L/2))
  have h := measurePreserving_pi (fun _ : Fin 4 ↦ volume.restrict (Ico (-(L/2)) (L/2)))
    (fun _ : Fin 4 ↦ (volume : Measure (AddCircle L))) h₁
  rw [centeredCoarsePeriodCell,volume_pi,Measure.restrict_pi_pi]
  exact h

theorem eventually_mem_centeredCoarsePeriodCell {ι : Type*} {l : Filter ι} {L : ι → ℝ}
    (hL : Tendsto L l atTop) (x : Coordinates 4) : ∀ᶠ i in l, x ∈ centeredCoarsePeriodCell (L i) := by
  filter_upwards [hL.eventually_ge_atTop (2*‖x‖+1)] with i hi
  apply mem_univ_pi.2
  intro j
  have h := abs_le.1 ((Real.norm_eq_abs (x j)) ▸ norm_le_pi_norm x j)
  exact ⟨by linarith only [h.1,hi],by linarith only [h.2,hi]⟩

set_option maxHeartbeats 850000 in
theorem tendsto_coarsePeriodic_diagonal_sq_integral {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (L : ι → ℝ) (hL₀ : ∀ i, 0 < L i) (hL : Tendsto L l atTop)
    (F : ∀ i, PAMTorus (L i) → ℝ) (f bound : Coordinates 4 → ℝ)
    (hF : ∀ i, letI : Fact (0 < L i) := ⟨hL₀ i⟩; Measurable (F i))
    (hBound : ∀ᶠ i in l, ∀ x ∈ centeredCoarsePeriodCell (L i), |F i (torusProjection4 (L i) x)| ≤ bound x)
    (hBoundI : Integrable (fun x ↦ (bound x)^2))
    (hPoint : ∀ᵐ x ∂(volume : Measure (Coordinates 4)),
      Tendsto (fun i ↦ F i (torusProjection4 (L i) x)) l (𝓝 (f x))) :
    Tendsto (fun i ↦ letI : Fact (0 < L i) := ⟨hL₀ i⟩;
      ∫ p : PAMTorus (L i), (F i p)^2) l (𝓝 (∫ x, (f x)^2)) := by
  let G (i : ι) := (centeredCoarsePeriodCell (L i)).indicator (fun x ↦ (F i (torusProjection4 (L i) x))^2)
  have hG (i : ι) : Measurable (G i) := by
    letI : Fact (0 < L i) := ⟨hL₀ i⟩
    have hπ := (measurePreserving_torusProjection4_centered (L i)).measurable
    exact (((hF i).comp hπ).pow_const 2).indicator (measurableSet_centeredCoarsePeriodCell (L i))
  have hB : ∀ᶠ i in l, ∀ᵐ x ∂(volume : Measure (Coordinates 4)), ‖G i x‖ ≤ (bound x)^2 := by
    filter_upwards [hBound] with i hi
    refine .of_forall fun x ↦ ?_
    by_cases h : x ∈ centeredCoarsePeriodCell (L i)
    · dsimp only [G]
      rw [indicator_of_mem h,Real.norm_of_nonneg (sq_nonneg _),← sq_abs (F i (torusProjection4 (L i) x))]
      exact pow_le_pow_left₀ (abs_nonneg _) (hi x h) _
    · simpa only [G,indicator_of_not_mem h,norm_zero] using sq_nonneg (bound x)
  have hGPoint : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), Tendsto (fun i ↦ G i x) l (𝓝 ((f x)^2)) := by
    filter_upwards [hPoint] with x hx
    refine (hx.pow 2).congr' ?_
    filter_upwards [eventually_mem_centeredCoarsePeriodCell hL x] with i hi
    simp only [G,indicator_of_mem hi]
  have h := tendsto_integral_filter_of_dominated_convergence (fun x ↦ (bound x)^2)
    (.of_forall fun i ↦ (hG i).aestronglyMeasurable) hB hBoundI hGPoint
  refine h.congr (fun i ↦ ?_)
  letI : Fact (0 < L i) := ⟨hL₀ i⟩
  have hπ := measurePreserving_torusProjection4_centered (L i)
  dsimp only [G]
  rw [integral_indicator (measurableSet_centeredCoarsePeriodCell (L i))]
  have hEq := integral_map hπ.aemeasurable ((hF i).pow_const 2).aestronglyMeasurable
  rw [hπ.map_eq] at hEq
  exact hEq.symm

end FixedMass
