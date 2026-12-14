import FixedMass.PhysicalNonlinearLatePointTail

/-! The early mixed heat test and the late pointwise test have the same
endpoint observable. Their remainders add on the original configuration. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 650000 in
theorem centered_physicalMixedHeatPoint_eq
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {θ : ℝ} (hθ : 0 < θ) (V : Ω → UnitTorusOperator) (R : ℝ) (x y : UnitTorus) (p : Ω) :
    let hτ : 0 < θ/2 := div_pos hθ (by norm_num)
    let F := physicalMixedHeatTensorFunctional (fun _ : Unit ↦ R^6)
      (fun _ ↦ unitTorusRealHeatBump hτ x) (fun _ ↦ unitTorusRealHeatBump hτ y)
      (fun _ ↦ θ/2) (fun _ ↦ θ/2) (fun _ ↦ hτ.le) (fun _ ↦ hτ.le)
    centeredKernelStatistic μ (F ∘ V) p =
      centeredKernelStatistic μ (fun ω ↦ R^6*(physicalHeatSmoothedKernel hθ (V ω) (x,y)).re) p := by
  intro hτ F
  have hEq : F ∘ V = fun ω ↦ R^6*(physicalHeatSmoothedKernel hθ (V ω) (x,y)).re := by
    funext ω
    have h := physicalMixedHeatTensorFunctional_pointKernel hτ hτ R x y (V ω)
    rw [physicalHeatSmoothedKernel_congr_time (add_pos hτ hτ) hθ (by ring) (V ω) x y] at h
    exact h
  rw [hEq]

set_option maxHeartbeats 650000 in
theorem measure_physicalNonlinearPointRemainder_le_of_split
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {θ : ℝ} (hθ : 0 < θ) (Vmid Vend : Ω → UnitTorusOperator) (R : ℝ) (x y : UnitTorus)
    (X : Ω → ℝ) (s t a b : ℝ) :
    let hτ : 0 < θ/2 := div_pos hθ (by norm_num)
    let F := physicalMixedHeatTensorFunctional (fun _ : Unit ↦ R^6)
      (fun _ ↦ unitTorusRealHeatBump hτ x) (fun _ ↦ unitTorusRealHeatBump hτ y)
      (fun _ ↦ θ/2) (fun _ ↦ θ/2) (fun _ ↦ hτ.le) (fun _ ↦ hτ.le)
    let mid (ω : Ω) := R^6*(physicalHeatSmoothedKernel hθ (Vmid ω) (x,y)).re
    let last (ω : Ω) := R^6*(physicalHeatSmoothedKernel hθ (Vend ω) (x,y)).re
    μ.real {ω | s < |centeredKernelStatistic μ (F ∘ Vmid) ω-X ω|} ≤ a →
    μ.real {ω | t < |centeredKernelStatistic μ last ω-centeredKernelStatistic μ mid ω|} ≤ b →
    μ.real {ω | s+t < |centeredKernelStatistic μ last ω-X ω|} ≤ a+b := by
  intro hτ F mid last hEarly hLate
  let early (ω : Ω) := centeredKernelStatistic μ (F ∘ Vmid) ω-X ω
  let late (ω : Ω) := centeredKernelStatistic μ last ω-centeredKernelStatistic μ mid ω
  have hE : {ω | s+t < |centeredKernelStatistic μ last ω-X ω|} = {ω | s+t < |early ω+late ω|} := by
    ext ω
    have hmid : centeredKernelStatistic μ (F ∘ Vmid) ω = centeredKernelStatistic μ mid ω :=
      centered_physicalMixedHeatPoint_eq μ hθ Vmid R x y ω
    change (s+t < |centeredKernelStatistic μ last ω-X ω|) ↔ (s+t < |early ω+late ω|)
    dsimp only [early,late]
    rw [hmid]
    congr 2
    ring
  rw [hE]
  exact (measureReal_abs_add_gt_le early late s t).trans (add_le_add hEarly hLate)

end FixedMass
