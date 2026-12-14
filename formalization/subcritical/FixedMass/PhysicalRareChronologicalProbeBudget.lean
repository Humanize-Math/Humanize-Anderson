import FixedMass.RarePhysicalTensorNormalization
import FixedMass.PhysicalNonlinearFrozenMoments

/-! Compact weighted probes satisfy the uniform test bound along every
frozen interval before their observation, including the raw diagonal. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2700000 in
theorem exists_physicalRare_normalized_probe_budget {α : ℝ} (hα : 0 < α) :
    ∃ B ≥ 1, ∀ {R r₀ stop : ℝ} [Fact (0 < (1:ℝ)/R)] (hR : 0 < R) (hr₀ : 0 < r₀)
      (hObs : cutoffTime r₀ stop ≤ R^2)
      {f k : C(Coordinates 4, ℝ)}
      (hfc : HasCompactSupport (f : Coordinates 4 → ℝ)) (hkc : HasCompactSupport (k : Coordinates 4 → ℝ))
      (hFs : tsupport (f : Coordinates 4 → ℝ) ⊆ rareCenteredOpenCell (1/R))
      (hKs : tsupport (k : Coordinates 4 → ℝ) ⊆ rareCenteredOpenCell (1/R)),
      let s := α*cutoffTime r₀ stop
      let F (_ : Unit) := rarePhysicalOuterTest (1/R) f.continuous hfc hFs
      let K (_ : Unit) := rarePhysicalOuterTest (1/R) k.continuous hkc hKs
      let a := rareWeightedProbeNorm f*rareWeightedProbeNorm k
      let w (_ : Unit) := a⁻¹
      let G := physicalResidualTensorTest w F K (fun _ ↦ s) (fun _ ↦ s)
      let ψ := diagonalTensorTest w (fun _ ↦ unitCoarseResidualHeatTest s (F ()))
        (fun _ ↦ unitCoarseResidualHeatTest s (K ()))
      0 < a →
      (∀ v ≤ stop, ∀ x y, ‖G (α*cutoffTime r₀ v) (x,y)‖ ≤ (B/R^2)*coarsePolynomialWeight R x) ∧
      (∀ x, |ψ x| ≤ (B/R^2)*coarsePolynomialWeight R x) := by
  obtain ⟨B,hB,hTest⟩ := exists_rarePhysicalOuterResidual_unit_bound hα.le
  refine ⟨B,hB,?_⟩
  intro R r₀ stop _ hR hr₀ hObs f k hfc hkc hFs hKs s F K a w G ψ ha
  have hTime : 0 < s := mul_pos hα (cutoffTime_pos hr₀ stop)
  have hS : s ≤ α*R^2 := mul_le_mul_of_nonneg_left hObs hα.le
  have hBudget (t : ℝ) (ht : t ∈ Icc 0 s) (x y : UnitTorus) :
      ‖G t (x,y)‖ ≤ (B/R^2)*coarsePolynomialWeight R x := by
    have hR' : (1/R)⁻¹ = R := by rw [one_div,inv_inv]
    have hΔ : s-t ∈ Icc 0 (α*((1/R)⁻¹)^2) := by
      rw [hR']
      exact ⟨sub_nonneg.mpr ht.2,(sub_le_self s ht.1).trans hS⟩
    have h := hTest (1/R) hfc hkc hFs hKs ha hΔ hΔ x y
    rw [hR'] at h
    exact h
  constructor
  · intro v hv x y
    apply hBudget _ ?_ x y
    have hMono : cutoffTime r₀ v ≤ cutoffTime r₀ stop := by
      unfold cutoffTime
      gcongr
    exact ⟨mul_nonneg hα.le (cutoffTime_pos hr₀ _).le,mul_le_mul_of_nonneg_left hMono hα.le⟩
  · intro x
    have h := hBudget 0 ⟨le_rfl,hTime.le⟩ x x
    simpa only [G,ψ,physicalResidualTensorTest,sub_zero,physicalCoarseTensorTest,Fintype.sum_unique,
      diagonalTensorTest_apply,ContinuousMap.coe_mk,Real.norm_eq_abs] using h

end FixedMass
