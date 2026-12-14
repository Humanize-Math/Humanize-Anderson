import FixedMass.RareRayleighRoughLimit
import FixedMass.PhysicalRoughWindowExclusion

/-! The limiting polynomial rough-square constraint of §6, applied on
the selected sequence avoiding the actual physical window exceptions. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology InnerProductSpace ComplexConjugate BigOperators

noncomputable section
namespace FixedMass
namespace RareRayleighScales

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3000 in
theorem exists_roughLattice_poly_on_selected_inverse_kernel (d : RareRayleighScales)
    {m δ α C : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hC : 0 ≤ C)
    (U : ℕ → ℕ → UnitTorusOperator) (j : ℕ)
    (hU : ∀ n f g, ⟪U j n f,g⟫_ℂ = ⟪f,U j n g⟫_ℂ)
    (hReal : ∀ n f, unitTorusL2Conjugation (U j n f) = U j n (unitTorusL2Conjugation f))
    (hGap : ∀ n (v : UnitTorusDomain), (δ/d.τ j n)*‖(v : UnitTorusL2)‖^2 ≤
      (⟪(v : UnitTorusL2),screenedOperator m (d.τ j n) hm (d.hτ₀ j n) (U j n) v⟫_ℂ).re)
    (R R₂ : EuclideanRealL2 →L[ℝ] EuclideanRealL2)
    (hR : ∀ f g, Tendsto (fun n => ⟪f,d.centeredInverse hm U j n g⟫_ℝ) atTop (𝓝 ⟪f,R g⟫_ℝ))
    (hR₂ : ∀ f g, Tendsto (fun n => ⟪f,(d.centeredInverse hm U j n*d.centeredInverse hm U j n) g⟫_ℝ)
      atTop (𝓝 ⟪f,R₂ g⟫_ℝ))
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) :
    let r (n : ℕ) := (d.L n)⁻¹
    let ρ (n : ℕ) := Real.sqrt (d.τ j n)
    let hρ (n : ℕ) := Real.sqrt_pos.2 (d.hτ₀ j n)
    let V (n : ℕ) := effectivePotential (cutoffGreen m (d.τ j n) hm (d.hτ₀ j n)) (U j n)
    (∀ n, 1/(N n:ℝ) ≤ ρ n) →
    (∀ M ≥ 1, ∀ᶠ n in atTop,
      (∑ i ∈ physicalRoughWindowCells (N n) 0 (r n) (ρ n) M,
        (physicalRoughKernelSupremum (mul_pos hα (sq_pos_of_pos (hρ n))) (ρ n)
          (V n) (unitCoarseGridCentre (N n) i))^2) ≤ C*(physicalRoughPolyLog (d.η j) M)^4) →
    ∃ K : Coordinates 4 → Coordinates 4 → ℂ,
      (∀ x y, Tendsto (fun n => (r n)^6 • physicalHeatSmoothedKernel (mul_pos hα (sq_pos_of_pos (hρ n)))
        (V n) (rareRoughCellProjection (r n) 0 x,rareRoughCellProjection (r n) 0 y)) atTop (𝓝 (K x y))) ∧
      let F x y := (d.η j)^6*(1+dist x y/d.η j)^16*‖K x y‖
      ∀ M ≥ 1, ∀ Q : Finset (Fin 4 → ℤ),
        (∀ i ∈ Q, ‖rareRoughLatticePoint (d.η j) i‖ ≤ M) →
        (∑ i ∈ Q, (rareRoughCellLimitSupremum (d.η j) F (rareRoughLatticePoint (d.η j) i))^2) ≤
          16*C*(physicalRoughPolyLog (d.η j) M)^4 := by
  intro r ρ hρ V hGrid hWindow
  have hr (n : ℕ) : 0 < r n := inv_pos.mpr (d.hL₀ n).out
  have hr₀ : Tendsto r atTop (𝓝 0) := tendsto_inv_atTop_zero.comp d.hL
  have hRel : Tendsto (fun n => ρ n/r n) atTop (𝓝 (d.η j)) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp (d.hs j)
    rw [Real.sqrt_sq (d.hη₀ j).le] at h
    refine h.congr' (.of_forall fun n => ?_)
    change Real.sqrt ((d.L n)^2*d.τ j n) = Real.sqrt (d.τ j n)/(d.L n)⁻¹
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (d.hL₀ n).out.le,div_inv_eq_mul,mul_comm]
  obtain ⟨K,hK⟩ := d.exists_tendsto_roughEnvelope_on_selected_inverse_kernel hm hδ hα U j hU hReal hGap R R₂ hR hR₂
  refine ⟨K,fun x y ↦ (hK x y).1,?_⟩
  intro F M hM Q hQ
  have h := rareRoughLatticeLimit_physical_square_sum_le Q (d.hη₀ j) (zero_le_one.trans hM) hα
    (show 0 ≤ C*(physicalRoughPolyLog (d.η j) M)^4 by positivity) hQ N hN r ρ hr hρ hGrid hr₀ hRel
    (fun _ => 0) V F (fun x y ↦ (hK x y).2) (hWindow M hM)
  simpa only [mul_assoc] using h

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3000 in
theorem exists_roughLattice_poly_on_selected_inverse (d : RareRayleighScales)
    {m δ α C : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hC : 0 ≤ C)
    (U : ℕ → ℕ → UnitTorusOperator) (j : ℕ)
    (hU : ∀ n f g, ⟪U j n f,g⟫_ℂ = ⟪f,U j n g⟫_ℂ)
    (hReal : ∀ n f, unitTorusL2Conjugation (U j n f) = U j n (unitTorusL2Conjugation f))
    (hGap : ∀ n (v : UnitTorusDomain), (δ/d.τ j n)*‖(v : UnitTorusL2)‖^2 ≤
      (⟪(v : UnitTorusL2),screenedOperator m (d.τ j n) hm (d.hτ₀ j n) (U j n) v⟫_ℂ).re)
    (R R₂ : EuclideanRealL2 →L[ℝ] EuclideanRealL2)
    (hR : ∀ f g, Tendsto (fun n => ⟪f,d.centeredInverse hm U j n g⟫_ℝ) atTop (𝓝 ⟪f,R g⟫_ℝ))
    (hR₂ : ∀ f g, Tendsto (fun n => ⟪f,(d.centeredInverse hm U j n*d.centeredInverse hm U j n) g⟫_ℝ)
      atTop (𝓝 ⟪f,R₂ g⟫_ℝ))
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) :
    let r (n : ℕ) := (d.L n)⁻¹
    let ρ (n : ℕ) := Real.sqrt (d.τ j n)
    let hρ (n : ℕ) := Real.sqrt_pos.2 (d.hτ₀ j n)
    let V (n : ℕ) := effectivePotential (cutoffGreen m (d.τ j n) hm (d.hτ₀ j n)) (U j n)
    (∀ n, 1/(N n:ℝ) ≤ ρ n) →
    (∀ M ≥ 1, ∀ᶠ n in atTop,
      (∑ i ∈ physicalRoughWindowCells (N n) 0 (r n) (ρ n) M,
        (physicalRoughKernelSupremum (mul_pos hα (sq_pos_of_pos (hρ n))) (ρ n)
          (V n) (unitCoarseGridCentre (N n) i))^2) ≤ C*(physicalRoughPolyLog (d.η j) M)^4) →
    ∃ F : Coordinates 4 → Coordinates 4 → ℝ,
      (∀ x y, Tendsto (fun n => physicalRoughKernelEnvelope (mul_pos hα (sq_pos_of_pos (hρ n))) (ρ n)
        (V n) (rareRoughCellProjection (r n) 0 x) (rareRoughCellProjection (r n) 0 y)) atTop (𝓝 (F x y))) ∧
      ∀ M ≥ 1, ∀ Q : Finset (Fin 4 → ℤ),
        (∀ i ∈ Q, ‖rareRoughLatticePoint (d.η j) i‖ ≤ M) →
        (∑ i ∈ Q, (rareRoughCellLimitSupremum (d.η j) F (rareRoughLatticePoint (d.η j) i))^2) ≤
          16*C*(physicalRoughPolyLog (d.η j) M)^4 := by
  intro r ρ hρ V hGrid hWindow
  obtain ⟨K,hK,hB⟩ := d.exists_roughLattice_poly_on_selected_inverse_kernel hm hδ hα hC U j hU hReal hGap R R₂ hR hR₂ N hN hGrid hWindow
  refine ⟨fun x y ↦ (d.η j)^6*(1+dist x y/d.η j)^16*‖K x y‖,?_,hB⟩
  have hr (n : ℕ) : 0 < r n := inv_pos.mpr (d.hL₀ n).out
  have hr₀ : Tendsto r atTop (𝓝 0) := tendsto_inv_atTop_zero.comp d.hL
  have hRel : Tendsto (fun n => ρ n/r n) atTop (𝓝 (d.η j)) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp (d.hs j)
    rw [Real.sqrt_sq (d.hη₀ j).le] at h
    refine h.congr' (.of_forall fun n => ?_)
    change Real.sqrt ((d.L n)^2*d.τ j n) = Real.sqrt (d.τ j n)/(d.L n)⁻¹
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (d.hL₀ n).out.le,div_inv_eq_mul,mul_comm]
  intro x y
  exact tendsto_physicalRoughKernelEnvelope_of_scaledKernel hα (d.hη₀ j) r ρ hr hρ hr₀ hRel (fun _ => 0)
    V x y (K x y) (hK x y)

end RareRayleighScales
end FixedMass
