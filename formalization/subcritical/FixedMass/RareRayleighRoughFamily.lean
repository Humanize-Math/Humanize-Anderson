import FixedMass.RareRayleighRoughPoly
import FixedMass.RareRoughProfileKernelDecay
import FixedMass.RareRayleighEarlierRadius
import FixedMass.RareCenteredPotentialStrong

open Filter Function MeasureTheory Metric PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass
namespace RareRayleighScales

local instance rareProfileFamilyUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3500 in
theorem exists_selected_rareRoughProfile_family (d : RareRayleighScales)
    {Ω : Type*} [MeasurableSpace Ω] {m δ α C : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hC : 0 ≤ C)
    (U : ℕ → ℕ → ScreeningPotentialSection Ω) (ω : ℕ → Ω)
    (R R₂ : ℕ → EuclideanRealL2 →L[ℝ] EuclideanRealL2)
    (N : ℕ → ℕ → ℕ) (hN : ∀ j n, 0 < N j n) :
    let r (n : ℕ) := (d.L n)⁻¹
    let ρ (j n : ℕ) := Real.sqrt (d.τ j n)
    let hρ (j n : ℕ) := Real.sqrt_pos.2 (d.hτ₀ j n)
    let W (j n : ℕ) := (U j n).operator (ω n)
    let V (j n : ℕ) := effectivePotential (cutoffGreen m (d.τ j n) hm (d.hτ₀ j n)) (W j n)
    let I (j n : ℕ) := d.centeredInverse hm W j n
    let X (n : ℕ) (x : Coordinates 4) := rareRoughCellProjection (r n) (0:UnitTorus) x
    (∀ j n, physicalScreeningGapAt m hm (hρ j n) δ (W j n)) →
    (∀ j f g, Tendsto (fun n ↦ ⟪f,I j n g⟫_ℝ) atTop (𝓝 ⟪f,R j g⟫_ℝ)) →
    (∀ j f g, Tendsto (fun n ↦ ⟪f,(I j n*I j n) g⟫_ℝ) atTop (𝓝 ⟪f,R₂ j g⟫_ℝ)) →
    (∀ j n, 1/(N j n:ℝ) ≤ ρ j n) →
    (∀ j M, 1 ≤ M → ∀ᶠ n in atTop,
      (∑ i ∈ physicalRoughWindowCells (N j n) 0 (r n) (ρ j n) M,
        (physicalRoughKernelSupremum (mul_pos hα (sq_pos_of_pos (hρ j n))) (ρ j n)
          (V j n) (unitCoarseGridCentre (N j n) i))^2) ≤ C*(physicalRoughPolyLog (d.η j) M)^4) →
    ∃ (T : ℕ → Coordinates 4 × Coordinates 4 → ℂ) (S : ℕ → EuclideanRealL2 →L[ℝ] EuclideanRealL2) (D γ : ℝ),
      0 ≤ D ∧ 0 < γ ∧
      (∀ j, Measurable (T j)) ∧
      (∀ j x y, Tendsto (fun n ↦ (r n)^6 • physicalHeatSmoothedKernel (mul_pos hα (sq_pos_of_pos (hρ j n)))
        (V j n) (X n x,X n y)) atTop (𝓝 (T j (x,y)))) ∧
      (∀ j f, ⇑(S j f) =ᵐ[volume] (fun x ↦ (∫ y,T j (x,y)*(f y:ℂ)).re)) ∧
      (∀ j (f : ℕ → EuclideanRealL2) (g : EuclideanRealL2), Tendsto f atTop (𝓝 g) →
        Tendsto (fun n ↦ @rareCenteredRealize (d.L n) (d.hL₀ n)
          (@rareScaledSmoothedPotential (d.L n) m α ((ρ j n)^2) (d.hL₀ n) hm hα.le (pow_pos (hρ j n) 2)
            (W j n)) (f n)) atTop (𝓝 (S j g))) ∧
      (∀ j x y, ‖T j (x,y)‖ ≤ D*(d.η j)⁻¹^6*Real.exp (-(γ*(dist x y/d.η j)))) ∧
      (∀ j M, 1 ≤ M → ∀ Q : Finset (Fin 4 → ℤ),
        let F x y := (d.η j)^6*(1+dist x y/d.η j)^16*‖T j (x,y)‖
        (∀ i ∈ Q, ‖rareRoughLatticePoint (d.η j) i‖ ≤ M) →
          (∑ i ∈ Q, (rareRoughCellLimitSupremum (d.η j) F (rareRoughLatticePoint (d.η j) i))^2) ≤
            16*C*(physicalRoughPolyLog (d.η j) M)^4) := by
  intro r ρ hρ W V I X hGap hR hR₂ hGrid hWindow
  have hr (n : ℕ) : 0 < r n := inv_pos.mpr (d.hL₀ n).out
  have hr₀ : Tendsto r atTop (𝓝 0) := tendsto_inv_atTop_zero.comp d.hL
  have hGap' (j n : ℕ) (v : UnitTorusDomain) :
      (δ/d.τ j n)*‖(v : UnitTorusL2)‖^2 ≤
        (⟪(v : UnitTorusL2),screenedOperator m (d.τ j n) hm (d.hτ₀ j n) (W j n) v⟫_ℂ).re := by
    simpa only [physicalScreeningGapAt,Real.sq_sqrt (d.hτ₀ j n).le] using hGap j n v
  choose T hT hPoly using fun j ↦ d.exists_roughLattice_poly_on_selected_inverse_kernel hm hδ hα hC W j
    (fun n ↦ (U j n).operator_inner_symmetric (ω n)) (fun n ↦ (U j n).operator_conjugation_commutes (ω n))
    (hGap' j) (R j) (R₂ j) (hR j) (hR₂ j) (N j) (hN j) (hGrid j) (hWindow j)
  let T' (j : ℕ) (z : Coordinates 4 × Coordinates 4) := T j z.1 z.2
  have hK (j : ℕ) (x y : Coordinates 4) :
      Tendsto (fun n ↦ (r n)^6 • physicalHeatSmoothedKernel (mul_pos hα (sq_pos_of_pos (hρ j n)))
        (V j n) (X n x,X n y)) atTop (𝓝 (T' j (x,y))) := hT j x y
  have hK' (j : ℕ) (x y : Coordinates 4) :
      Tendsto (fun n ↦ (r n)^6 • physicalHeatSmoothedKernel (mul_pos hα (pow_pos (hρ j n) 2))
        (effectivePotential (cutoffGreen m ((ρ j n)^2) hm (pow_pos (hρ j n) 2)) (W j n))
        (X n x,X n y)) atTop (𝓝 (T j x y)) := by
    refine (hK j x y).congr fun n ↦ ?_
    have he : cutoffGreen m ((ρ j n)^2) hm (pow_pos (hρ j n) 2) =
        cutoffGreen m (d.τ j n) hm (d.hτ₀ j n) := by
      congr 1
      exact Real.sq_sqrt (d.hτ₀ j n).le
    rw [he]
  choose S hS hSLim using fun j ↦ exists_tendsto_rareCenteredSmoothedPotential_of_pointwise
    hm hδ hα (d.hη₀ j) d.L (ρ j) d.hL₀ (hρ j) d.hL (d.relativeRadius_lim j) (U j) ω
      (.of_forall (hGap j)) (T j) (hK' j)
  obtain ⟨D,γ,hD,hγ,hDecay⟩ := exists_rareRoughProfile_exponential_bound_of_scaled_limit hm hδ hα
  have hMproj (n : ℕ) : Measurable (X n) := by
    let a (x : Coordinates 4) := r n • x
    have ha : Continuous a := (continuous_const : Continuous (fun _ : Coordinates 4 ↦ r n)).smul continuous_id
    have hh : Continuous (torusProjection4 1) := by
      apply continuous_pi
      intro i
      exact (AddCircle.continuous_mk' 1).comp (continuous_apply i)
    change Measurable (rareRoughCellProjection (r n) 0)
    unfold rareRoughCellProjection
    simpa only [zero_add,Function.comp_def,a] using (hh.comp ha).measurable
  have hMeas (j : ℕ) : Measurable (T' j) := by
    let F (n : ℕ) (z : Coordinates 4 × Coordinates 4) :=
      (r n)^6 • physicalHeatSmoothedKernel (mul_pos hα (sq_pos_of_pos (hρ j n))) (V j n) (X n z.1,X n z.2)
    have hF (n : ℕ) : Measurable (F n) := by
      have hh := ((continuous_physicalHeatSmoothedKernel
        (mul_pos hα (sq_pos_of_pos (hρ j n))) (V j n)).measurable.comp
          (((hMproj n).comp measurable_fst).prodMk ((hMproj n).comp measurable_snd))).const_mul (((r n)^6:ℝ):ℂ)
      exact hh
    apply measurable_of_tendsto_metrizable' (f := F) atTop hF
    rw [tendsto_pi_nhds]
    exact fun z ↦ hK j z.1 z.2
  refine ⟨T',S,D,γ,hD,hγ,hMeas,hK,hS,hSLim,?_,hPoly⟩
  intro j
  exact hDecay (d.hη₀ j) r (ρ j) hr (hρ j) hr₀ (d.relativeRadius_lim j) (U j) ω (.of_forall (hGap j))
    (fun _ ↦ 0) (T j) (hK' j)

end RareRayleighScales
end FixedMass
