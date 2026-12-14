import FixedMass.RareRayleighRoughFamily

/-! Strong convergence on each selected smoothed potential is read
directly from its local rough profile. -/

open Filter MeasureTheory PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass
namespace RareRayleighScales

private theorem centeredScaledPotential_at_eq (d : RareRayleighScales)
    {m α t : ℝ} (hm : 0 < m) (hα : 0 ≤ α) (j n : ℕ) (ht : 0 < t) (h : t = d.τ j n)
    (A : UnitTorusOperator) :
    @rareCenteredRealize (d.L n) (d.hL₀ n)
      (@rareScaledSmoothedPotential (d.L n) m α t (d.hL₀ n) hm hα ht A) =
      @rareCenteredRealize (d.L n) (d.hL₀ n)
        (@rareScaledSmoothedPotential (d.L n) m α (d.τ j n) (d.hL₀ n) hm hα (d.hτ₀ j n) A) := by
  subst t
  rfl

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3500 in
theorem exists_ordinaryStrongPotential_of_selected_windows (d : RareRayleighScales)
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
    ∃ S : ℕ → EuclideanRealL2 →L[ℝ] EuclideanRealL2,
      ∀ j (k : EuclideanRealL2), Tendsto (fun n ↦
        @rareCenteredRealize (d.L n) (d.hL₀ n)
          (@rareScaledSmoothedPotential (d.L n) m α (d.τ j n) (d.hL₀ n) hm hα.le (d.hτ₀ j n) (W j n)) k)
        atTop (𝓝 (S j k)) := by
  intro r ρ hρ W V I X hGap hR hR₂ hGrid hWindow
  obtain ⟨T,S,D,γ,hD,hγ,hT,_,hApply,hRaw,hDecay,hPoly⟩ :=
    d.exists_selected_rareRoughProfile_family hm hδ hα hC U ω R R₂ N hN hGap hR hR₂ hGrid hWindow
  refine ⟨S,fun j k ↦ (hRaw j (fun _ ↦ k) k tendsto_const_nhds).congr fun n ↦ ?_⟩
  have hTime : (ρ j n)^2 = d.τ j n := Real.sq_sqrt (d.hτ₀ j n).le
  exact congrArg (fun A : EuclideanRealL2 →L[ℝ] EuclideanRealL2 ↦ A k)
    (d.centeredScaledPotential_at_eq hm hα.le j n (pow_pos (hρ j n) 2) hTime (W j n))

end RareRayleighScales
end FixedMass

