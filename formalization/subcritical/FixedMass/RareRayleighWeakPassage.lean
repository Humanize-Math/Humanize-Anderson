import FixedMass.RareRayleighCenteredSquare

/-! Passing the finite Rayleigh bounds to the selected weak operator
limits and recovering the norm with the retained distance term. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

/-- The two uses of the completed square require fixed tests for the
energy bound and moving correction tests to recover the norm. -/
theorem rare_normalizedRayleigh_contradiction_of_centered_squares
    {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)]
    (C R Rh : ℕ → EuclideanRealL2 →L[ℝ] EuclideanRealL2)
    (D : EuclideanRealL2 →L[ℝ] EuclideanRealL2) (e : EuclideanRealL2)
    (u : ∀ n : ℕ, H n) (v : ∀ _ n : ℕ, H n)
    (s : ℕ → ℕ → ℝ) (s₀ : ℕ → ℝ) (hs : ∀ j n, 0 < s j n)
    (hS : ∀ j, Tendsto (s j) atTop (𝓝 (s₀ j))) (hS₀ : Tendsto s₀ atTop (𝓝 0))
    (a : ℕ → ℕ → ℝ) (hA : ∀ j, Tendsto (a j) atTop
      (𝓝 (2*⟪e,C j e⟫_ℝ - ⟪C j e,R j (C j e)⟫_ℝ - ⟪e,(C j-D) e⟫_ℝ)))
    {κ δ μ J : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    (hμJ : μ ≤ J) (hBudget : 6*δ*J < κ)
    (hNorm : ∀ n, ‖u n‖ = 1)
    (hMarked : Tendsto (fun p : ℕ × ℕ => ‖v p.1 p.2‖ ^ (2 : ℕ))
      rareIteratedLimit (𝓝 (μ*‖e‖ ^ (2 : ℕ))))
    (hFirst : ∀ φ, 2*⟪e,φ⟫_ℝ - ⟪φ,R 0 φ⟫_ℝ - ⟪e,(C 0-D) e⟫_ℝ ≤ 6*δ)
    (hSquare : ∀ j, ∀ᶠ n in atTop, a j n + (δ/(s j n))*‖u n-v j n‖ ^ (2 : ℕ) ≤ 6*δ)
    (hC : ∀ j x y, ⟪C j x,y⟫_ℝ = ⟪x,C j y⟫_ℝ)
    (hD : ∀ x y, ⟪D x,y⟫_ℝ = ⟪x,D y⟫_ℝ)
    (hCPos : ∀ j x, 0 ≤ ⟪x,C j x⟫_ℝ) (hDPos : ∀ x, 0 ≤ ⟪x,D x⟫_ℝ)
    (hDifference : ∀ x, 0 ≤ ⟪x,(C 0-D) x⟫_ℝ)
    (hDom : ∀ j x, ⟪x,R j x⟫_ℝ ≤ ⟪x,Rh j x⟫_ℝ)
    (hForm : ∀ f, ⟪Rh 0 f,(C 0-D+κ • (1 : EuclideanRealL2 →L[ℝ] EuclideanRealL2))
      (Rh 0 f)⟫_ℝ ≤ ⟪Rh 0 f,f⟫_ℝ)
    (hCForm : ∀ j f, ⟪Rh j f,C j (Rh j f)⟫_ℝ ≤ ⟪Rh j f,f⟫_ℝ) : False := by
  have hSym : ∀ x y, ⟪(C 0-D) x,y⟫_ℝ = ⟪x,(C 0-D) y⟫_ℝ := by
    intro x y
    simp only [ContinuousLinearMap.sub_apply,inner_sub_left,inner_sub_right,hC,hD]
  have hEnergy := rare_rayleigh_limit_energy_lower (C 0) D (R 0) (Rh 0) e hκ.le
    hSym hDifference (hDom 0) hForm hFirst
  let a₀ j := 2*⟪e,C j e⟫_ℝ - ⟪C j e,R j (C j e)⟫_ℝ - ⟪e,(C j-D) e⟫_ℝ
  have hA₀ (j : ℕ) : 0 ≤ a₀ j :=
    rare_rayleigh_correction_energy_nonneg (C j) D (R j) (Rh j) e (hC j) (hCPos j)
      hDPos (hDom j) (hCForm j)
  have hDistance := tendsto_rareRayleigh_distance_of_retained_square u v s s₀ hs hS hS₀
    a a₀ hA hA₀ hδ hSquare
  have hRecovery := rareRayleigh_norm_recovery u v hNorm hDistance hMarked
  exact rare_normalizedRayleigh_contradiction e hκ hδ.le hμJ hBudget hEnergy hRecovery

end FixedMass
