import FixedMass.RareRayleighHighZoom

/-! Weak compactness of the normalized selected Rayleigh functions
and stability of the iterated marked limit under a further subsequence. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

theorem exists_normalized_rayleigh_weak_subsequence
    (u : ℕ → EuclideanRealL2) (hu : ∀ n, ‖u n‖ = 1) :
    ∃ (ρ : ℕ → ℕ) (e : EuclideanRealL2), StrictMono ρ ∧ ‖e‖ ≤ 1 ∧
      ∀ φ, Tendsto (fun n => ⟪φ,u (ρ n)⟫_ℝ) atTop (𝓝 ⟪φ,e⟫_ℝ) := by
  letI : TopologicalSpace.SeparableSpace EuclideanRealL2 :=
    inferInstanceAs (TopologicalSpace.SeparableSpace (Lp ℝ 2 (volume : Measure (Coordinates 4))))
  let g := u 0
  let A (n : ℕ) : EuclideanRealL2 →L[ℝ] EuclideanRealL2 :=
    (innerSL ℝ g).smulRight (u n)
  have hA (n : ℕ) : ‖A n‖ ≤ 1 := by
    refine (A n).opNorm_le_bound zero_le_one fun f => ?_
    change ‖⟪g,f⟫_ℝ • u n‖ ≤ 1*‖f‖
    rw [norm_smul,hu n,mul_one,one_mul]
    have h := norm_inner_le_norm (𝕜 := ℝ) g f
    rwa [show ‖g‖ = 1 from hu 0,one_mul] at h
  obtain ⟨ρ,T,hρ,hT,hWeak⟩ := exists_weak_operator_subsequence_real zero_le_one A hA
  refine ⟨ρ,T g,hρ,(T.le_opNorm g).trans ?_,fun φ => ?_⟩
  · rw [show ‖g‖ = 1 from hu 0,mul_one]
    exact hT
  · have hEq (n : ℕ) : A n g = u n := by
      change ⟪g,g⟫_ℝ • u n = u n
      rw [real_inner_self_eq_norm_sq,show ‖g‖ = 1 from hu 0,one_pow,one_smul]
    simpa only [hEq] using hWeak φ g

theorem tendsto_rareIterated_subsequence (ρ : ℕ → ℕ) (hρ : StrictMono ρ) :
    Tendsto (fun p : ℕ × ℕ => (p.1,ρ p.2)) rareIteratedLimit rareIteratedLimit := by
  rw [Filter.tendsto_def]
  intro S hS
  change ∀ᶠ p in rareIteratedLimit, (p.1,ρ p.2) ∈ S
  exact Filter.eventually_curry_iff.2 ((Filter.eventually_curry_iff.1 hS).mono fun _ hj =>
    hρ.tendsto_atTop.eventually hj)

end FixedMass
