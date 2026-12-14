import FixedMass.RareRayleighInverseSubsequence

/-! The weak inverse subsequence can be taken on the same rare samples
as the normalized Rayleigh tests and every bounded center window. -/

open Filter Function MeasureTheory Metric PAM4D Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

theorem exists_rareRayleigh_shared_selection_with_inverse_limits
    {Ω : Type*} [MeasurableSpace Ω] (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (d : RareRayleighScales) (ell : ℕ → ℝ) (hEll : Tendsto ell atTop atTop) (cost : ℝ)
    (E : ℕ → Set Ω) (Bad : ℕ → ℕ → Set Ω)
    (hE : ∀ a > cost, ∀ᶠ n in atTop, ENNReal.ofReal (Real.exp (-a*ell n)) ≤ P n (E n))
    (hBad : ∀ j, ∃ b > cost, ∀ᶠ n in atTop, P n (Bad j n) ≤ ENNReal.ofReal (Real.exp (-b*ell n)))
    (u : ℕ → Ω → EuclideanRealL2) (hu : ∀ n ω, ω ∈ E n → ‖u n ω‖ = 1)
    (count : ℕ → ℕ → Ω → ℕ) (ρ : ℕ → ℝ) {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (center : ∀ i n ω, Fin (count i n ω) → UnitTorus) (mark : ∀ i n ω, Fin (count i n ω) → ℝ)
    (energy : ℕ → ℕ → Ω → UnitTorus → ℝ) (A : ℕ → ℕ → Ω → UnitTorusOperator)
    (hA : ∀ j n ω, ω ∈ E n → ∀ x y, ⟪A j n ω x,y⟫_ℂ = ⟪x,A j n ω y⟫_ℂ)
    (hGap : ∀ j n ω, ω ∈ E n → ∀ v : UnitTorusDomain,
      (δ/d.τ j n)*‖(v : UnitTorusL2)‖^2 ≤
        (⟪(v : UnitTorusL2),screenedOperator m (d.τ j n) hm (d.hτ₀ j n) (A j n ω) v⟫_ℂ).re) :
    let C (i R n : ℕ) (ω : Ω) :=
      rareLiftedActiveCenters δ (center i n ω) (mark i n ω) (energy i n ω)
        (fun j => rareCandidateLift (ρ n) (center i n ω j)) ∩ closedBall 0 (R : ℝ)
    ∃ (θ : ℕ → ℕ) (ω : ℕ → Ω) (e : EuclideanRealL2)
      (T S : ℕ → EuclideanRealL2 →L[ℝ] EuclideanRealL2) (hθ : StrictMono θ),
      (∀ n, ω n ∈ E (θ n)) ∧ (∀ j, ∀ᶠ n in atTop, ω n ∉ Bad j (θ n)) ∧ ‖e‖ ≤ 1 ∧
      (∀ k, Tendsto (fun n => ⟪k,u (θ n) (ω n)⟫_ℝ) atTop (𝓝 ⟪k,e⟫_ℝ)) ∧
      (∀ i R : ℕ, (∀ᶠ n in atTop, C i R (θ n) (ω n) = ∅) ∨
        ∃ (K : ℕ → NonemptyCompacts (Coordinates 4)) (S₀ : NonemptyCompacts (Coordinates 4)),
          (∀ᶠ n in atTop, (K n : Set (Coordinates 4)) = C i R (θ n) (ω n)) ∧
          (S₀ : Set (Coordinates 4)) ⊆ closedBall 0 (R : ℝ) ∧
          Tendsto (fun n => hausdorffDist (K n : Set (Coordinates 4)) S₀) atTop (𝓝 0)) ∧
      ∀ j, ‖T j‖ ≤ (d.η j)^2/δ ∧ ‖S j‖ ≤ ((d.η j)^2/δ)^2 ∧
        (∀ x y, Tendsto (fun n => ⟪x,(d.subsequence θ hθ).centeredInverse hm
          (fun i k => A i (θ k) (ω k)) j n y⟫_ℝ) atTop (𝓝 ⟪x,T j y⟫_ℝ)) ∧
        (∀ x y, Tendsto (fun n => ⟪x,((d.subsequence θ hθ).centeredInverse hm
          (fun i k => A i (θ k) (ω k)) j n * (d.subsequence θ hθ).centeredInverse hm
          (fun i k => A i (θ k) (ω k)) j n) y⟫_ℝ) atTop (𝓝 ⟪x,S j y⟫_ℝ)) := by
  intro C
  obtain ⟨θ,ω,e,hθ,hE',hBad',he,hWeak,hCenters⟩ :=
    exists_rareRayleigh_shared_sample_selection P ell hEll cost E Bad hE hBad u hu count ρ δ center mark energy
  let d₀ := d.subsequence θ hθ
  let A₀ (j n : ℕ) := A j (θ n) (ω n)
  have hA₀ (j n : ℕ) (x y : UnitTorusL2) : ⟪A₀ j n x,y⟫_ℂ = ⟪x,A₀ j n y⟫_ℂ :=
    hA j (θ n) (ω n) (hE' n) x y
  have hG₀ (j n : ℕ) (v : UnitTorusDomain) : (δ/d₀.τ j n)*‖(v : UnitTorusL2)‖^2 ≤
      (⟪(v : UnitTorusL2),screenedOperator m (d₀.τ j n) hm (d₀.hτ₀ j n) (A₀ j n) v⟫_ℂ).re :=
    hGap j (θ n) (ω n) (hE' n) v
  obtain ⟨σ,T,S,hσ,hLim⟩ := d₀.exists_centeredInverse_and_square_weak_subsequence hm hδ A₀ hA₀ hG₀
  refine ⟨θ ∘ σ,ω ∘ σ,e,T,S,hθ.comp hσ,
    fun n => hE' (σ n),fun j => hσ.tendsto_atTop.eventually (hBad' j),
    he,fun k => (hWeak k).comp hσ.tendsto_atTop,?_,?_⟩
  · intro i R
    rcases hCenters i R with hEmpty | ⟨K,S₀,hK,hS₀,hKS⟩
    · exact .inl (hσ.tendsto_atTop.eventually hEmpty)
    · exact .inr ⟨K ∘ σ,S₀,hσ.tendsto_atTop.eventually hK,hS₀,hKS.comp hσ.tendsto_atTop⟩
  · intro j
    obtain ⟨hT,hS,hR,hSq⟩ := hLim j
    refine ⟨hT,hS,fun x y => ?_,fun x y => ?_⟩
    · have h := hR x y
      dsimp only [d₀,A₀,RareRayleighScales.subsequence,Function.comp_def,
        RareRayleighScales.centeredInverse,RareRayleighScales.periodInverse] at h ⊢
      with_reducible exact h
    · have h := hSq x y
      dsimp only [d₀,A₀,RareRayleighScales.subsequence,Function.comp_def,
        RareRayleighScales.centeredInverse,RareRayleighScales.periodInverse] at h ⊢
      with_reducible exact h

end FixedMass
