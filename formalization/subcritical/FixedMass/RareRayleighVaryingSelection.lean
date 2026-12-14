import FixedMass.RareRayleighVaryingProfile

/-! One common subsequence keeps the cost of the limiting Gaussian
profile, the physical exclusions, the activated centers, and the two
weak inverse limits on the varying Poisson sample spaces. -/

open Filter Function MeasureTheory Metric PAM4D ProbabilityTheory Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

set_option maxHeartbeats 1300000
set_option maxRecDepth 3000

theorem exists_rareRayleigh_varying_joint_selection
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (ell : ℕ → ℝ) (hEll : Tendsto ell atTop atTop) {P v : ℝ} (hP : 0 ≤ P) (hv : 0 ≤ v)
    (E : ∀ n, Set (Ω n)) (Bad : ℕ → ∀ n, Set (Ω n))
    (hE : ∀ a > P, ∀ᶠ n in atTop, ENNReal.ofReal (Real.exp (-a*ell n)) ≤ μ n (E n))
    (hBad : ∀ k, ∃ b > P, ∀ᶠ n in atTop, μ n (Bad k n) ≤ ENNReal.ofReal (Real.exp (-b*ell n)))
    (X : ∀ n, Ω n → ℕ → ℝ) (f : ℕ → EuclideanRealL2)
    (hInt : ∀ (s : Finset ℕ) (q : s → ℚ) n θ,
      Integrable (fun ω ↦ Real.exp ((θ*ell n)*∑ i : s, (q i : ℝ)*X n ω i)) (μ n))
    (hMgf : ∀ (s : Finset ℕ) (q : s → ℚ) (θ η : ℝ), 0 < η → ∀ᶠ n in atTop,
      mgf (fun ω ↦ ∑ i : s, (q i : ℝ)*X n ω i) (μ n) (θ*ell n) ≤
        Real.exp ((θ^2*(v*‖∑ i : s, (q i : ℝ) • f i‖^2)/2+η)*ell n))
    (u : ∀ n, Ω n → EuclideanRealL2) (hu : ∀ n ω, ω ∈ E n → ‖u n ω‖ = 1)
    (count : ∀ (i n : ℕ), Ω n → ℕ) (ρ : ℕ → ℝ) (activation : ℝ)
    (center : ∀ i n ω, Fin (count i n ω) → UnitTorus) (mark : ∀ i n ω, Fin (count i n ω) → ℝ)
    (energy : ∀ (i n : ℕ), Ω n → UnitTorus → ℝ)
    (d : RareRayleighScales) {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (A : ∀ (j n : ℕ), Ω n → UnitTorusOperator)
    (hA : ∀ j n ω, ω ∈ E n → ∀ x y, ⟪A j n ω x,y⟫_ℂ = ⟪x,A j n ω y⟫_ℂ)
    (hGap : ∀ j n ω, ω ∈ E n → ∀ v : UnitTorusDomain, (δ/d.τ j n)*‖(v : UnitTorusL2)‖^2 ≤
      (⟪(v : UnitTorusL2),screenedOperator m (d.τ j n) hm (d.hτ₀ j n) (A j n ω) v⟫_ℂ).re) :
    let C (i R n : ℕ) (ω : Ω n) :=
      rareLiftedActiveCenters activation (center i n ω) (mark i n ω) (energy i n ω)
        (fun j => rareCandidateLift (ρ n) (center i n ω j)) ∩ closedBall 0 (R : ℝ)
    ∃ (θ : ℕ → ℕ) (ω : ∀ n, Ω (θ n)) (h e : EuclideanRealL2)
      (T S : ℕ → EuclideanRealL2 →L[ℝ] EuclideanRealL2) (hθ : StrictMono θ),
      (∀ n, ω n ∈ E (θ n)) ∧ ‖h‖ ≤ Real.sqrt (2*P*v) ∧
      (∀ i,Tendsto (fun n => X (θ n) (ω n) i) atTop (𝓝 ⟪f i,h⟫_ℝ)) ∧
      (∀ k,∀ᶠ n in atTop, ω n ∉ Bad k (θ n)) ∧ ‖e‖ ≤ 1 ∧
      (∀ k,Tendsto (fun n => ⟪k,u (θ n) (ω n)⟫_ℝ) atTop (𝓝 ⟪k,e⟫_ℝ)) ∧
      (∀ i R : ℕ, (∀ᶠ n in atTop, C i R (θ n) (ω n) = ∅) ∨
        ∃ (K : ℕ → NonemptyCompacts (Coordinates 4)) (S₀ : NonemptyCompacts (Coordinates 4)),
          (∀ᶠ n in atTop, (K n : Set (Coordinates 4)) = C i R (θ n) (ω n)) ∧
          (S₀ : Set (Coordinates 4)) ⊆ closedBall 0 (R : ℝ) ∧
          Tendsto (fun n => hausdorffDist (K n : Set (Coordinates 4)) S₀) atTop (𝓝 0)) ∧
      ∀ j, ‖T j‖ ≤ (d.η j)^2/δ ∧ ‖S j‖ ≤ ((d.η j)^2/δ)^2 ∧
        let R := (d.subsequence θ hθ).centeredInverse hm (fun i n => A i (θ n) (ω n)) j
        (∀ x y,Tendsto (fun n => ⟪x,R n y⟫_ℝ) atTop (𝓝 ⟪x,T j y⟫_ℝ)) ∧
        (∀ x y,Tendsto (fun n => ⟪x,(R n*R n) y⟫_ℝ) atTop (𝓝 ⟪x,S j y⟫_ℝ)) := by
  intro C
  obtain ⟨θ,ω,h,T,S,hθ,hE',hh,hX,hBad',hInverse⟩ :=
    exists_rareRayleigh_varying_profile_inverse_selection μ ell hEll hP hv E Bad hE hBad X f hInt hMgf d hm hδ A hA hGap
  obtain ⟨σ,e,hσ,he,hWeak,hCenters⟩ := exists_normalized_rayleigh_weak_subsequence_with_lifted_centers
    (fun n ↦ u (θ n) (ω n)) (fun n ↦ hu (θ n) (ω n) (hE' n))
    (fun i n ↦ count i (θ n) (ω n)) (ρ ∘ θ) activation
    (fun i n ↦ center i (θ n) (ω n)) (fun i n ↦ mark i (θ n) (ω n))
    (fun i n ↦ energy i (θ n) (ω n))
  refine ⟨θ ∘ σ,fun n ↦ ω (σ n),h,e,T,S,hθ.comp hσ,
    fun n ↦ hE' (σ n),hh,fun i ↦ (hX i).comp hσ.tendsto_atTop,
    fun k ↦ hσ.tendsto_atTop.eventually (hBad' k),he,hWeak,hCenters,?_⟩
  intro j
  obtain ⟨hT,hS,hR,hSq⟩ := hInverse j
  refine ⟨hT,hS,?_⟩
  dsimp only
  constructor
  · intro x y
    have h := (hR x y).comp hσ.tendsto_atTop
    dsimp only [RareRayleighScales.subsequence,Function.comp_def,
      RareRayleighScales.centeredInverse,RareRayleighScales.periodInverse] at h ⊢
    with_reducible exact h
  · intro x y
    have h := (hSq x y).comp hσ.tendsto_atTop
    dsimp only [RareRayleighScales.subsequence,Function.comp_def,
      RareRayleighScales.centeredInverse,RareRayleighScales.periodInverse] at h ⊢
    with_reducible exact h

end FixedMass
