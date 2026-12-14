import FixedMass.RareHilbertVaryingSamples
import FixedMass.RareRayleighSharedOperatorSelection

/-! The common rare sample carries the Gaussian profile, the excluded
events and the two inverse limits at all selected radii. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3000 in
theorem exists_rareRayleigh_varying_profile_inverse_selection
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
    (d : RareRayleighScales) {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (A : ∀ (j n : ℕ), Ω n → UnitTorusOperator)
    (hA : ∀ j n ω, ω ∈ E n → ∀ x y, ⟪A j n ω x,y⟫_ℂ = ⟪x,A j n ω y⟫_ℂ)
    (hGap : ∀ j n ω, ω ∈ E n → ∀ g : UnitTorusDomain, (δ/d.τ j n)*‖(g : UnitTorusL2)‖^2 ≤
      (⟪(g : UnitTorusL2),screenedOperator m (d.τ j n) hm (d.hτ₀ j n) (A j n ω) g⟫_ℂ).re) :
    ∃ (θ : ℕ → ℕ) (ω : ∀ n, Ω (θ n)) (h : EuclideanRealL2)
      (T S : ℕ → EuclideanRealL2 →L[ℝ] EuclideanRealL2) (hθ : StrictMono θ),
      (∀ n, ω n ∈ E (θ n)) ∧ ‖h‖ ≤ Real.sqrt (2*P*v) ∧
      (∀ i,Tendsto (fun n ↦ X (θ n) (ω n) i) atTop (𝓝 ⟪f i,h⟫_ℝ)) ∧
      (∀ k,∀ᶠ n in atTop, ω n ∉ Bad k (θ n)) ∧
      ∀ j, ‖T j‖ ≤ (d.η j)^2/δ ∧ ‖S j‖ ≤ ((d.η j)^2/δ)^2 ∧
        let R := (d.subsequence θ hθ).centeredInverse hm (fun i n ↦ A i (θ n) (ω n)) j
        (∀ x y,Tendsto (fun n ↦ ⟪x,R n y⟫_ℝ) atTop (𝓝 ⟪x,T j y⟫_ℝ)) ∧
        (∀ x y,Tendsto (fun n ↦ ⟪x,(R n*R n) y⟫_ℝ) atTop (𝓝 ⟪x,S j y⟫_ℝ)) := by
  obtain ⟨θ,ω,h,hθ,hE',hh,hX,hBad'⟩ := rareHilbertProfile_of_rational_family_mgf_varying_laws_and_exclusions
    μ ell hEll hP hv E X f hE hInt hMgf Bad hBad
  let d₀ := d.subsequence θ hθ
  let A₀ (j n : ℕ) := A j (θ n) (ω n)
  have hA₀ (j n : ℕ) (x y : UnitTorusL2) : ⟪A₀ j n x,y⟫_ℂ = ⟪x,A₀ j n y⟫_ℂ :=
    hA j (θ n) (ω n) (hE' n) x y
  have hG₀ (j n : ℕ) (g : UnitTorusDomain) : (δ/d₀.τ j n)*‖(g : UnitTorusL2)‖^2 ≤
      (⟪(g : UnitTorusL2),screenedOperator m (d₀.τ j n) hm (d₀.hτ₀ j n) (A₀ j n) g⟫_ℂ).re :=
    hGap j (θ n) (ω n) (hE' n) g
  obtain ⟨ξ,T,S,hξ,hLim⟩ := d₀.exists_centeredInverse_and_square_weak_subsequence hm hδ A₀ hA₀ hG₀
  refine ⟨θ ∘ ξ,fun n ↦ ω (ξ n),h,T,S,hθ.comp hξ,fun n ↦ hE' (ξ n),hh,
    fun i ↦ (hX i).comp hξ.tendsto_atTop,fun k ↦ hξ.tendsto_atTop.eventually (hBad' k),?_⟩
  intro j
  obtain ⟨hT,hS,hR,hSq⟩ := hLim j
  refine ⟨hT,hS,?_⟩
  dsimp only
  constructor
  · intro x y
    have h := hR x y
    dsimp only [d₀,A₀,RareRayleighScales.subsequence,Function.comp_def,
      RareRayleighScales.centeredInverse,RareRayleighScales.periodInverse] at h ⊢
    with_reducible exact h
  · intro x y
    have h := hSq x y
    dsimp only [d₀,A₀,RareRayleighScales.subsequence,Function.comp_def,
      RareRayleighScales.centeredInverse,RareRayleighScales.periodInverse] at h ⊢
    with_reducible exact h

end FixedMass
