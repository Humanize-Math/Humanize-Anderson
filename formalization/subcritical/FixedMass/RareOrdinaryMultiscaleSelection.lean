import FixedMass.RareRayleighVaryingProfile
import FixedMass.PhysicalOrdinaryRareSelection
import FixedMass.PhysicalOrdinaryRareWindowSelection
import FixedMass.PhysicalTerminalScheduleGap

/-! A positive ordinary observation, its linear profile, all inverse
limits and the empty ordinary windows use the same selected samples. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

private theorem physicalScreeningGapAt_time_of_radius {m δ r τ : ℝ} (hm : 0 < m) (hr : 0 < r)
    (hτ : 0 < τ) (h : r^2=τ) (V : UnitTorusOperator) (hGap : physicalScreeningGapAt m hm hr δ V)
    (g : UnitTorusDomain) : (δ/τ)*‖(g : UnitTorusL2)‖^2 ≤
      (⟪(g : UnitTorusL2),screenedOperator m τ hm hτ V g⟫_ℂ).re := by
  subst τ
  exact hGap g

set_option maxHeartbeats 3700000 in
set_option maxRecDepth 3500 in
theorem exists_physicalOrdinary_multiscale_selection
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (d : RareRayleighScales) (ell z : ℕ → ℝ) (hEll : Tendsto ell atTop atTop)
    {m δ α strength c z₀ v : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hStrength : 0 < strength)
    (hc : 0 ≤ c) (hz₀ : 0 < z₀) (hv : 0 ≤ v) (hz : Tendsto z atTop (𝓝 z₀))
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (U : ∀ j n, ScreeningPotentialSection (Ω n))
    (J : ℕ → ∀ n, Ω n → UnitTorus → ℝ) (Bad : ℕ → ∀ n, Set (Ω n))
    (X : ∀ n, Ω n → ℕ → ℝ) (f : ℕ → EuclideanRealL2) :
    let r (n : ℕ) := (d.L n)⁻¹
    let hr (n : ℕ) := inv_pos.mpr (d.hL₀ n).out
    let b (j n : ℕ) := Real.sqrt (d.τ j n)
    let hb (j n : ℕ) := Real.sqrt_pos.2 (d.hτ₀ j n)
    let ht (n : ℕ) := mul_pos hα (sq_pos_of_pos (hr n))
    let V (n : ℕ) (ω : Ω n) := effectivePotential (cutoffGreen m ((r n)^2) hm (pow_pos (hr n) 2))
      ((U 0 n).operator ω)
    (∀ n, d.τ 0 n = (r n)^2) →
    (∀ᶠ n in atTop, r n ≤ 1 ∧ 2*Real.pi*r n ≤ 1 ∧ 4*(α*(r n)^2) ≤ 1 ∧
      2*Real.sqrt (2*α) ≤ 1/r n ∧ 0 < z n ∧ roughThreshold strength (ell n) k₀ ≤ z n ∧ z n ≤ 1) →
    (∀ j n, ∀ᵐ ω ∂(μ n), physicalScreeningGapAt m hm (hb j n) δ ((U j n).operator ω)) →
    (∀ᶠ n in atTop, Real.exp (-(c*ell n*(z n)^2)) ≤
      (μ n).real (physicalRoughKernelGood (ht n) (r n) (z n) (V n) 0)ᶜ) →
    (∀ k, ∃ d₀ > c*z₀^2, ∀ᶠ n in atTop,
      μ n (Bad k n) ≤ ENNReal.ofReal (Real.exp (-d₀*ell n))) →
    (∀ j M : ℕ, ∃ d₀ > c*z₀^2, ∀ᶠ n in atTop, ∃ E : Set (Ω n), MeasurableSet E ∧
      μ n E ≤ ENNReal.ofReal (Real.exp (-d₀*ell n)) ∧
      ∀ ω ∉ E, ∀ x ∈ Metric.closedBall (0:UnitTorus) ((M:ℝ)*r n), J j n ω x = 0) →
    (∀ (s : Finset ℕ) (q : s → ℚ) n θ,
      Integrable (fun ω ↦ Real.exp ((θ*ell n)*∑ i : s, (q i : ℝ)*X n ω i)) (μ n)) →
    (∀ (s : Finset ℕ) (q : s → ℚ) (θ η : ℝ), 0 < η → ∀ᶠ n in atTop,
      mgf (fun ω ↦ ∑ i : s, (q i : ℝ)*X n ω i) (μ n) (θ*ell n) ≤
        Real.exp ((θ^2*(v*‖∑ i : s, (q i : ℝ) • f i‖^2)/2+η)*ell n)) →
    ∃ (θ : ℕ → ℕ) (ω : ∀ n, Ω (θ n)) (h : EuclideanRealL2)
      (R R₂ : ℕ → EuclideanRealL2 →L[ℝ] EuclideanRealL2)
      (x y : ℕ → UnitTorus) (x₀ y₀ : Coordinates 4) (e : ℕ → ℝ) (hθ : StrictMono θ),
      ‖h‖ ≤ Real.sqrt (2*(c*z₀^2)*v) ∧ Tendsto e atTop (𝓝 0) ∧
      (∀ j n, physicalScreeningGapAt m hm (hb j (θ n)) δ ((U j (θ n)).operator (ω n))) ∧
      (∀ i,Tendsto (fun n ↦ X (θ n) (ω n) i) atTop (𝓝 ⟪f i,h⟫_ℝ)) ∧
      (∀ k,∀ᶠ n in atTop, ω n ∉ Bad k (θ n)) ∧
      (∀ j M : ℕ, ∀ᶠ n in atTop, ∀ p ∈ Metric.closedBall (0:UnitTorus) ((M:ℝ)*r (θ n)), J j (θ n) (ω n) p = 0) ∧
      (∀ n, (1-e n)*z (θ n) < physicalRoughKernelEnvelope (ht (θ n)) (r (θ n)) (V (θ n) (ω n)) (x n) (y n)) ∧
      Tendsto (fun n ↦ rareCandidateLift (r (θ n)) (x n)) atTop (𝓝 x₀) ∧
      Tendsto (fun n ↦ rareCandidateLift (r (θ n)) (y n)) atTop (𝓝 y₀) ∧
      ∀ j, ‖R j‖ ≤ (d.η j)^2/δ ∧ ‖R₂ j‖ ≤ ((d.η j)^2/δ)^2 ∧
        let Rₙ := (d.subsequence θ hθ).centeredInverse hm (fun i n ↦ (U i (θ n)).operator (ω n)) j
        (∀ g k,Tendsto (fun n ↦ ⟪g,Rₙ n k⟫_ℝ) atTop (𝓝 ⟪g,R j k⟫_ℝ)) ∧
        (∀ g k,Tendsto (fun n ↦ ⟪g,(Rₙ n*Rₙ n) k⟫_ℝ) atTop (𝓝 ⟪g,R₂ j k⟫_ℝ)) := by
  intro r hr b hb ht V hFinal hSc hGap hFail hBad hLocal hInt hMgf
  have hGap₀ (n : ℕ) : ∀ᵐ ω ∂(μ n), physicalScreeningGapAt m hm (hr n) δ ((U 0 n).operator ω) := by
    have hRad : b 0 n = r n := by dsimp only [b]; rw [hFinal n,Real.sqrt_sq (hr n).le]
    exact (hGap 0 n).mono fun _ h ↦ (physicalScreeningGapAt_congr_radius hm hRad _).1 h
  obtain ⟨σ,x,y,E,D,hσ,hAnchor,hNear,hProb,hObs⟩ :=
    exists_physicalOrdinaryRarePoint_varying_measure μ hm hδ hα hStrength hz₀ ell r z hEll hr hz hk₀ hSc
      (U 0) (fun _ ↦ 0) hGap₀ hFail
  let d₀ := d.subsequence σ hσ
  let μ₀ (n : ℕ) := μ (σ n)
  let A (j n : ℕ) (ω : Ω (σ n)) := (U j (σ n)).operator ω
  let G (n : ℕ) : Set (Ω (σ n)) := {ω | ∀ j, physicalScreeningGapAt m hm (hb j (σ n)) δ (A j n ω)}
  let E₀ (n : ℕ) := E n ∩ G n
  have hConull (n : ℕ) : ∀ᵐ ω ∂(μ₀ n), ω ∈ G n := by
    change ∀ᵐ ω ∂(μ₀ n), ∀ j, physicalScreeningGapAt m hm (hb j (σ n)) δ (A j n ω)
    rw [ae_all_iff]
    exact fun j ↦ hGap j (σ n)
  have hE₀ (a : ℝ) (ha : c*z₀^2<a) : ∀ᶠ n in atTop,
      ENNReal.ofReal (Real.exp (-a*ell (σ n))) ≤ μ₀ n (E₀ n) := by
    filter_upwards [hProb a ha] with n hn
    have hEq : μ₀ n (E₀ n) = μ₀ n (E n) := measure_inter_conull (hConull n)
    simpa only [neg_mul] using hn.trans_eq hEq.symm
  have hA (j n : ℕ) (ω : Ω (σ n)) (_hω : ω ∈ E₀ n) (g k : UnitTorusL2) :
      ⟪A j n ω g,k⟫_ℂ = ⟪g,A j n ω k⟫_ℂ := (U j (σ n)).operator_inner_symmetric ω g k
  have hG (j n : ℕ) (ω : Ω (σ n)) (hω : ω ∈ E₀ n) (g : UnitTorusDomain) :
      (δ/d₀.τ j n)*‖(g : UnitTorusL2)‖^2 ≤
        (⟪(g : UnitTorusL2),screenedOperator m (d₀.τ j n) hm (d₀.hτ₀ j n) (A j n ω) g⟫_ℂ).re := by
    have ht₀ : (b j (σ n))^2=d₀.τ j n := Real.sq_sqrt (d.hτ₀ j (σ n)).le
    exact physicalScreeningGapAt_time_of_radius hm (hb j (σ n)) (d₀.hτ₀ j n) ht₀ (A j n ω) (hω.2 j) g
  obtain ⟨BadWindow,_,hBadWindow,hZero⟩ := exists_physicalOrdinary_countable_window_exclusions
    μ₀ (ell ∘ σ) (r ∘ σ) (fun _ ↦ 0) (P := c*z₀^2) (fun j n ↦ J j (σ n))
    (by
      intro j M
      obtain ⟨q,hq,h⟩ := hLocal j M
      exact ⟨q,hq,hσ.tendsto_atTop.eventually h⟩)
  let Bad₀ (k n : ℕ) : Set (Ω (σ n)) :=
    if k%2=0 then Bad (k/2) (σ n) else BadWindow (k/2) n
  have hBad₀ (k : ℕ) : ∃ q > c*z₀^2, ∀ᶠ n in atTop,
      μ₀ n (Bad₀ k n) ≤ ENNReal.ofReal (Real.exp (-q*ell (σ n))) := by
    by_cases h : k%2=0
    · obtain ⟨q,hq,hq'⟩ := hBad (k/2)
      exact ⟨q,hq,by simpa only [Bad₀,if_pos h] using hσ.tendsto_atTop.eventually hq'⟩
    · simpa only [Bad₀,if_neg h,comp_apply] using hBadWindow (k/2)
  letI (n : ℕ) : IsProbabilityMeasure (μ₀ n) := inferInstanceAs (IsProbabilityMeasure (μ (σ n)))
  obtain ⟨θ,ω,h,R,R₂,hθ,hSel,hh,hX,hBad',hInv⟩ := exists_rareRayleigh_varying_profile_inverse_selection
    μ₀ (ell ∘ σ) (hEll.comp hσ.tendsto_atTop) (mul_nonneg hc (sq_nonneg _)) hv E₀ Bad₀ hE₀ hBad₀
    (fun n ↦ X (σ n)) f (fun s q n t ↦ hInt s q (σ n) t)
    (fun s q t η hη ↦ hσ.tendsto_atTop.eventually (hMgf s q t η hη)) d₀ hm hδ A hA hG
  let j := σ ∘ θ
  have hj : StrictMono j := hσ.comp hθ
  have hNear' : ∀ᶠ n in atTop, dist (x (θ n)) (0:UnitTorus) ≤ 3*r (j n) ∧
      dist (x (θ n)) (y (θ n))/r (j n) ≤ D :=
    (hθ.tendsto_atTop.eventually hNear).mono fun n hn ↦ ⟨hAnchor (θ n),hn⟩
  obtain ⟨ξ,x₀,y₀,hξ,_,_,hx,hy⟩ := exists_rareOrdinaryPoint_lift_subsequence (r ∘ j)
    (fun n ↦ hr (j n)) (fun _ ↦ 0) (x ∘ θ) (y ∘ θ) hNear'
  let k := θ ∘ ξ
  let t := σ ∘ k
  have hk : Tendsto k atTop atTop := hθ.tendsto_atTop.comp hξ.tendsto_atTop
  let e (n : ℕ) := 1/((k n:ℝ)+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hk
  refine ⟨t,fun n ↦ ω (ξ n),h,R,R₂,x ∘ k,y ∘ k,x₀,y₀,e,hσ.comp (hθ.comp hξ),hh,he,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j n
    exact (hSel (ξ n)).2 j
  · intro i
    exact (hX i).comp hξ.tendsto_atTop
  · intro p
    have hEven (n : ℕ) : Bad₀ (2*p) n = Bad p (σ n) := by
      simp only [Bad₀,if_pos (show (2*p)%2=0 by omega),show (2*p)/2=p by omega]
    filter_upwards [hξ.tendsto_atTop.eventually (hBad' (2*p))] with n hn
    exact (hEven (k n)) ▸ hn
  · intro i M
    let p := Nat.pair i M
    have hOdd (n : ℕ) : Bad₀ (2*p+1) n = BadWindow p n := by
      simp only [Bad₀,show (2*p+1)%2≠0 by omega,if_false,show (2*p+1)/2=p by omega]
    filter_upwards [hk.eventually (hZero i M),hξ.tendsto_atTop.eventually (hBad' (2*p+1))] with n hn hn'
    exact hn _ ((hOdd (k n)) ▸ hn')
  · intro n
    exact (hObs (k n) (ω (ξ n)) (hSel (ξ n)).1).2
  · simpa only [sub_zero,comp_apply,k,t,j] using hx
  · simpa only [sub_zero,comp_apply,k,t,j] using hy
  · intro j'
    obtain ⟨hR,hR₂,hW,hW₂⟩ := hInv j'
    refine ⟨hR,hR₂,?_⟩
    dsimp only
    constructor
    · intro g k'
      have h := (hW g k').comp hξ.tendsto_atTop
      dsimp only [d₀,A,t,k,RareRayleighScales.subsequence,Function.comp_def,
        RareRayleighScales.centeredInverse,RareRayleighScales.periodInverse] at h ⊢
      with_reducible exact h
    · intro g k'
      have h := (hW₂ g k').comp hξ.tendsto_atTop
      dsimp only [d₀,A,t,k,RareRayleighScales.subsequence,Function.comp_def,
        RareRayleighScales.centeredInverse,RareRayleighScales.periodInverse] at h ⊢
      with_reducible exact h

end FixedMass
