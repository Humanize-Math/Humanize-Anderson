import FixedMass.PhysicalOrdinaryRareMeasurablePoint
import FixedMass.PhysicalOrdinaryBoundedProfile
import FixedMass.RareRayleighCenteredSquare
import FixedMass.RareRayleighInverseSubsequence
import FixedMass.RareWeakOperator

/-! The selected bounded-zoom sample keeps its true rough observation,
local Gaussian profile, excluded Poisson windows and screened inverse. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3500 in
theorem exists_physicalOrdinary_boundedZoom_selection
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (ε r z : ℕ → ℝ) (hε₀ : ∀ n, 0 < ε n) (hε₁ : ∀ n, ε n < 1)
    (hr : ∀ n, 0 < r n) (hr₁ : ∀ n, r n ≤ 1)
    (hLog : Tendsto (fun n ↦ logCutoff (ε n)) atTop atTop)
    {s : ℝ} (hs : 0 < s) (hScale : Tendsto (fun n ↦ ε n/r n) atTop (𝓝 s))
    {m δ α strength c z₀ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hStrength : 0 < strength)
    (hc : 0 ≤ c) (hz₀ : 0 < z₀) (hz : Tendsto z atTop (𝓝 z₀)) {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    {N : ℕ → ℕ} (q : ∀ n, Fin (N n) → ScreeningRadius)
    (U : ∀ n, ScreeningPotentialSection (Ω × (Fin (N n) → UnitTorusCandidate)))
    (Bad : ℕ → ∀ n, Set (Ω × (Fin (N n) → UnitTorusCandidate))) :
    let ell (n : ℕ) := logCutoff (ε n)
    let L (n : ℕ) := (r n)⁻¹
    let hL₀ (n : ℕ) : Fact (0 < L n) := ⟨inv_pos.mpr (hr n)⟩
    let μ (n : ℕ) := physicalScreeningProductLaw P (ell n) (q n)
    let K (n : ℕ) := cutoffGreen m ((r n)^2) hm (pow_pos (hr n) 2)
    let ht (n : ℕ) := mul_pos hα (sq_pos_of_pos (hr n))
    let V (n : ℕ) (ω : Ω × (Fin (N n) → UnitTorusCandidate)) := effectivePotential (K n) ((U n).operator ω)
    let I (n : ℕ) (ω : Ω × (Fin (N n) → UnitTorusCandidate)) := @rareCenteredRealize (L n) (hL₀ n)
      (@rareScaledScreenedInverse (L n) m ((r n)^2) (hL₀ n) hm (pow_pos (hr n) 2) ((U n).operator ω))
    (∀ᶠ n in atTop, r n ≤ 1 ∧ 2*Real.pi*r n ≤ 1 ∧ 4*(α*(r n)^2) ≤ 1 ∧
      2*Real.sqrt (2*α) ≤ 1/r n ∧ 0 < z n ∧ roughThreshold strength (ell n) k₀ ≤ z n ∧ z n ≤ 1) →
    (∀ n, ∀ᵐ ω ∂(μ n), physicalScreeningGapAt m hm (hr n) δ ((U n).operator ω)) →
    (∀ᶠ n in atTop, Real.exp (-(c*ell n*(z n)^2)) ≤ (μ n).real (physicalRoughKernelGood (ht n) (r n) (z n) (V n) 0)ᶜ) →
    (∀ k, ∃ d > c*z₀^2, ∀ᶠ n in atTop, μ n (Bad k n) ≤ ENNReal.ofReal (Real.exp (-d*ell n))) →
    ∃ (θ : ℕ → ℕ) (ω : ∀ n, Ω × (Fin (N (θ n)) → UnitTorusCandidate)) (h : Coordinates 4 → ℝ)
      (R : EuclideanRealL2 →L[ℝ] EuclideanRealL2)
      (x y : ℕ → UnitTorus) (x₀ y₀ : Coordinates 4) (e : ℕ → ℝ),
      StrictMono θ ∧ Tendsto e atTop (𝓝 0) ∧ ‖R‖ ≤ 1/δ ∧
      (∀ n, physicalScreeningGapAt m hm (hr (θ n)) δ ((U (θ n)).operator (ω n))) ∧
      (∀ k, ∀ᶠ n in atTop, ω n ∉ Bad k (θ n)) ∧ MemLp h 2 volume ∧
      (∫ x, (h x)^2) ≤ 2*(c*z₀^2)*strength^2 ∧
      (∀ M (e' : ℝ), 0 < e' → ∀ᶠ n in atTop, ∀ w ∈ Metric.closedBall (0 : Coordinates 4) M,
        |rareOriginNoiseValue φ W strength (ε (θ n)) (r (θ n)) w (ω n).1-h w| < e') ∧
      (∀ g k, Tendsto (fun n ↦ ⟪g,I (θ n) (ω n) k⟫_ℝ) atTop (𝓝 ⟪g,R k⟫_ℝ)) ∧
      Tendsto (fun n ↦ rareCandidateLift (r (θ n)) (x n)) atTop (𝓝 x₀) ∧
      Tendsto (fun n ↦ rareCandidateLift (r (θ n)) (y n)) atTop (𝓝 y₀) ∧
      ∀ n, (1-e n)*z (θ n) <
        physicalRoughKernelEnvelope (ht (θ n)) (r (θ n)) (V (θ n) (ω n)) (x n) (y n) := by
  intro ell L hL₀ μ K ht V I hSc hGap hFail hBad
  obtain ⟨σ,x,y,A,D,hσ,hAM,hx,hy,hProb,hObs⟩ :=
    exists_physicalOrdinaryRarePoint_measurable_event μ hm hδ hα hStrength hz₀ ell r z hLog hr hz hk₀ hSc U
      (fun _ ↦ 0) hGap hFail
  let q₀ (n : ℕ) := q (σ n)
  let Bad₀ (k n : ℕ) := Bad k (σ n)
  have hBad₀ (k : ℕ) : ∃ d > c*z₀^2, ∀ᶠ n in atTop,
      μ (σ n) (Bad₀ k n) ≤ ENNReal.ofReal (Real.exp (-d*ell (σ n))) := by
    obtain ⟨d,hd,h⟩ := hBad k
    exact ⟨d,hd,hσ.tendsto_atTop.eventually h⟩
  obtain ⟨θ,ω,h,hθ,hA,hAvoid,hHp,hHnorm,hH⟩ := exists_physicalOrdinary_boundedZoom_profile_of_events P φ W
    (ε ∘ σ) (r ∘ σ) (fun n ↦ hε₀ (σ n)) (fun n ↦ hε₁ (σ n)) (fun n ↦ hr (σ n)) (fun n ↦ hr₁ (σ n))
    (hLog.comp hσ.tendsto_atTop) hs (hScale.comp hσ.tendsto_atTop) hStrength (mul_nonneg hc (sq_nonneg _))
    q₀ A Bad₀ (fun n ↦ (hAM n).nullMeasurableSet)
    (fun a ha ↦ by simpa only [neg_mul] using hProb a ha) hBad₀
  let t := σ ∘ θ
  have htθ := hσ.comp hθ
  have hGap' (n : ℕ) := (hObs (θ n) (ω n) (hA n)).1
  letI : SeparableSpace EuclideanRealL2 :=
    inferInstanceAs (SeparableSpace (Lp ℝ 2 (volume : Measure (Coordinates 4))))
  have hNorm (n : ℕ) : ‖I (t n) (ω n)‖ ≤ 1/δ := by
    letI : Fact (0 < L (t n)) := hL₀ (t n)
    have h := rareScaledScreenedInverse_norm_le (L := L (t n)) hm (pow_pos (hr (t n)) 2) hδ
      ((U (t n)).operator (ω n)) ((U (t n)).operator_inner_symmetric (ω n)) (hGap' n)
    have he : (L (t n))^2*(r (t n))^2 = 1 := by
      rw [← mul_pow,show L (t n)*r (t n) = 1 from inv_mul_cancel₀ (hr (t n)).ne',one_pow]
    exact (rareCenteredRealize_norm_le _).trans (h.trans_eq (by rw [he]))
  obtain ⟨ρ,R,hρ,hR,hW⟩ := exists_weak_operator_subsequence_real (div_nonneg zero_le_one hδ.le)
    (fun n ↦ I (t n) (ω n)) hNorm
  let j := θ ∘ ρ
  let t₀ := σ ∘ j
  have hj : StrictMono j := hθ.comp hρ
  have hNear : ∀ᶠ n in atTop, dist (x (j n)) (0:UnitTorus) ≤ 3*r (t₀ n) ∧
      dist (x (j n)) (y (j n))/r (t₀ n) ≤ D := (hj.tendsto_atTop.eventually hy).mono fun n hn ↦ ⟨hx (j n),hn⟩
  obtain ⟨ξ,x₀,y₀,hξ,_,_,hxLim,hyLim⟩ := exists_rareOrdinaryPoint_lift_subsequence (r ∘ t₀)
    (fun n ↦ hr (t₀ n)) (fun _ ↦ 0) (x ∘ j) (y ∘ j) hNear
  let k := j ∘ ξ
  let κ := ρ ∘ ξ
  let ζ := σ ∘ k
  let e (n : ℕ) := 1/((k n:ℝ)+1)
  have hk : StrictMono k := hj.comp hξ
  have hκ : StrictMono κ := hρ.comp hξ
  refine ⟨ζ,fun n ↦ ω (κ n),h,R,x ∘ k,y ∘ k,x₀,y₀,e,hσ.comp hk,
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hk.tendsto_atTop,hR,
    fun n ↦ hGap' (κ n),fun i ↦ hκ.tendsto_atTop.eventually (hAvoid i),hHp,hHnorm,
    fun M e' he' ↦ hκ.tendsto_atTop.eventually (hH M e' he'),
    fun g f ↦ (hW g f).comp hξ.tendsto_atTop,?_,?_,?_⟩
  · simpa only [comp_apply,sub_zero,t₀,k,ζ] using hxLim
  · simpa only [comp_apply,sub_zero,t₀,k,ζ] using hyLim
  · intro n
    exact (hObs (k n) (ω (κ n)) (hA (κ n))).2

end FixedMass
