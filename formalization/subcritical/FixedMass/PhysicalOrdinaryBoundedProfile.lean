import FixedMass.RareRetainedEvents
import FixedMass.RareOriginUniformSelection
import FixedMass.ScreeningSupplyLaw

/-! The ordinary bounded-zoom Gaussian profile and the finite Poisson
exclusions refer to the same actual physical samples. -/

open Filter Function MeasureTheory Metric PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 3300000 in
set_option maxRecDepth 3500 in
theorem exists_physicalOrdinary_boundedZoom_profile_of_events
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (ε r : ℕ → ℝ) (hε₀ : ∀ n, 0 < ε n) (hε₁ : ∀ n, ε n < 1)
    (hr₀ : ∀ n, 0 < r n) (hr₁ : ∀ n, r n ≤ 1)
    (hLog : Tendsto (fun n ↦ logCutoff (ε n)) atTop atTop)
    {s : ℝ} (hs : 0 < s) (hScale : Tendsto (fun n ↦ ε n/r n) atTop (𝓝 s))
    {strength cost : ℝ} (hStrength : 0 < strength) (hCost : 0 ≤ cost)
    {N : ℕ → ℕ} (q : ∀ n, Fin (N n) → ScreeningRadius)
    (A : ∀ n, Set (Ω × (Fin (N n) → UnitTorusCandidate)))
    (Bad : ℕ → ∀ n, Set (Ω × (Fin (N n) → UnitTorusCandidate))) :
    let ell (n : ℕ) := logCutoff (ε n)
    let μ (n : ℕ) := physicalScreeningProductLaw P (ell n) (q n)
    (∀ n, NullMeasurableSet (A n) (μ n)) →
    (∀ a > cost, ∀ᶠ n in atTop, ENNReal.ofReal (Real.exp (-a*ell n)) ≤ μ n (A n)) →
    (∀ k, ∃ d > cost, ∀ᶠ n in atTop, μ n (Bad k n) ≤ ENNReal.ofReal (Real.exp (-d*ell n))) →
    ∃ (θ : ℕ → ℕ) (ω : ∀ n, Ω × (Fin (N (θ n)) → UnitTorusCandidate)) (h : Coordinates 4 → ℝ),
      StrictMono θ ∧ (∀ n, ω n ∈ A (θ n)) ∧ (∀ k, ∀ᶠ n in atTop, ω n ∉ Bad k (θ n)) ∧
      MemLp h 2 volume ∧ (∫ x, (h x)^2) ≤ 2*cost*strength^2 ∧
      ∀ R (e : ℝ), 0 < e → ∀ᶠ n in atTop, ∀ x ∈ closedBall (0 : Coordinates 4) R,
        |rareOriginNoiseValue φ W strength (ε (θ n)) (r (θ n)) x (ω n).1-h x| < e := by
  intro ell μ hAmeas hA hBad
  let Ξ := Ω × (∀ n, Fin (N n) → UnitTorusCandidate)
  let ν : Measure Ξ := P.prod (screeningSupply ell q)
  letI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (P.prod (screeningSupply ell q)))
  let proj (n : ℕ) : Ξ → Ω × (Fin (N n) → UnitTorusCandidate) := fun w ↦ (w.1,w.2 n)
  have hProj (n : ℕ) : MeasurePreserving (proj n) ν (μ n) :=
    measurePreserving_screeningSupply_projection ell q P n
  let fst := measurePreserving_screeningSupply_original ell q P
  let W₀ := W.pullback fst
  let good (n : ℕ) : Set Ξ := {w | φ.sample W₀ (ε n) w = φ.sample W (ε n) w.1}
  have hGood (n : ℕ) : ∀ᵐ w ∂ν, w ∈ good n := φ.ae_sample_pullback W fst (hε₀ n)
  let A₀ (n : ℕ) : Set Ξ := ((proj n) ⁻¹' (A n)) ∩ good n
  let Bad₀ (k n : ℕ) : Set Ξ := (proj n) ⁻¹' (toMeasurable (μ n) (Bad k n))
  have hA₀ : ∀ a > cost, ∀ᶠ n in atTop, ENNReal.ofReal (Real.exp (-a*ell n)) ≤ ν (A₀ n) := by
    intro a ha
    filter_upwards [hA a ha] with n hn
    have hEq : ν (A₀ n) = μ n (A n) :=
      (measure_inter_conull (hGood n)).trans ((hProj n).measure_preimage (hAmeas n))
    exact hn.trans_eq hEq.symm
  have hBad₀ (k : ℕ) : ∃ d > cost, ∀ᶠ n in atTop,
      ν (Bad₀ k n) ≤ ENNReal.ofReal (Real.exp (-d*ell n)) := by
    obtain ⟨d,hd,h⟩ := hBad k
    refine ⟨d,hd,?_⟩
    filter_upwards [h] with n hn
    have hEq : ν (Bad₀ k n) = μ n (Bad k n) :=
      ((hProj n).measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet).trans (measure_toMeasurable _)
    exact hEq.le.trans hn
  obtain ⟨σ,A₁,hσ,hA₁,hSub,hAvoid⟩ :=
    exists_rare_events_retaining_rate_and_avoiding_countably (fun _ ↦ ν) ell hLog A₀ Bad₀ hA₀ hBad₀
  have hZoom := tendsto_rareOrigin_zoom ε r hε₀ hr₀ hLog hs hScale
  obtain ⟨ξ,ω,h,hξ,hω,hMem,hNorm,hUniform⟩ := rareOrigin_uniform_profile_selection φ
    (fun _ ↦ ν) (fun _ ↦ W₀) (ε ∘ σ) (r ∘ σ)
      (fun n ↦ hε₀ (σ n)) (fun n ↦ hε₁ (σ n)) (fun n ↦ hr₀ (σ n)) (fun n ↦ hr₁ (σ n))
    (hLog.comp hσ.tendsto_atTop) (hZoom.comp hσ.tendsto_atTop) hs
    (hScale.comp hσ.tendsto_atTop) hStrength hCost A₁ hA₁
  let θ := σ ∘ ξ
  have hAω (n : ℕ) : ω n ∈ A₀ (θ n) := hSub (ξ n) (hω n)
  refine ⟨θ,fun n ↦ proj (θ n) (ω n),h,hσ.comp hξ,fun n ↦ (hAω n).1,?_,hMem,hNorm,?_⟩
  · intro j
    filter_upwards [hξ.tendsto_atTop.eventually_gt_atTop j] with n hn hbad
    exact hAvoid j (ξ n) hn (ω n) (hω n) (subset_toMeasurable _ _ hbad)
  · intro R e he
    filter_upwards [hUniform R e he] with n hn x hx
    have hEq : φ.sample W₀ (ε (θ n)) (ω n) = φ.sample W (ε (θ n)) (ω n).1 := (hAω n).2
    have h' := hn x hx
    change |rareOriginNoiseValue φ W₀ strength (ε (θ n)) (r (θ n)) x (ω n)-h x| < e at h'
    unfold rareOriginNoiseValue at h' ⊢
    rw [hEq] at h'
    exact h'

end FixedMass
