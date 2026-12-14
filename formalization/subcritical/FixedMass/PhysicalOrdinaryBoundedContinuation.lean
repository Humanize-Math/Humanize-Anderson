import FixedMass.PhysicalOrdinaryBoundedExclusions
import FixedMass.PhysicalOrdinaryBoundedSelection
import FixedMass.PhysicalOrdinaryBoundedSelectedClosure
import FixedMass.RareRayleighBoundedZoomContradiction

/-! A positive rough threshold cannot fail on the actual bounded-zoom
continuation sequence under the reached gap and activation rates. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

theorem tendsto_physicalOrdinary_boundedZoom_counterterm
    (ε r C : ℕ → ℝ) (hε₀ : ∀ n, 0<ε n) (hε₁ : ∀ n, ε n<1) (hr : ∀ n, 0<r n)
    (hLog : Tendsto (fun n ↦ logCutoff (ε n)) atTop atTop)
    {c₀ s S strength : ℝ} (hc₀ : 0<c₀) (hs : 0<s)
    (hScale : Tendsto (fun n ↦ ε n/r n) atTop (𝓝 s))
    (hC : ∀ᶠ n in atTop, |C n| * (c₀*ε n)^2 ≤ S*(coupling strength (ε n))^2) :
    Tendsto (fun n ↦ (r n)^2*C n) atTop (𝓝 0) := by
  refine tendsto_rareOrigin_counterterm_of_initial_budget ε r ε C hε₀ hε₁ hr hLog hs hScale
    strength (C := S/c₀^2) ?_
  filter_upwards [hC] with n hn
  refine ⟨le_rfl,?_⟩
  calc
    _ = (|C n| * (c₀*ε n)^2)/c₀^2 := by field_simp [hc₀.ne'] <;> ring
    _ ≤ _ := div_le_div_of_nonneg_right hn (sq_nonneg _)
    _ = _ := by ring

set_option maxHeartbeats 5500000 in
set_option maxRecDepth 3500 in
theorem exists_physicalOrdinary_boundedZoom_no_failure
    {m δ α M : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hM : 0 ≤ M) :
    ∃ B > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (WN : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      (hTalenti : TalentiSharpSobolev4)
      (ε r z C₀ : ℕ → ℝ) (hε₀ : ∀ n, 0 < ε n) (hε₁ : ∀ n, ε n < 1)
      (hr : ∀ n, 0 < r n) (hr₁ : ∀ n, r n ≤ 1) (hLog : Tendsto (fun n ↦ logCutoff (ε n)) atTop atTop)
      {s a c₀ Bwidth Bclamp strength : ℝ} (hs : 0 < s) (ha : 1 < a) (hc₀ : 0 < c₀) (hBwidth : 16 ≤ Bwidth)
      (hBclamp : 0 ≤ Bclamp) (hStrength : 0 < strength)
      (hScale : Tendsto (fun n ↦ ε n/r n) atTop (𝓝 s))
      (hC : Tendsto (fun n ↦ (r n)^2*C₀ n) atTop (𝓝 0))
      {κ c z₀ dRare : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hc : 0 ≤ c) (hz₀ : 0 < z₀) (hz₀₁ : z₀ ≤ 1)
      (hz : Tendsto z atTop (𝓝 z₀)) (hRare : c*z₀^2 < dRare)
      (hSob : Real.sqrt (2*c*strength^2) ≤ min M ((1-κ)*Real.sqrt sobolevSq))
      (hBudget : B*Real.sqrt (2*c*strength^2) < 1)
      {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
      {N : ℕ → ℕ} (q : ∀ n, Fin (N n) → ScreeningRadius) (k : ℕ → ℕ) (hk : ∀ n, k n ≤ N n),
      let ell (n : ℕ) := logCutoff (ε n)
      let r₀ (n : ℕ) := c₀*ε n
      let U₀ (n : ℕ) := clampedScreeningInitial hBclamp strength (ε n) (C₀ n)
        (φ.sample WN (ε n)) (φ.measurable_sample WN (ε n))
      let μ (n : ℕ) := physicalScreeningProductLaw P (ell n) (q n)
      let U (n : ℕ) := physicalScreeningOnSchedulePrefix m hm (U₀ n) (q n) (hk n)
      let K (n : ℕ) := cutoffGreen m ((r n)^2) hm (pow_pos (hr n) 2)
      let ht (n : ℕ) := mul_pos hα (sq_pos_of_pos (hr n))
      let V (n : ℕ) (p : Ω × (Fin (N n) → UnitTorusCandidate)) := effectivePotential (K n) ((U n).operator p)
      (∀ n, r₀ n*a^(k n) ≤ r n) →
      (∀ᶠ n in atTop, r n ≤ 1 ∧ 2*Real.pi*r n ≤ 1 ∧ 4*(α*(r n)^2) ≤ 1 ∧
        2*Real.sqrt (2*α) ≤ 1/r n ∧ 0 < z n ∧ roughThreshold strength (ell n) k₀ ≤ z n ∧ z n ≤ 1) →
      (∀ n, ∀ᵐ p ∂(μ n), physicalScreeningGapAt m hm (hr n) δ ((U n).operator p)) →
      (∀ᶠ n in atTop, ∀ i : Fin (N n), i.val < k n →
        let Q := q n i
        let u := q n ∘ Fin.castLE i.isLt
        let v := u ∘ Fin.castSucc
        (Q.width = Bwidth*Q.radius ∧ Q.width ≤ 8 ∧ 0 < Q.delta ∧ Q.radius/2 ≤ 1) ∧ r₀ n ≤ Q.radius ∧
        physicalScreeningProductLaw P (ell n) v
          {p | screeningEnergy m hm Q (physicalScreeningOnProduct m hm (U₀ n) v) p 0 < 5*Q.delta} ≤
            ENNReal.ofReal (Real.exp (-(dRare*ell n)))) →
      (∀ᶠ n in atTop, Real.exp (-(c*ell n*(z n)^2)) ≤
        (μ n).real (physicalRoughKernelGood (ht n) (r n) (z n) (V n) 0)ᶜ) → False := by
  obtain ⟨B,hB,hMain⟩ := exists_physicalOrdinary_boundedZoom_selected_contradiction hm hδ hα hM
  refine ⟨B,hB,?_⟩
  intro Ω _ P _ φ WN hTalenti ε r z C₀ hε₀ hε₁ hr hr₁ hLog s a c₀ Bwidth Bclamp strength
    hs ha hc₀ hBwidth hBclamp hStrength hScale hC κ c z₀ dRare hκ hκ₁ hc hz₀ hz₀₁ hz hRare hSob
    hBudget k₀ hk₀ N q k hk ell r₀ U₀ μ U K ht V hClock hSc hGap hStages hFail
  let η := c₀*s/2
  have hη : 0<η := half_pos (mul_pos hc₀ hs)
  have hZoom : Tendsto (fun n ↦ r₀ n/r n) atTop (𝓝 (c₀*s)) := by
    refine (hScale.const_mul c₀).congr fun n ↦ ?_
    dsimp only [r₀]
    ring
  have hZoom' : ∀ᶠ n in atTop, η*r n ≤ r₀ n := by
    filter_upwards [hZoom.eventually (Ioi_mem_nhds (half_lt_self (mul_pos hc₀ hs)))] with n hn
    exact (le_div_iff₀ (hr n)).1 hn.le
  have hBound := physicalOrdinarySchedule_depth_bounded_of_bounded_zoom ha (mul_pos hc₀ hs)
    r₀ r (fun n ↦ mul_pos hc₀ (hε₀ n)) hr k hZoom hClock
  obtain ⟨Bad,_,hBad,hWin⟩ := exists_physicalOrdinary_boundedZoom_window_exclusions P φ WN ε r ell
    (fun _ ↦ Bclamp) C₀ hε₀ hr (fun _ ↦ hBclamp) hLog hm hBwidth hη hRare q k hk
    (by filter_upwards [hStages,hZoom'] with n hn hηn i hi
        exact ⟨(hn i hi).1,hηn.trans (hn i hi).2.1,(hn i hi).2.2⟩)
  obtain ⟨θ,ω,h,R,x,y,x₀,y₀,e,hθ,he,_,hGap',hAvoid,hMem,hNorm,hRaw,hR,hx,hy,hObs⟩ :=
    exists_physicalOrdinary_boundedZoom_selection P φ WN ε r z hε₀ hε₁ hr hr₁ hLog hs hScale
      hm hδ hα hStrength hc hz₀ hz hk₀ q U Bad hSc hGap hFail hBad
  let L (n : ℕ) := (r (θ n))⁻¹
  let hL₀ (n : ℕ) : Fact (0<L n) := ⟨inv_pos.mpr (hr (θ n))⟩
  have hL : Tendsto L atTop atTop := by
    have h := (tendsto_rareOrigin_zoom ε r hε₀ hr hLog hs hScale).comp hθ.tendsto_atTop
    simpa only [one_div] using h
  have hZero (j M' : ℕ) : ∀ᶠ n in atTop, ∀ i : Fin (N (θ n)), i.val = j → i.val < k (θ n) →
      ∀ x ∈ Metric.closedBall (0:UnitTorus) ((M':ℝ)*r (θ n)),
        physicalScreeningLastJump m hm (U₀ (θ n)) (q (θ n) ∘ Fin.castLE i.isLt)
          (screeningPrefixView i.isLt (ω n)) x = 0 := by
    filter_upwards [hθ.tendsto_atTop.eventually (hWin j M'),hAvoid (Nat.pair j M')] with n hn hn'
    exact hn (ω n) hn'
  have rEq (n : ℕ) : (L n)⁻¹ = r (θ n) := inv_inv _
  have hFinal := hMain φ WN L hL₀ hL (ε ∘ θ) (C₀ ∘ θ) (fun n ↦ hε₀ (θ n)) (strength := strength) hs hBclamp
    (fun n ↦ q (θ n)) (k ∘ θ) (fun n ↦ hk (θ n)) ω R hTalenti h hMem hκ hκ₁ hz₀ hz₀₁ hc (sq_nonneg strength)
  simp only [rEq,comp_apply] at hFinal
  exact hFinal (hScale.comp hθ.tendsto_atTop) (hC.comp hθ.tendsto_atTop)
    (let ⟨K,hK⟩ := hBound; ⟨K,hθ.tendsto_atTop.eventually hK⟩)
    hZero hGap' hR hNorm hSob hBudget hRaw x y x₀ y₀ (z ∘ θ) e hx hy (hz.comp hθ.tendsto_atTop) he
    (.of_forall fun n ↦ (hObs n).le)

end FixedMass
