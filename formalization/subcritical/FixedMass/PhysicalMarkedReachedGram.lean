import FixedMass.PhysicalMarkedDenseReachedProbes
import FixedMass.PhysicalMarkedReachedStartMode
import FixedMass.RareMarkedReachedPrefixTransport
import FixedMass.RareMarkedSelectedFullGram

/-! True initial and interval probabilities give simultaneous marked
Gram convergence on the same full sample used for rare Rayleigh selection. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass
namespace RareRayleighScales

local instance physicalMarkedReachedGramUnitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 6700000 in
set_option maxRecDepth 3500 in
theorem exists_physicalMarked_reached_Gram_exclusions
    (d : RareRayleighScales) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α c rate A z₁ H B rareRate a strength I J b Bclamp Aclip μ : ℝ} {k₀ : ℕ}
    (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) (hα : 0 < α) (hα' : 2*α < 1)
    (hc : 0 < c) (hRate : 0 < rate) (hA : 1 ≤ A) (hz₁ : 0 < z₁) (hH : 0 ≤ H)
    (hJ₀ : 0 < J) (hJ : I < J) (hB : 16 ≤ B) (hRareRate : 0 < rareRate)
    (ha : 1 < a) (hStrength : 0 < strength) (hb : 0 < b) (hClamp : 0 ≤ Bclamp) (hAclip : 0 ≤ Aclip)
    (φ : UnitTorusMollifier) (WN : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {N : ℕ → ℕ} (q : ∀ n, Fin (N n) → ScreeningRadius)
    (head lower : ℕ → ℕ) (hHead : ∀ n, head n ≤ N n) (hLower : ∀ n, lower n ≤ head n)
    (ε T C₀ floor : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hε₁ : ∀ n, ε n < 1)
    (hη : ∀ j, b*(a⁻¹)^j ≤ d.η j ∧ d.η j ≤ (a⁻¹)^j) :
    let L (n : ℕ) := logCutoff (ε n)
    let r₀ (n : ℕ) := c*ε n
    let hr₀ n := mul_pos hc (hε n)
    let clock (i : ℕ) := (i:ℝ)*Real.log a
    let R n := r₀ n*Real.exp (T n)
    let start n := max 0 (T n-20*Real.log (L n))
    let cut (j n : ℕ) := head n-j
    let hcut (j n : ℕ) : cut j n ≤ N n := (Nat.sub_le _ _).trans (hHead n)
    let qHead n := q n ∘ Fin.castLE (hHead n)
    let hCutHead (j n : ℕ) : cut j n ≤ head n := Nat.sub_le _ _
    let U₀ n := clampedScreeningInitial hClamp strength (ε n) (C₀ n)
      (φ.sample WN (ε n)) (φ.measurable_sample WN (ε n))
    let M n := physicalScreeningProductLaw P (L n) (q n)
    let pref (j n : ℕ) := q n ∘ Fin.castLE (hcut j n)
    let ν (j n : ℕ) := physicalScreeningProductLaw P (L n) (pref j n)
    let Uv j n := physicalScreeningValidOnProduct hm (U₀ n) (pref j n)
    let U j n := physicalScreeningOnSchedulePrefix m hm (U₀ n) (q n) (hcut j n)
    let t (j n : ℕ) := α*d.τ j n
    let ht (j n : ℕ) := mul_pos hα (d.hτ₀ j n)
    let K (j n : ℕ) := cutoffGreen m (d.τ j n) hm (d.hτ₀ j n)
    let Jv j n p := effectiveMarked (K j n) ((Uv j n).operator p)
    let e := torusOperatorMode 1 (0:Grid 4)
    let mass (j n : ℕ) := ∫ p,kernelPair (Jv j n p) e e ∂(ν j n)
    Tendsto ε atTop cutoffFilter → Tendsto (fun n => r₀ n/R n) atTop (𝓝 (0:ℝ)) →
    (∀ n, PhysicalOrdinaryReachedWindow P hm (hr₀ n) hα (L n) δ a B H (ε n*φ.radius)
        rate rareRate A (floor n) z₁ (T n) (U₀ n) (qHead n)) →
    (∀ᶠ n in atTop, 0 ≤ roughThreshold strength (L n) k₀ ∧
      floor n ≤ roughThreshold strength (L n) k₀ ∧ roughThreshold strength (L n) k₀ ≤ z₁) →
    (∀ n, clock (lower n) ≤ start n ∧ start n < clock (lower n+1)) →
    ((∀ᶠ n in atTop, r₀ n*Real.exp (start n) = (L n)^(-20:ℝ)*R n) ∨
      (∀ᶠ n in atTop, lower n=0 ∧ start n=0)) →
    (∀ᶠ n in atTop, Bclamp*c^2 ≤ 1/8 ∧
      |C₀ n| * (r₀ n)^2 ≤ 1/8 ∧ |C₀ n| * (r₀ n)^2 ≤ Aclip*coupling strength (ε n)^2) →
    (∀ n, R n = (d.L n)⁻¹) → (∀ j n, d.τ j n ≤ (R n)^2) →
    (∀ j, 1 ≤ j → ∀ n, d.τ j n = cutoffTime (r₀ n) (clock (cut j n))) →
    (∀ j n p, physicalScreeningGapAt m hm (Real.sqrt_pos.mpr (d.hτ₀ j n)) δ ((Uv j n).operator p)) →
    Tendsto (fun p : ℕ × ℕ => (mass p.1 p.2).re) rareIteratedLimit (𝓝 μ) →
    Tendsto (fun p : ℕ × ℕ => scaledCumulantNorm 0 (Real.sqrt (d.τ p.1 p.2))
      (removeCumulantDiagonal (t p.1 p.2) (physicalRelativeCumulant (ν p.1 p.2) (ht p.1 p.2)
        (fun _ : Fin 1 => Jv p.1 p.2) physicalMeanEndpointOrder))) rareIteratedLimit (𝓝 0) →
    ∃ Bad : ℕ → ∀ n, Set (Ω × (Fin (N n) → UnitTorusCandidate)),
      (∀ k, ∃ d > I, ∀ᶠ n in atTop, M n (Bad k n) ≤ ENNReal.ofReal (Real.exp (-d*L n))) ∧
      ∀ (θ : ℕ → ℕ) (hθ : StrictMono θ) (w : ∀ n, Ω × (Fin (N (θ n)) → UnitTorusCandidate)),
        (∀ n, validScreeningSample (w n) = w n) →
        (∀ k, ∀ᶠ n in atTop, w n ∉ Bad k (θ n)) →
        ∀ f k : EuclideanRealL2, Tendsto (fun p =>
          ⟪f,(d.subsequence θ hθ).centeredMarkedGram hm hα (fun j n => (U j (θ n)).operator (w n)) p k⟫_ℝ)
          rareIteratedLimit (𝓝 (μ*⟪f,k⟫_ℝ)) := by
  intro L r₀ hr₀ clock R start cut hcut qHead hCutHead U₀ M pref ν Uv U t ht K Jv e mass
    hCutoff hRel hWin hFloor hBracket hMode hClip hR hScale hτ hGap hScalar hProj
  have hL : Tendsto L atTop atTop := tendsto_logCutoff_atTop.comp hCutoff
  have hL₀ (n : ℕ) : 0 < L n := logCutoff_pos (hε n) (hε₁ n)
  have hClock : Monotone clock := fun _ _ hab => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) (Real.log_pos ha).le
  have hStop (j : ℕ) (hj : 1 ≤ j) :
      ∀ᶠ n in atTop, start n ∈ Icc (clock (lower n)) (if lower n=head n then T n else clock (lower n+1)) ∧
        start n ≤ clock (cut j n) := by
    have hη₀ : 0 < d.η j := (mul_pos hb (pow_pos (inv_pos.mpr (zero_lt_one.trans ha)) j)).trans_le (hη j).1
    have hRel' : Tendsto (fun n => r₀ n*Real.exp (clock (cut j n))/R n) atTop (𝓝 (d.η j)) :=
      (d.relativeRadius_lim j).congr fun n => by
        rw [hτ j hj n,cutoffTime_eq_logRadius_sq,Real.sqrt_sq (mul_pos (hr₀ n) (Real.exp_pos _)).le,hR n]
    filter_upwards [eventually_physicalRare_start_lt_of_relative_limit L r₀ T (fun n => clock (cut j n))
      hL₀ hr₀ hL hRel hη₀ hRel'] with n hn
    refine ⟨⟨(hBracket n).1,?_⟩,hn.le⟩
    by_cases h : lower n=head n
    · rw [if_pos h]
      exact hn.le.trans ((hClock (hCutHead j n)).trans (hWin n).clock_lower)
    · rw [if_neg h]
      exact (hBracket n).2.le
  obtain ⟨probe,BadHead,hDense,hBadHead,hProbe⟩ := d.exists_physicalMarked_denseReached_probe_exclusions
    (k₀ := k₀) hm hδ hα hα' hRate hA hz₁ hH hJ₀ hJ hB hRareRate ha hStrength.le hb φ WN
    qHead L r₀ T ε (fun _ => Bclamp) C₀ floor hL₀ hr₀ hL hε (fun _ => hClamp) hη lower hLower
    hWin hFloor hRel hBracket hR hScale hτ (by
      intro j hj F K C hC t ht w ψ G S hψ
      obtain ⟨E,hE,hTail⟩ := exists_physicalMarked_reachedStart_tensor_tail hm hδ hδsmall hα hc ha hH
        (show 0 < J+1 from add_pos hJ₀ zero_lt_one) hC hAclip hStrength φ WN
        qHead lower hLower T ε (fun _ => Bclamp) C₀ floor (fun n => clock (cut j n))
        hε hε₁ (fun _ => hClamp) w F K hCutoff hRel hWin (hStop j hj) hMode hClip hψ
      exact ⟨E,hE,1,zero_le_one,by simpa only [one_mul] using hTail⟩)
  obtain ⟨Bad,hBad,hFluct⟩ := d.exists_full_schedule_marked_fluctuation_exclusions hm hα
    q head hHead cut hCutHead U₀ L probe BadHead hBadHead hProbe
  refine ⟨Bad,hBad,fun θ hθ w hw hKeep => ?_⟩
  exact d.tendsto_centeredMarkedGram_on_full_schedule_subsequence hm hδ hα hClamp φ WN
    ε L C₀ hε q cut hcut probe hDense θ hθ w hw hGap (hFluct θ w hθ hKeep) hScalar hProj

end RareRayleighScales
end FixedMass
