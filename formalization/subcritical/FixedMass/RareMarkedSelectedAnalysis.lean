import FixedMass.RareRayleighMarkedHeatRate
import FixedMass.RareRayleighMarkedGlobalHistory
import FixedMass.RareMarkedLimitSeries
import FixedMass.RareRayleighProfileWeakEquation

/-! The true marked increments and the selected smoothed operators give
the distributional equation with one global nonnegative screening source. -/

open Filter Function MeasureTheory Metric PAM4D Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass
namespace RareRayleighScales

local instance rareMarkedSelectedAnalysisUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem rareMarked_scaledPotential_eq_at_time (d : RareRayleighScales)
    {m α t : ℝ} (hm : 0 < m) (hα : 0 ≤ α) (j n : ℕ) (ht : 0 < t) (h : t = d.τ j n)
    (A : UnitTorusOperator) :
    @rareCenteredRealize (d.L n) (d.hL₀ n)
      (@rareScaledSmoothedPotential (d.L n) m α t (d.hL₀ n) hm hα ht A) =
      @rareCenteredRealize (d.L n) (d.hL₀ n)
        (@rareScaledSmoothedPotential (d.L n) m α (d.τ j n) (d.hL₀ n) hm hα (d.hτ₀ j n) A) := by
  subst t
  rfl

set_option maxHeartbeats 6200000 in
set_option maxRecDepth 3500 in
theorem marked_weak_equation_of_selected_windows (d : RareRayleighScales)
    {Ω : Type} [MeasurableSpace Ω] {Ω₀ : Type*} [MeasurableSpace Ω₀] {m δ α C B μ : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : α < 1) (hC : 0 ≤ C) (hB : 0 < B)
    (U : ℕ → ℕ → ScreeningPotentialSection Ω) (ω : ℕ → Ω)
    (R R₂ : ℕ → EuclideanRealL2 →L[ℝ] EuclideanRealL2)
    (N : ℕ → ℕ → ℕ) (hN : ∀ j n, 0 < N j n) {Ncover : ℕ}
    (n₀ : ℕ → ℕ → ℕ) (U₀ : ℕ → ℕ → ScreeningPotentialSection Ω₀)
    (Qstep : ∀ i n, Fin (n₀ i n+1) → ScreeningRadius)
    (sample : ∀ i n, Ω₀ × (Fin (n₀ i n+1) → UnitTorusCandidate))
    (ρstep : ℕ → ℕ → ℝ) (ηstep : ℕ → ℝ) (hρstep : ∀ i n, 0 < ρstep i n)
    (hηstep : ∀ i, 0 < ηstep i) (hStepLim : ∀ i, Tendsto (ρstep i) atTop (𝓝 (ηstep i)))
    {P Q q G : ℝ} (hP : 0 < P) (hQ : 0 ≤ Q) (hq : 0 < q) (hq₁ : q < 1) (hG : 1 ≤ G)
    (hLower : ∀ j, P*q^j ≤ d.η j) (hUpper : ∀ j, d.η j ≤ Q*q^j)
    (hLowerStep : ∀ i, P*q^i ≤ ηstep i) (hUpperStep : ∀ i, ηstep i ≤ Q*q^i)
    (hMono : ∀ j, d.η (j+1) ≤ d.η j) (hRatio : ∀ j, α*(d.η j)^2 ≤ (d.η (j+1))^2)
    (hEarlier : ∀ j, d.η j ≤ G*d.η (j+1)) (h : EuclideanRealL2) :
    let r (n : ℕ) := (d.L n)⁻¹
    let l (j n : ℕ) := Real.sqrt (d.τ j n)
    let hl (j n : ℕ) := Real.sqrt_pos.2 (d.hτ₀ j n)
    let W (j n : ℕ) := (U j n).operator (ω n)
    let V (j n : ℕ) := effectivePotential (cutoffGreen m (d.τ j n) hm (d.hτ₀ j n)) (W j n)
    let I (j n : ℕ) := d.centeredInverse hm W j n
    let J (i n : ℕ) (x : UnitTorus) := physicalScreeningLastJump m hm (U₀ i n) (Qstep i n) (sample i n) x
    let Tₙ (j n : ℕ) := @rareCenteredRealize (d.L n) (d.hL₀ n)
      (@rareScaledSmoothedPotential (d.L n) m α (d.τ j n) (d.hL₀ n) hm hα.le (d.hτ₀ j n) (W j n))
    let E (j : ℕ) := rareEuclideanHeatAtTime (α*(d.η j)^2)
    let last (i n : ℕ) := Qstep i n (Fin.last (n₀ i n))
    let cand (i n : ℕ) := (screeningLastView (sample i n)).2
    let energy (i n : ℕ) := screeningEnergy m hm (last i n)
      (physicalScreeningOnProduct m hm (U₀ i n) (Qstep i n ∘ Fin.castSucc))
      (screeningLastView (sample i n)).1
    let centers (i n : ℕ) :=
      rareLiftedActiveCenters (last i n).delta (fun z => ((cand i n).2 z).1) (fun z => ((cand i n).2 z).2)
        (energy i n) (fun z => rareCandidateLift (r n) (((cand i n).2 z).1))
    (∀ j n, physicalScreeningGapAt m hm (hl j n) δ (W j n)) →
    (∀ j n x, (U 0 n).value (ω n,x) ≤ (U j n).value (ω n,x)) →
    (∀ j f g, Tendsto (fun n => ⟪f,I j n g⟫_ℝ) atTop (𝓝 ⟪f,R j g⟫_ℝ)) →
    (∀ j f g, Tendsto (fun n => ⟪f,(I j n*I j n) g⟫_ℝ) atTop (𝓝 ⟪f,R₂ j g⟫_ℝ)) →
    (∀ j n, 1/(N j n:ℝ) ≤ l j n) →
    (∀ j M, 1 ≤ M → ∀ᶠ n in atTop,
      (∑ i ∈ physicalRoughWindowCells (N j n) 0 (r n) (l j n) M,
        (physicalRoughKernelSupremum (mul_pos hα (sq_pos_of_pos (hl j n))) (l j n)
          (V j n) (unitCoarseGridCentre (N j n) i))^2) ≤ C*(physicalRoughPolyLog (d.η j) M)^4) →
    (∀ v t : EuclideanRealL2, Tendsto (fun p => ⟪v,d.centeredMarkedGram hm hα W p t⟫_ℝ)
      rareIteratedLimit (𝓝 (μ*⟪v,t⟫_ℝ))) →
    (∀ i n, (last i n).radius = r n*ρstep i n) →
    (∀ i n, (last i n).width = B*(last i n).radius) →
    (∀ i, ∀ᶠ n in atTop, W (i+1) n-W i n =
      (physicalScreeningLastJumpSection m hm (U₀ i n) (Qstep i n)).operator (sample i n)) →
    (∀ i M, 0 ≤ M → ∀ᶠ n in atTop, ∃ E : Finset UnitTorus, E.card ≤ Ncover ∧
      ∀ x ∈ closedBall (0:UnitTorus) (r n*M), J i n x ≠ 0 →
        ∃ z ∈ E, x ∈ closedBall z ((last i n).radius/2)) →
    (∀ i (M : ℕ), ∀ᶠ n in atTop, cand i n ∉ hasLocalUncoveredCandidatePoint (last i n) (0:UnitTorus) (r n*(M:ℝ))) →
    (∀ i (M : ℕ), (∀ᶠ n in atTop, centers i n ∩ closedBall 0 (M:ℝ) = ∅) ∨
      (∃ (K : ℕ → NonemptyCompacts (Coordinates 4)) (S : NonemptyCompacts (Coordinates 4)),
        (∀ᶠ n in atTop, (K n : Set (Coordinates 4)) = centers i n ∩ closedBall 0 (M:ℝ)) ∧
        Tendsto (fun n => hausdorffDist (K n : Set (Coordinates 4)) S) atTop (𝓝 0))) →
    (∀ k : RareWeakPDETest, ∃ (Cweighted : ℝ) (p : ℕ), 0 ≤ Cweighted ∧
      ∀ (j : ℕ) (w : EuclideanRealL2) (v : Coordinates 4 → ℝ) (M : ℝ) (H : EuclideanRealL2),
      Continuous v → HasCompactSupport v → ⇑w =ᵐ[volume] v → 0 ≤ M →
      (∀ x, (1+‖x‖)^12*‖v x‖ ≤ M) →
      Tendsto (fun n => Tₙ j n k.asLp) atTop (𝓝 H) →
      ‖⟪H,w⟫_ℝ-(∫ x,h x*(E j k.asLp x*E j w x))‖ ≤ Cweighted*(d.η j)^2*((j:ℝ)+1)^p*M) →
    ∃ Z : ℕ → Set (Coordinates 4), (∀ i, IsClosed (Z i)) ∧ ∀ f : RareWeakPDETest,
      let u := R 0 f.asLp
      let b (i : ℕ) := rareAddedPotential (Z i) (ηstep i) B
      (∃ K β : ℝ, 0 ≤ K ∧ 0 < β ∧ ∀ t > 0, ‖rareEuclideanHeatAtTime t u-u‖ ≤ K*t^β) ∧
      (∀ i, Integrable (fun x => b i x*u x)) ∧ Summable (fun i => ∫ x,‖b i x*u x‖) ∧
      (∀ k : RareWeakPDETest,
        ⟪k.negativeLaplacianAsLp,u⟫_ℝ + ⟪k.asLp,d.correction 0 u⟫_ℝ - (∫ x,h x*k.value x*u x) +
          (∑'i, μ*(∫ x,k.value x*b i x*u x)) = ⟪k.asLp,f.asLp⟫_ℝ) ∧
      hasWeakNegativeLaplacian4 u (fun x => f.asLp x-(d.correction 0 u) x+h x*u x-μ*rareSummedAddedPotential b x*u x) := by
  intro r l hl W V I J Tₙ E last cand energy centers hGap hOrder hR hR₂ hGrid hWindow hGram
    hRad hWidth hStep hCover hNoHole hCenters hApprox
  obtain ⟨Z,hZ,⟨c,hCoverZ⟩,hMarked⟩ := d.exists_global_centered_marked_laterAddition_limits
    hm hδ hα hα' hB U ω n₀ U₀ Qstep sample hP hQ hq hq₁ hG hUpper ρstep ηstep hρstep hηstep hStepLim
    hLowerStep hUpperStep hEarlier hGap hOrder hGram hRad hWidth hStep hCover hNoHole hCenters
  obtain ⟨T,S,D,γ,hD,hγ,hT,_,hApply,hRaw,hDecay,hPoly⟩ := d.exists_selected_rareRoughProfile_family
    hm hδ hα hC U ω R R₂ N hN hGap hR hR₂ hGrid hWindow
  have hStrong (j : ℕ) (k : RareWeakPDETest) : Tendsto (fun n => Tₙ j n k.asLp) atTop (𝓝 (S j k.asLp)) := by
    refine (hRaw j (fun _ => k.asLp) k.asLp tendsto_const_nhds).congr fun n => ?_
    exact congrArg (fun A : EuclideanRealL2 →L[ℝ] EuclideanRealL2 => A k.asLp)
      (d.rareMarked_scaledPotential_eq_at_time hm hα.le j n (pow_pos (hl j n) 2)
        (Real.sq_sqrt (d.hτ₀ j n).le) (W j n))
  have hRj (j : ℕ) : 1 ≤ ((j:ℝ)+1)^2+d.η j := by
    have h₀ : 1 ≤ (j:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg j)
    have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) h₀ 2
    nlinarith only [h₁,d.hη₀ j]
  refine ⟨Z,hZ,fun f => ?_⟩
  let u := R 0 f.asLp
  let b (i : ℕ) := rareAddedPotential (Z i) (ηstep i) B
  have hWeak (k : EuclideanRealL2) : Tendsto (fun n => ⟪k,I 0 n f.asLp⟫_ℝ) atTop (𝓝 ⟪k,u⟫_ℝ) := hR 0 k f.asLp
  obtain ⟨K,β,hK,hβ,hHeat⟩ := d.exists_centeredInverse_heat_rate_from_marked_selected_history
    hm hδ hα hα' hC U ω R R₂ N hN n₀ U₀ Qstep sample ρstep ηstep hρstep hηstep hStepLim
    hP hQ hq hq₁ hG hLower hUpper hLowerStep hUpperStep hMono hRatio hEarlier f hGap hOrder hR hR₂ hGrid hWindow
    hRad hWidth hStep hCover
  obtain ⟨a,F,ha,_,hF,hMor,_⟩ := d.exists_centeredInverse_morrey_uniform (Ω := Ω)
    hm hδ hG U ω 0 hEarlier (fun j _ => hGap j) (fun j _ => hOrder j) f.asLp u hWeak
  obtain ⟨hBint,hBsum⟩ := rareMarkedLimit_series_of_morrey ηstep Z hηstep hB hP hq hq₁
    hLowerStep hUpperStep c hCoverZ u ha hF (fun z _ hs => hMor z _ hs)
  have hTest (k : RareWeakPDETest) :
      ⟪k.negativeLaplacianAsLp,u⟫_ℝ + ⟪k.asLp,d.correction 0 u⟫_ℝ - (∫ x,h x*k.value x*u x) +
        (∑'i, μ*(∫ x,k.value x*b i x*u x)) = ⟪k.asLp,f.asLp⟫_ℝ := by
    obtain ⟨Cweighted,p,hCweighted,hApprox'⟩ := hApprox k
    obtain ⟨_,hAdd⟩ := hMarked f k u hWeak
    let z := ∑'i, μ*(∫ x,b i x*(k.asLp x*u x))
    have hEq := d.tested_weak_equation_on_selected_profile hm hδ hα hα' hC U ω R R₂ N hN hP hQ hq hq₁
      hLower hUpper hβ hK hCweighted p 0 f k h z T S hT hApply hD hγ hDecay
      (fun j => hPoly j _ (hRj j)) hGap hR hR₂ hGrid hWindow (fun j => hStrong j k) hHeat
      (fun j w v M hv hSupp heq hM hB => hApprox' j w v M (S j k.asLp) hv hSupp heq hM hB (hStrong j k))
      hAdd
    have hI (i : ℕ) : (∫ x,b i x*(k.asLp x*u x)) = ∫ x,k.value x*b i x*u x := by
      apply integral_congr_ae
      have hK' : ⇑k.asLp =ᵐ[(volume : Measure (Coordinates 4))] k.value := MemLp.coeFn_toLp _
      filter_upwards [hK'] with x hx
      rw [hx]
      ring
    have hz : z = ∑'i, μ*(∫ x,k.value x*b i x*u x) :=
      tsum_congr fun i => congrArg (μ * ·) (hI i)
    have hPotential : (∫ x,h x*(k.value x*u x)) = ∫ x,h x*k.value x*u x :=
      integral_congr_ae (.of_forall fun x => (mul_assoc _ _ _).symm)
    rwa [hz,hPotential] at hEq
  exact ⟨⟨K,β,hK,hβ,hHeat⟩,hBint,hBsum,hTest,
    hasWeakNegativeLaplacian4_of_marked_limit_tests u f.asLp (d.correction 0) h (Lp.memLp h) b μ hBint hBsum hTest⟩

end RareRayleighScales
end FixedMass
