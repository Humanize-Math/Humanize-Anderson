import FixedMass.RareMarkedSelectedAnalysis
import FixedMass.RareRayleighScaleSuffix

/-! Every base scale of the selected history has the same marked
equation, with the series starting at that base scale. -/

open Filter Function MeasureTheory Metric PAM4D Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass
namespace RareRayleighScales

local instance rareMarkedSelectedSuffixUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 6200000 in
set_option maxRecDepth 3500 in
theorem marked_weak_equation_on_every_suffix (d : RareRayleighScales)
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
    (∀ b j n x, (U b n).value (ω n,x) ≤ (U (b+j) n).value (ω n,x)) →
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
    ∀ b : ℕ, ∃ Z : ℕ → Set (Coordinates 4), (∀ i, IsClosed (Z i)) ∧ ∀ f : RareWeakPDETest,
      let u := R b f.asLp
      let added (i : ℕ) := rareAddedPotential (Z i) (ηstep (b+i)) B
      (∃ K β : ℝ, 0 ≤ K ∧ 0 < β ∧ ∀ t > 0, ‖rareEuclideanHeatAtTime t u-u‖ ≤ K*t^β) ∧
      (∀ i, Integrable (fun x => added i x*u x)) ∧ Summable (fun i => ∫ x,‖added i x*u x‖) ∧
      (∀ k : RareWeakPDETest,
        ⟪k.negativeLaplacianAsLp,u⟫_ℝ + ⟪k.asLp,d.correction b u⟫_ℝ - (∫ x,h x*k.value x*u x) +
          (∑'i, μ*(∫ x,k.value x*added i x*u x)) = ⟪k.asLp,f.asLp⟫_ℝ) ∧
      hasWeakNegativeLaplacian4 u (fun x => f.asLp x-(d.correction b u) x+h x*u x-μ*rareSummedAddedPotential added x*u x) := by
  intro r l hl W V I J Tₙ E last cand energy centers hGap hOrder hR hR₂ hGrid hWindow hGram
    hRad hWidth hStep hCover hNoHole hCenters hApprox b
  let d' := d.suffix b
  let P' := P*q^b
  let Q' := Q*q^b
  have hP' : 0 < P' := mul_pos hP (pow_pos hq _)
  have hQ' : 0 ≤ Q' := mul_nonneg hQ (pow_nonneg hq.le _)
  have hL' (j : ℕ) : P'*q^j ≤ d'.η j := by
    simpa only [P',d',suffix,pow_add,mul_assoc] using hLower (b+j)
  have hU' (j : ℕ) : d'.η j ≤ Q'*q^j := by
    simpa only [Q',d',suffix,pow_add,mul_assoc] using hUpper (b+j)
  have hLs' (j : ℕ) : P'*q^j ≤ ηstep (b+j) := by
    simpa only [P',pow_add,mul_assoc] using hLowerStep (b+j)
  have hUs' (j : ℕ) : ηstep (b+j) ≤ Q'*q^j := by
    simpa only [Q',pow_add,mul_assoc] using hUpperStep (b+j)
  have hStep' (i : ℕ) := hStep (b+i)
  refine d'.marked_weak_equation_of_selected_windows (Ω := Ω) (Ω₀ := Ω₀) (μ := μ) (Ncover := Ncover)
    hm hδ hα hα' hC hB (fun j => U (b+j)) ω
    (fun j => R (b+j)) (fun j => R₂ (b+j)) (fun j => N (b+j)) (fun j => hN (b+j))
    (fun i => n₀ (b+i)) (fun i => U₀ (b+i)) (fun i => Qstep (b+i)) (fun i => sample (b+i))
    (fun i => ρstep (b+i)) (fun i => ηstep (b+i)) (fun i => hρstep (b+i)) (fun i => hηstep (b+i))
    (fun i => hStepLim (b+i)) hP' hQ' hq hq₁ hG hL' hU' hLs' hUs' (fun j => hMono (b+j))
    (fun j => hRatio (b+j)) (fun j => hEarlier (b+j)) h (fun j => hGap (b+j)) (hOrder b)
    (fun j => hR (b+j)) (fun j => hR₂ (b+j)) (fun j => hGrid (b+j)) (fun j => hWindow (b+j)) ?_
    (fun i => hRad (b+i)) (fun i => hWidth (b+i)) (fun i => hStep' i)
    (fun i => hCover (b+i)) (fun i => hNoHole (b+i)) (fun i => hCenters (b+i)) ?_
  · intro v t
    change Tendsto (fun p => ⟪v,d'.centeredMarkedGram hm hα (fun j n => W (b+j) n) p t⟫_ℝ)
      rareIteratedLimit (𝓝 (μ*⟪v,t⟫_ℝ))
    have hGramEq (p : ℕ × ℕ) :
        d'.centeredMarkedGram hm hα (fun j n => W (b+j) n) p =
          d.centeredMarkedGram hm hα W (b+p.1,p.2) := by
      unfold centeredMarkedGram
      rfl
    simp only [hGramEq]
    exact (hGram v t).comp (tendsto_rareIteratedLimit_suffix b)
  · intro k
    obtain ⟨Cweighted,p,hCweighted,hApprox'⟩ := hApprox k
    let C' := Cweighted*((b:ℝ)+1)^p
    have hC' : 0 ≤ C' := by dsimp only [C']; positivity
    refine ⟨C',p,hC',fun j w v M H hv hc heq hM hB hLim => ?_⟩
    have h0 := hApprox' (b+j) w v M H hv hc heq hM hB hLim
    have hPow : ((b+j:ℕ):ℝ)+1 ≤ ((b:ℝ)+1)*((j:ℝ)+1) := by
      push_cast
      nlinarith only [mul_nonneg (Nat.cast_nonneg b : 0 ≤ (b:ℝ)) (Nat.cast_nonneg j : 0 ≤ (j:ℝ))]
    refine h0.trans ?_
    change Cweighted*(d.η (b+j))^2*(((b+j:ℕ):ℝ)+1)^p*M ≤ C'*(d.η (b+j))^2*((j:ℝ)+1)^p*M
    calc
      _ ≤ Cweighted*(d.η (b+j))^2*(((b:ℝ)+1)*((j:ℝ)+1))^p*M := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hPow p) (by positivity)) hM
      _ = _ := by dsimp only [C']; rw [mul_pow]; ring

end RareRayleighScales
end FixedMass
