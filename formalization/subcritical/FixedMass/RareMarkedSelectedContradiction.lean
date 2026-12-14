import FixedMass.RareMarkedSelectedSuffix
import FixedMass.RareMarkedSuffixForm
import FixedMass.PhysicalJumpFromGap

/-! The selected marked weak equations and a normalized pre-modification
test contradict the assumed activation failure in the high-zoom regime. -/

open Filter Function MeasureTheory Metric PAM4D Set TopologicalSpace
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass
namespace RareRayleighScales

local instance rareMarkedSelectedContradictionUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 6200000 in
set_option maxRecDepth 3500 in
theorem highZoom_rayleigh_contradiction_on_marked_selected_history (d : RareRayleighScales)
    (hTalenti : TalentiSharpSobolev4) {κ Jstar : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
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
    (hEarlier : ∀ j, d.η j ≤ G*d.η (j+1)) (h : EuclideanRealL2)
    (hSmall : Real.sqrt (∫ x,(h x)^2) ≤ (1-κ)*Real.sqrt sobolevSq)
    (hμ : 0 < μ) (hμJ : μ ≤ Jstar) (hBudget : 6*δ*Jstar < κ)
    (domain : ℕ → Set UnitTorus) (z : ℕ → UnitTorusH1Ambient)
    (hz : ∀ n, z n ∈ unitTorusH10 (domain n))
    (y : ℕ → EuclideanRealL2) (e : EuclideanRealL2)
    (hyCenter : ∀ n, @centeredTorusL2Embedding (d.L n) (d.hL₀ n)
      (@rareCenteredTorusRestriction (d.L n) (d.hL₀ n) (y n)) = y n)
    (hyChart : ∀ n, @rareTorusRescaling (d.L n) (d.hL₀ n) (z n).1 = d.restriction n (y n))
    (hy : ∀ n, ‖y n‖ = 1)
    (hWeak : ∀ v, Tendsto (fun n => ⟪v,y n⟫_ℝ) atTop (𝓝 ⟪v,e⟫_ℝ))
    (hTight : ∀ ε > 0, ∃ M : ℝ, ∀ᶠ n in atTop,
      (∫ x in (closedBall 0 M)ᶜ, (y n x)^2) < ε^2) :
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
    (∀ n, d.baseline n*graphScreenedEnergy m (d.baseline n) hm (d.baseline_pos n) (W 0 n) (z n) ≤ 6*δ) →
    False := by
  intro r l hl W V I J Tₙ E last cand energy centers hGap hOrder hR hR₂ hGrid hWindow hGram
    hRad hWidth hStep hCover hNoHole hCenters hApprox hSmallEnergy
  have hSuffix := d.marked_weak_equation_on_every_suffix hm hδ hα hα' hC hB U ω R R₂ N hN
    n₀ U₀ Qstep sample ρstep ηstep hρstep hηstep hStepLim hP hQ hq hq₁ hG hLower hUpper hLowerStep hUpperStep
    hMono hRatio hEarlier h hGap hOrder hR hR₂ hGrid hWindow hGram hRad hWidth hStep hCover hNoHole hCenters hApprox
  obtain ⟨hForm,hCForm⟩ := d.highZoom_form_bounds_of_marked_suffix_equations hTalenti hκ hκ₁ hμ
    h (Lp.memLp h) hSmall R ηstep (fun j => by
      obtain ⟨Z,_,hZ⟩ := hSuffix j
      refine ⟨Z,fun f => ?_⟩
      obtain ⟨hHeat,hInt,hSum,hEq,_⟩ := hZ f
      exact ⟨hHeat,hInt,hSum,hEq⟩)
  let A (j n : ℕ) := W j n-W 0 n
  have hSymm (j n : ℕ) (x y : UnitTorusL2) : ⟪W j n x,y⟫_ℂ = ⟪x,W j n y⟫_ℂ :=
    (U j n).operator_inner_symmetric (ω n) x y
  have hGap' (j n : ℕ) (v : UnitTorusDomain) : (δ/d.τ j n)*‖(v : UnitTorusL2)‖^2 ≤
      (⟪(v : UnitTorusL2),screenedOperator m (d.τ j n) hm (d.hτ₀ j n) (W j n) v⟫_ℂ).re := by
    simpa only [hl,physicalScreeningGapAt,Real.sq_sqrt (d.hτ₀ j n).le] using hGap j n v
  have hEnergy (j : ℕ) : ∀ᶠ n in atTop, (∀ x, 0 ≤ (⟪x,A j n x⟫_ℂ).re) ∧
      d.baseline n*graphScreenedEnergy m (d.baseline n) hm (d.baseline_pos n) (W j n-A j n) (z n) ≤ 6*δ := by
    refine .of_forall fun n => ⟨?_,?_⟩
    · intro x
      let S := (U j n).subtractScaled (U 0 n) 1
      have hA : S.operator (ω n) = A j n := by
        dsimp only [S,A,W]
        rw [ScreeningPotentialSection.subtractScaled_operator]
        simp only [one_smul]
      rw [← hA]
      exact S.operator_inner_nonneg (ω n) x fun y => by
        change 0 ≤ (U j n).value (ω n,y)-1*(U 0 n).value (ω n,y)
        rw [one_mul,sub_nonneg]
        simpa only [Nat.zero_add] using hOrder 0 j n y
    · rw [show W j n-A j n = W 0 n by dsimp only [A]; abel]
      exact hSmallEnergy n
  exact d.highZoom_rayleigh_contradiction_of_marked_form_bounds hm hδ hα hα' hκ hμJ hBudget
    W A hSymm hGap' domain z hz hEnergy y e hyCenter hyChart hy hWeak hTight R hR hGram hForm hCForm

end RareRayleighScales
end FixedMass
