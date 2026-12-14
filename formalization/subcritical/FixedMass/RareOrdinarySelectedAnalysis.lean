import FixedMass.RareRayleighOrdinaryHeatRate
import FixedMass.RareRayleighProfileWeakEquation
import FixedMass.RareOrdinaryAddedTestLimit

/-! The selected ordinary sequence gives the physical heat rate and weak
equation. The weighted profile estimate is applied to the strong limit
of the very same selected smoothed operators. -/

open Filter Function MeasureTheory Metric PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass
namespace RareRayleighScales

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

private theorem rareOrdinary_scaledPotential_eq_at_time (d : RareRayleighScales)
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
theorem ordinary_tested_equation_of_selected_windows (d : RareRayleighScales)
    {Ω : Type} [MeasurableSpace Ω] {Ω₀ : Type*} [MeasurableSpace Ω₀] {m δ α C : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : α < 1) (hC : 0 ≤ C)
    (U : ℕ → ℕ → ScreeningPotentialSection Ω) (ω : ℕ → Ω)
    (R R₂ : ℕ → EuclideanRealL2 →L[ℝ] EuclideanRealL2)
    (N : ℕ → ℕ → ℕ) (hN : ∀ j n, 0 < N j n)
    (n₀ : ℕ → ℕ → ℕ) (U₀ : ℕ → ℕ → ScreeningPotentialSection Ω₀)
    (Qstep : ∀ i n, Fin (n₀ i n+1) → ScreeningRadius)
    (sample : ∀ i n, Ω₀ × (Fin (n₀ i n+1) → UnitTorusCandidate))
    (ρstep : ℕ → ℕ → ℝ) (ηstep : ℕ → ℝ) (hρstep : ∀ i n, 0 < ρstep i n)
    (hηstep : ∀ i, 0 < ηstep i) (hStepLim : ∀ i, Tendsto (ρstep i) atTop (𝓝 (ηstep i)))
    {P Q q G : ℝ} (hP : 0 < P) (hQ : 0 ≤ Q) (hq : 0 < q) (hq₁ : q < 1) (hG : 1 ≤ G)
    (hLower : ∀ j, P*q^j ≤ d.η j) (hUpper : ∀ j, d.η j ≤ Q*q^j)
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
    (∀ j n, physicalScreeningGapAt m hm (hl j n) δ (W j n)) →
    (∀ j n x, (U 0 n).value (ω n,x) ≤ (U j n).value (ω n,x)) →
    (∀ j f g, Tendsto (fun n ↦ ⟪f,I j n g⟫_ℝ) atTop (𝓝 ⟪f,R j g⟫_ℝ)) →
    (∀ j f g, Tendsto (fun n ↦ ⟪f,(I j n*I j n) g⟫_ℝ) atTop (𝓝 ⟪f,R₂ j g⟫_ℝ)) →
    (∀ j n, 1/(N j n:ℝ) ≤ l j n) →
    (∀ j M, 1 ≤ M → ∀ᶠ n in atTop,
      (∑ i ∈ physicalRoughWindowCells (N j n) 0 (r n) (l j n) M,
        (physicalRoughKernelSupremum (mul_pos hα (sq_pos_of_pos (hl j n))) (l j n)
          (V j n) (unitCoarseGridCentre (N j n) i))^2) ≤ C*(physicalRoughPolyLog (d.η j) M)^4) →
    (∀ i n, (Qstep i n (Fin.last (n₀ i n))).radius = r n*ρstep i n) →
    (∀ i, ∀ᶠ n in atTop, W (i+1) n-W i n =
      (physicalScreeningLastJumpSection m hm (U₀ i n) (Qstep i n)).operator (sample i n)) →
    (∀ i M : ℕ, ∀ᶠ n in atTop, ∀ x ∈ closedBall (0:UnitTorus) ((M:ℝ)*r n), J i n x = 0) →
    (∀ k : RareWeakPDETest, ∃ (Cweighted : ℝ) (p : ℕ), 0 ≤ Cweighted ∧
      ∀ (j : ℕ) (w : EuclideanRealL2) (v : Coordinates 4 → ℝ) (M : ℝ) (H : EuclideanRealL2),
      Continuous v → HasCompactSupport v → ⇑w =ᵐ[volume] v → 0 ≤ M →
      (∀ x, (1+‖x‖)^12*‖v x‖ ≤ M) →
      Tendsto (fun n ↦ Tₙ j n k.asLp) atTop (𝓝 H) →
      ‖⟪H,w⟫_ℝ-(∫ x,h x*(E j k.asLp x*E j w x))‖ ≤
        Cweighted*(d.η j)^2*((j:ℝ)+1)^p*M) →
    (∀ f : RareWeakPDETest, ∃ K β : ℝ, 0 ≤ K ∧ 0 < β ∧
      ∀ t : ℝ, 0<t → t≤1 → ‖rareEuclideanHeatAtTime t (R 0 f.asLp)-R 0 f.asLp‖ ≤ K*t^β) ∧
    ∀ f k : RareWeakPDETest,
      ⟪k.negativeLaplacianAsLp,R 0 f.asLp⟫_ℝ+⟪k.asLp,d.correction 0 (R 0 f.asLp)⟫_ℝ -
        (∫ x,h x*(k.value x*R 0 f.asLp x)) = ⟪k.asLp,f.asLp⟫_ℝ := by
  intro r l hl W V I J Tₙ E hGap hOrder hR hR₂ hGrid hWindow hRad hStep hZero hApprox
  have hHeat (f : RareWeakPDETest) := d.exists_centeredInverse_heat_rate_from_ordinary_empty_windows
    hm hδ hα hα' hC U ω R R₂ N hN n₀ U₀ Qstep sample ρstep ηstep hρstep hηstep hStepLim
    hP hQ hq hq₁ hG hLower hUpper hMono hRatio hEarlier f hGap hOrder hR hR₂ hGrid hWindow hRad hStep hZero
  refine ⟨fun f ↦ ?_,?_⟩
  · obtain ⟨B,a,hB,ha,hR⟩ := (hHeat f).2
    exact ⟨B,a,hB,ha,fun t ht _ ↦ hR t ht⟩
  obtain ⟨T,S,D,γ,hD,hγ,hT,_,hApply,hRaw,hDecay,hPoly⟩ := d.exists_selected_rareRoughProfile_family
    hm hδ hα hC U ω R R₂ N hN hGap hR hR₂ hGrid hWindow
  have hStrong (j : ℕ) (k : RareWeakPDETest) : Tendsto (fun n ↦ Tₙ j n k.asLp) atTop (𝓝 (S j k.asLp)) := by
    refine (hRaw j (fun _ ↦ k.asLp) k.asLp tendsto_const_nhds).congr fun n ↦ ?_
    have hTime : (l j n)^2 = d.τ j n := Real.sq_sqrt (d.hτ₀ j n).le
    exact congrArg (fun A : EuclideanRealL2 →L[ℝ] EuclideanRealL2 ↦ A k.asLp)
      (d.rareOrdinary_scaledPotential_eq_at_time hm hα.le j n (pow_pos (hl j n) 2) hTime (W j n))
  intro f k
  obtain ⟨hAdded,B,a,hB,ha,hRate⟩ := hHeat f
  obtain ⟨Cweighted,p,hCweighted,hApprox'⟩ := hApprox k
  let Add (s : ℕ × ℕ) := @rareCenteredRealize (d.L s.2) (d.hL₀ s.2)
    (((d.baseline s.2:ℝ):ℂ) • @rareTransportOperator (d.L s.2) (d.hL₀ s.2) (W s.1 s.2-W 0 s.2))
    (I 0 s.2 f.asLp)
  have hAdded' (j : ℕ) : Tendsto (fun n ↦ Add (j,n)) atTop (𝓝 0) := by
    simpa only [Add,I,W,RareRayleighScales.baseline,Complex.ofReal_inv] using hAdded j
  have hAddedTest := d.tendsto_centeredOrdinary_added_test_zero hm hδ hα U ω k.asLp Add hGap hAdded'
  have hRj (j : ℕ) : 1 ≤ ((j:ℝ)+1)^2+d.η j := by
    have hu : 1 ≤ (j:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg j)
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hu 2
    nlinarith only [hh,d.hη₀ j]
  have hEq := d.tested_weak_equation_on_selected_profile hm hδ hα hα' hC U ω R R₂ N hN hP hQ hq hq₁
    hLower hUpper ha hB hCweighted p 0 f k h 0 T S hT hApply hD hγ hDecay
    (fun j ↦ hPoly j _ (hRj j)) hGap hR hR₂ hGrid hWindow (fun j ↦ hStrong j k) hRate
    (fun j w v M hv hSupp hEq hM hB ↦ hApprox' j w v M (S j k.asLp) hv hSupp hEq hM hB (hStrong j k))
    hAddedTest
  simpa only [add_zero] using hEq

end RareRayleighScales
end FixedMass
