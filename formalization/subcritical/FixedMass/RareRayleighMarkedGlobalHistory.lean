import FixedMass.RareRayleighMarkedHistory
import FixedMass.RareMarkedGlobalCenters
import FixedMass.RareMarkedLimitCellCover

/-! The tested marked limits use a single global center set per scale,
for all compact smooth probes and all screened sources. -/

open Filter Function MeasureTheory Metric PAM4D Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass
namespace RareRayleighScales

local instance rareRayleighMarkedGlobalHistoryUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 6200000 in
set_option maxRecDepth 3500 in
theorem exists_global_centered_marked_laterAddition_limits (d : RareRayleighScales)
    {Ω : Type} {Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀] {m δ α B μ : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : α < 1) (hB : 0 < B)
    (U : ℕ → ℕ → ScreeningPotentialSection Ω) (ω : ℕ → Ω)
    {Ncover : ℕ} (count : ℕ → ℕ → ℕ) (U₀ : ℕ → ℕ → ScreeningPotentialSection Ω₀)
    (Qstep : ∀ i n, Fin (count i n+1) → ScreeningRadius)
    (sample : ∀ i n, Ω₀ × (Fin (count i n+1) → UnitTorusCandidate))
    {P Q q G : ℝ} (hP : 0 < P) (hQ : 0 ≤ Q) (hq : 0 < q) (hq₁ : q < 1) (hG : 1 ≤ G)
    (hUpper : ∀ j, d.η j ≤ Q*q^j)
    (ρstep : ℕ → ℕ → ℝ) (ηstep : ℕ → ℝ) (hρstep : ∀ i n, 0 < ρstep i n)
    (hηstep : ∀ i, 0 < ηstep i) (hStepLim : ∀ i, Tendsto (ρstep i) atTop (𝓝 (ηstep i)))
    (hLowerStep : ∀ i, P*q^i ≤ ηstep i) (hUpperStep : ∀ i, ηstep i ≤ Q*q^i)
    (hEarlier : ∀ j, d.η j ≤ G*d.η (j+1)) :
    let r (n : ℕ) := (d.L n)⁻¹
    let A (j n : ℕ) := (U j n).operator (ω n)
    let W := d.centeredMarkedResponse hm hα A
    let V (i n : ℕ) (x : UnitTorus) := physicalScreeningLastJump m hm (U₀ i n) (Qstep i n) (sample i n) x
    let last (i n : ℕ) := Qstep i n (Fin.last (count i n))
    let w (i n : ℕ) := (screeningLastView (sample i n)).2
    let energy (i n : ℕ) := screeningEnergy m hm (last i n)
      (physicalScreeningOnProduct m hm (U₀ i n) (Qstep i n ∘ Fin.castSucc))
      (screeningLastView (sample i n)).1
    let centers (i n : ℕ) :=
      rareLiftedActiveCenters (last i n).delta (fun z => ((w i n).2 z).1) (fun z => ((w i n).2 z).2)
        (energy i n) (fun z => rareCandidateLift (r n) (((w i n).2 z).1))
    (∀ j n, physicalScreeningGapAt m hm (Real.sqrt_pos.mpr (d.hτ₀ j n)) δ (A j n)) →
    (∀ j n x, (U 0 n).value (ω n,x) ≤ (U j n).value (ω n,x)) →
    (∀ v t : EuclideanRealL2, Tendsto (fun p => ⟪v,d.centeredMarkedGram hm hα A p t⟫_ℝ)
      rareIteratedLimit (𝓝 (μ*⟪v,t⟫_ℝ))) →
    (∀ i n, (last i n).radius = r n*ρstep i n) →
    (∀ i n, (last i n).width = B*(last i n).radius) →
    (∀ i, ∀ᶠ n in atTop, A (i+1) n-A i n =
      (physicalScreeningLastJumpSection m hm (U₀ i n) (Qstep i n)).operator (sample i n)) →
    (∀ i M', 0 ≤ M' → ∀ᶠ n in atTop, ∃ E : Finset UnitTorus, E.card ≤ Ncover ∧
      ∀ x ∈ closedBall (0:UnitTorus) ((d.L n)⁻¹*M'), V i n x ≠ 0 →
        ∃ z ∈ E, x ∈ closedBall z ((last i n).radius/2)) →
    (∀ i (R : ℕ), ∀ᶠ n in atTop, w i n ∉ hasLocalUncoveredCandidatePoint (last i n) (0 : UnitTorus) (r n*(R:ℝ))) →
    (∀ i (M : ℕ), (∀ᶠ n in atTop, centers i n ∩ closedBall 0 (M : ℝ) = ∅) ∨
      (∃ (C : ℕ → NonemptyCompacts (Coordinates 4)) (S : NonemptyCompacts (Coordinates 4)),
        (∀ᶠ n in atTop, (C n : Set (Coordinates 4)) = centers i n ∩ closedBall 0 (M : ℝ)) ∧
        Tendsto (fun n => hausdorffDist (C n : Set (Coordinates 4)) S) atTop (𝓝 0))) →
    ∃ Z : ℕ → Set (Coordinates 4), (∀ i, IsClosed (Z i)) ∧
      (∃ c : ℕ → Fin Ncover → Coordinates 4, ∀ i x, rareAddedPotential (Z i) (ηstep i) B x ≠ 0 →
        ∃ j, x ∈ closedBall (c i j) ((4+2*B)*ηstep i)) ∧
      ∀ (f k : RareWeakPDETest) (u : EuclideanRealL2),
      let y (n : ℕ) := d.centeredInverse hm A 0 n f.asLp
      let a (i : ℕ) := μ*(∫ x,rareAddedPotential (Z i) (ηstep i) B x*(k.asLp x*u x))
      (∀ v : EuclideanRealL2, Tendsto (fun n => ⟪v,y n⟫_ℝ) atTop (𝓝 ⟪v,u⟫_ℝ)) →
      Summable a ∧ Tendsto (fun p : ℕ × ℕ => ⟪W p k.asLp,
        @rareCenteredRealize (d.L p.2) (d.hL₀ p.2)
          (((d.baseline p.2:ℝ):ℂ) • @rareTransportOperator (d.L p.2) (d.hL₀ p.2)
            (A p.1 p.2-A 0 p.2)) (y p.2)⟫_ℝ) rareIteratedLimit (𝓝 (∑'i,a i)) := by
  intro r A W V last w energy centers hGap hOrder hGram hRadius hWidth hStep hCover hNoHole hSelected
  choose K Z hClosed hZ hAgree hLim using fun i => exists_global_marked_centers_of_selected_windows (centers i)
    (hSelected i)
  have hr (n : ℕ) : 0 < r n := inv_pos.mpr (d.hL₀ n).out
  have hCov (i : ℕ) := exists_global_cell_cover_for_selected_added_potential hm hB (hηstep i)
    r (ρstep i) hr (hρstep i) (tendsto_inv_atTop_zero.comp d.hL) (hStepLim i) (count i) (U₀ i)
    (Qstep i) (sample i) (hRadius i) (hWidth i) (K i) (Z i) (hZ i) (hAgree i)
    (hCover i) (hNoHole i) (hLim i)
  choose c hc using hCov
  refine ⟨Z,hZ,⟨c,hc⟩,?_⟩
  intro f k u y a hWeak
  obtain ⟨χ,R,hχ,hχc,hχ₀,hχ₁,hχR,hk⟩ := exists_rareWeakPDETest_cutoff k
  choose M hM using fun i => exists_nat_gt ((R:ℝ)+2*B*ηstep i)
  obtain ⟨hSum,hTest⟩ := d.tendsto_centered_marked_laterAddition_of_selected_history
    hm hδ hα hα' hB U ω count U₀ Qstep sample hP hQ hq hq₁ hG hUpper
    ρstep ηstep hρstep hηstep hStepLim hLowerStep hUpperStep hEarlier f k u
    hχ hχc hχ₀ hχ₁ hχR hk (fun i => M i) hM (fun i => K i (M i))
    hGap hOrder hWeak hGram hRadius hWidth hStep hCover (fun i => hNoHole i R) (fun i => hLim i (M i))
  have hK : ∀ᵐ x ∂(volume : Measure (Coordinates 4)),
      x ∉ closedBall (0 : Coordinates 4) (R:ℝ) → k.asLp x = 0 := hk.mono fun x hx hOut => by
    have hχx : χ x = 0 := by
      by_contra hn
      exact hOut (hχR x hn)
    exact hx (by rw [hχx]; norm_num)
  have hLocal (i : ℕ) : μ*(∫ x,rareAddedPotential (K i (M i)) (ηstep i) B x*(k.asLp x*u x)) = a i := by
    change μ*(∫ x,rareAddedPotential (K i (M i)) (ηstep i) B x*(k.asLp x*u x)) =
      μ*(∫ x,rareAddedPotential (Z i) (ηstep i) B x*(k.asLp x*u x))
    exact congrArg (μ * ·) (rareAddedPotential_test_integral_eq_of_local_centers (hClosed i (M i))
      (hZ i) (hM i) (hAgree i (M i)).symm k.asLp u hK)
  simpa only [hLocal] using And.intro hSum hTest

end RareRayleighScales
end FixedMass
