import FixedMass.RareOrdinaryBoundedContradiction
import FixedMass.RareOrdinaryBoundedClippedProfile
import FixedMass.PhysicalOrdinaryBoundedWindows
import FixedMass.RareOrdinaryPointLimit

/-! The selected bounded-zoom sequence uses the original clipped
potential and the same realized additions on each fixed observation
window. -/

open Filter Function MeasureTheory Metric PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 4400000 in
set_option maxRecDepth 3500 in
theorem exists_physicalOrdinary_boundedZoom_selected_contradiction
    {m δ α M : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hM : 0 ≤ M) :
    ∃ B > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (φ : UnitTorusMollifier) (WN : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      (L : ℕ → ℝ) (hL₀ : ∀ n, Fact (0 < L n)) (hL : Tendsto L atTop atTop)
      (ε C₀ : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
      {s Bclamp strength : ℝ} (hs : 0 < s) (hBclamp : 0 ≤ Bclamp)
      {N : ℕ → ℕ} (q : ∀ n, Fin (N n) → ScreeningRadius) (k : ℕ → ℕ) (hk : ∀ n, k n ≤ N n)
      (p : ∀ n, Ω × (Fin (N n) → UnitTorusCandidate)) (R : EuclideanRealL2 →L[ℝ] EuclideanRealL2)
      (hTalenti : TalentiSharpSobolev4) (h : Coordinates 4 → ℝ) (hh : MemLp h 2 volume)
      {κ z c v : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hz : 0 < z) (hz₁ : z ≤ 1) (hc : 0 ≤ c) (hv : 0 ≤ v),
      let r (n : ℕ) := (L n)⁻¹
      let hr (n : ℕ) := inv_pos.mpr (hL₀ n).out
      let hτ (n : ℕ) := pow_pos (hr n) 2
      let U₀ (n : ℕ) := clampedScreeningInitial hBclamp strength (ε n) (C₀ n)
        (φ.sample WN (ε n)) (φ.measurable_sample WN (ε n))
      let U (n : ℕ) := physicalScreeningOnSchedulePrefix m hm (U₀ n) (q n) (hk n)
      let V (n : ℕ) := effectivePotential (cutoffGreen m ((r n)^2) hm (hτ n)) ((U n).operator (p n))
      let I (n : ℕ) := @rareCenteredRealize (L n) (hL₀ n)
        (@rareScaledScreenedInverse (L n) m ((r n)^2) (hL₀ n) hm (hτ n) ((U n).operator (p n)))
      Tendsto (fun n ↦ ε n/r n) atTop (𝓝 s) →
      Tendsto (fun n ↦ (r n)^2*C₀ n) atTop (𝓝 0) →
      (∃ K : ℕ, ∀ᶠ n in atTop, k n ≤ K) →
      (∀ j M' : ℕ, ∀ᶠ n in atTop, ∀ i : Fin (N n), i.val = j → i.val < k n →
        ∀ x ∈ closedBall (0:UnitTorus) ((M':ℝ)*r n),
          physicalScreeningLastJump m hm (U₀ n) (q n ∘ Fin.castLE i.isLt) (screeningPrefixView i.isLt (p n)) x = 0) →
      (∀ n, physicalScreeningGapAt m hm (hr n) δ ((U n).operator (p n))) →
      (∀ f g, Tendsto (fun n ↦ ⟪f,I n g⟫_ℝ) atTop (𝓝 ⟪f,R g⟫_ℝ)) →
      (∫ x,(h x)^2) ≤ 2*(c*z^2)*v →
      Real.sqrt (2*c*v) ≤ min M ((1-κ)*Real.sqrt sobolevSq) → B*Real.sqrt (2*c*v) < 1 →
      (∀ M' (e : ℝ), 0<e → ∀ᶠ n in atTop, ∀ x ∈ closedBall (0:Coordinates 4) M',
        |rareOriginNoiseValue φ WN strength (ε n) (r n) x (p n).1-h x| < e) →
      ∀ (x y : ℕ → UnitTorus) (x₀ y₀ : Coordinates 4) (zₙ eₙ : ℕ → ℝ),
      Tendsto (fun n ↦ rareCandidateLift (r n) (x n)) atTop (𝓝 x₀) →
      Tendsto (fun n ↦ rareCandidateLift (r n) (y n)) atTop (𝓝 y₀) →
      Tendsto zₙ atTop (𝓝 z) → Tendsto eₙ atTop (𝓝 0) →
      (∀ᶠ n in atTop, (1-eₙ n)*zₙ n ≤
        physicalRoughKernelEnvelope (mul_pos hα (sq_pos_of_pos (hr n))) (r n) (V n) (x n) (y n)) → False := by
  obtain ⟨B,hB,hMain⟩ := exists_rareOrdinary_boundedZoom_contradiction_of_local_multiplier hm hδ hα hM
  refine ⟨B,hB,?_⟩
  intro Ω _ P φ WN L hL₀ hL ε C₀ hε s Bclamp strength hs hBclamp N q k hk p R hTalenti h hh κ z c v
    hκ hκ₁ hz hz₁ hc hv r hr hτ U₀ U V I hRatio hC hBound hZero hGap hR hCost hSob hBudget hRaw x y x₀ y₀ zₙ eₙ
    hx hy hzₙ he hObs
  obtain ⟨H,hMem,hD,hNorm,hClip⟩ := rareOriginBoundedZoom_clipped_profile φ WN ε r C₀ hε hr
    hs hBclamp hRatio hC (fun n ↦ (p n).1) h hh hRaw
  have hEq := eventually_physicalOrdinarySchedule_chart_eq_initial_of_zero_steps hm U₀ q k hk r hr p hBound hZero
  let U' (n : ℕ) : ScreeningPotentialSection Unit := (U n).reindex (fun _ ↦ p n) measurable_const
  have hLoc (M' e : ℝ) (he : 0<e) : ∀ᶠ n in atTop, ∀ w ∈ closedBall (0:Coordinates 4) M',
      |(r n)^2*(U' n).value ((),torusProjection4 1 (r n • w))-H w| < e := by
    filter_upwards [hEq M',hClip M' e he] with n hn hc' w hw
    change |(r n)^2*(U n).value (p n,torusProjection4 1 (r n • w))-H w| < e
    rw [hn w hw]
    exact hc' w hw
  refine hMain L hL₀ hL U' (fun _ ↦ ()) hGap R hR hTalenti H hMem hκ hκ₁ hz hz₁ hc hv hD
    (hNorm.trans hCost) hSob hBudget hLoc
    (fun n ↦ rareCandidateLift (r n) (x n)) (fun n ↦ rareCandidateLift (r n) (y n)) x₀ y₀ zₙ eₙ hx hy hzₙ he ?_
  filter_upwards [hObs] with n hn
  have hx' : rareRoughCellProjection (r n) 0 (rareCandidateLift (r n) (x n)) = x n := by
    simpa only [sub_zero] using rareRoughCellProjection_lift (hr n) 0 (x n)
  have hy' : rareRoughCellProjection (r n) 0 (rareCandidateLift (r n) (y n)) = y n := by
    simpa only [sub_zero] using rareRoughCellProjection_lift (hr n) 0 (y n)
  rw [hx',hy']
  exact hn

end FixedMass
