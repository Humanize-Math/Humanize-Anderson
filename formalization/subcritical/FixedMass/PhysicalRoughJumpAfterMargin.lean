import FixedMass.PhysicalRoughJumpStrictRate
import FixedMass.PhysicalJumpRoughMargin

/-! The retained ordinary estimate with margin extends to every
partial insertion at that same scale. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem physicalOrdinaryRoughTail_antitone
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (L m : ℝ) (hm : 0 < m)
    {r₀ : ℝ} (hr₀ : 0 < r₀) {α : ℝ} (hα : 0 < α)
    (U : ScreeningPotentialSection Ω) {n : ℕ} (q : Fin n → ScreeningRadius) (v : ℝ) :
    Antitone (physicalOrdinaryRoughTail P L m hm hr₀ hα U q v) := by
  intro z w hzw
  letI : IsProbabilityMeasure (physicalScreeningProductLaw P L q) :=
    physicalScreeningProductLaw_isProbabilityMeasure P L q
  unfold physicalOrdinaryRoughTail
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
  intro p hp hGood
  exact hp fun x hx y ↦ (hGood x hx y).trans hzw

set_option maxHeartbeats 3200000 in
theorem eventually_physicalInsertedRoughTail_strict_of_pre_margin
    {m δ α B c strength before rate z₁ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α)
    (hB : 16 ≤ B) (hc : 0 < c) (hStrength : 0 < strength)
    (hRate : 0 ≤ rate) (hBefore : rate < before) (hRateRare : rate*z₁^2 < c/2) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ L : ℝ in atTop,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {Bclamp ε r₀ : ℝ} (hBclamp : 0 ≤ Bclamp) (hε : 0 < ε) (hr₀ : 0 < r₀)
      (counterterm : ℝ) (q : Fin (n+1) → ScreeningRadius) (v θ : ℝ),
      let Q := q (Fin.last n)
      let r := Q.radius
      let hr := Q.radius_pos
      let U := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let ν := physicalScreeningProductLaw P L (q ∘ Fin.castSucc)
      let U₀ := physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc)
      r ≤ 1 → 2*Real.pi*r ≤ 1 → 4*(α*r^2) ≤ 1 →
      Q.width = B*r → Q.width ≤ 8 → 0 < Q.delta → cutoffTime r₀ v = r^2 →
      ν {w | screeningEnergy m hm Q U₀ w 0 < 5*Q.delta} ≤ ENNReal.ofReal (Real.exp (-(c*L))) →
      (∀ᵐ w ∂ν, physicalScreeningGapAt m hm hr δ (U₀.operator w)) →
      0 ≤ θ →
      ∀ {z : ℝ}, z ∈ Icc (roughThreshold strength L k) z₁ →
        physicalOrdinaryRoughTail P L m hm hr₀ hα U (q ∘ Fin.castSucc) v (7*z/8) ≤
          Real.exp (-(before*L*z^2)) →
        physicalInsertedRoughTail P L m hm hα U q θ z < Real.exp (-(rate*L*z^2)) := by
  obtain ⟨A,γ,hA,hγ,hLocal⟩ := eventually_physicalInsertedRoughTail_le_of_pre hm hδ hα hB hc
  filter_upwards [hLocal,eventually_physicalRough_margin_le_sub_exp (A := A) hStrength hγ,
    eventually_physicalRough_jump_strict_of_rate_margin hStrength hRate hBefore hRateRare hk] with L hL hCut hSum
  intro Ω _ P _ n φ W Bclamp ε r₀ hBclamp hε hr₀ counterterm q v θ Q r hr U ν U₀
    hr₁ hπ hTime hWidth hSmall hΔ hv hRare hGap hθ z hz hPre
  have h := hL φ W hBclamp hε hr₀ strength counterterm q v θ z hr₁ hπ hTime hWidth hSmall hΔ
    hv hRare hGap hθ
  have hCut' : 7*z/8 ≤ z-A*Real.exp (-γ*L) := by simpa only [neg_mul] using (hCut hz.1)
  have h0 := physicalOrdinaryRoughTail_antitone P L m hm hr₀ hα U (q ∘ Fin.castSucc) v hCut'
  have h1 := add_le_add_right (h0.trans hPre) (Real.exp (-(c/2*L)))
  change physicalInsertedRoughTail P L m hm hα U q θ z ≤
    physicalOrdinaryRoughTail P L m hm hr₀ hα U (q ∘ Fin.castSucc) v (z-A*Real.exp (-γ*L)) +
      Real.exp (-(c/2*L)) at h
  exact (h.trans h1).trans_lt (hSum hz)

end FixedMass

