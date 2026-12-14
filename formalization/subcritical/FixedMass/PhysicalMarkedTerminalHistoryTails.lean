import FixedMass.PhysicalContinuationGeometricPrefixBounds

/-! A completed terminal history provides the ordinary rough tail
throughout the complete threshold interval on every physical stage. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Classical

noncomputable section
namespace FixedMass

local instance physicalMarkedTerminalTailsUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
theorem physicalContinuationData_geometric_terminal_prefix_bounds
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {L m r₀ α B ε a S : ℝ} (hL : 0 ≤ L) (hm : 0 < m) (hr₀ : 0 < r₀) (hα : 0 < α) (hB : 0 ≤ B)
    (ha : 1 < a) (strength C : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius) (fallback : ScreeningRadius)
    (hn : (n:ℝ)*Real.log a ≤ S) (hn' : S ≤ ((n+1:ℕ):ℝ)*Real.log a)
    (meanConstant tailConstant zMin zMax weakLower weakRate : ℝ) (rareRate : ℕ → ℝ)
    (momentBefore momentJump : ℕ → ℝ → Prop)
    {z₀ z₁ c rate : ℝ} (hz₀ : z₀ ∈ Icc zMin zMax) (hzLower : weakLower ≤ z₀) (hz₁ : z₁ ≤ zMax)
    (hc : c ≤ tailConstant) (hc' : c ≤ weakRate) (hRate : ∀ j < n, rate ≤ rareRate j) :
    let ξ := φ.sample W ε
    let hξ := φ.measurable_sample W ε
    let U := clampedScreeningInitial hB strength ε C ξ hξ
    let f := (unitTorusConstantDomain : UnitTorusL2)
    let s := physicalTerminalShootingClock a S
    let t (j : ℕ) := (j:ℝ)*Real.log a
    let Q := physicalScreeningPrefixes q fallback
    let d := physicalContinuationData P L m hm hr₀ hα hB strength ε ξ hξ q s f
      meanConstant tailConstant zMin zMax weakLower weakRate rareRate momentBefore momentJump C
    let β (j : ℕ) := if j=n then S else t (j+1)
    d.History n → d.MeanPrefix n 1 → (∀ v ∈ Icc (0:ℝ) 1, d.weakBefore n v) →
    (∀ j ≤ n, ∀ v ∈ Icc (t j) (β j),
      |physicalNormalizedMean P L m hm r₀ hB strength ε ξ hξ (Q j) f (C,v)| ≤ meanConstant*(coupling strength ε)^2) ∧
    (∀ j ≤ n, ∀ v ∈ Icc (t j) (β j), ∀ z ∈ Icc z₀ z₁,
      physicalOrdinaryRoughTail P L m hm hr₀ hα U (Q j) v z ≤ Real.exp (-(c*L*z^2))) ∧
    (∀ j < n,
      (physicalScreeningProductLaw P L (Q j))
        {p | screeningEnergy m hm (Q (j+1) (Fin.last j))
          (physicalScreeningOnProduct m hm U (Q j)) p 0 < 5*(Q (j+1) (Fin.last j)).delta} ≤
        ENNReal.ofReal (Real.exp (-(rate*L)))) := by
  intro ξ hξ U f s t Q d β hHistory hMean hWeak
  have hEnd : s (n+1) = S := physicalTerminalShootingClock_eq_at_final hn'
  have hTerm : s n+(s (n+1)-s n)*(1:ℝ) = S := by rw [mul_one,add_sub_cancel,hEnd]
  have hOne : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have h (z : ℝ) (hz : z ∈ Icc zMin zMax) (hz' : weakLower ≤ z) :=
    physicalContinuationData_geometric_prefix_bounds P φ W hL hm hr₀ hα hB ha strength C q fallback hn hn'
      meanConstant tailConstant zMin zMax weakLower weakRate rareRate momentBefore momentJump
      (le_refl n) hOne hz hz' hc hc' hRate hHistory hMean hWeak
  have h₀ := h z₀ hz₀ hzLower
  refine ⟨?_,?_,h₀.2⟩
  · intro j hj v hv
    have hv' : v ∈ Icc (t j) (if j=n then s n+(s (n+1)-s n)*(1:ℝ) else t (j+1)) := by rwa [hTerm]
    exact (h₀.1 j hj v hv').2
  · intro j hj v hv z hz
    have hv' : v ∈ Icc (t j) (if j=n then s n+(s (n+1)-s n)*(1:ℝ) else t (j+1)) := by rwa [hTerm]
    exact ((h z ⟨hz₀.1.trans hz.1,hz.2.trans hz₁⟩ (hzLower.trans hz.1)).1 j hj v hv').1

end FixedMass
