import FixedMass.PhysicalContinuationData
import FixedMass.PhysicalContinuationWeakTail

/-! The weak-estimate field of continuation follows from the actual
left-endpoint law and the two genuine prefix gaps. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal

noncomputable section
namespace FixedMass

set_option maxHeartbeats 2400000 in
theorem exists_physicalContinuationData_weakOnInterval_uniform
    {m δ α c zMax : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα₁ : α ≤ 1/10)
    (hc : 0 < c) (hzMax : 0 < zMax) :
    ∃ B C d : ℝ, 0 < B ∧ 0 < C ∧ 0 < d ∧
      ∀ {zMin : ℝ} (hzMin : 0 ≤ zMin) (hzOrder : zMin ≤ zMax),
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {L r₀ Bclamp ε : ℝ} (hL : 0 < L) (hr₀ : 0 < r₀) (hBclamp : 0 ≤ Bclamp) (hε : 0 < ε)
      (strength counterterm meanConstant : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius)
      (s : ℕ → ℝ) (hs : Monotone s) (f : UnitTorusL2) (rareRate : ℕ → ℝ)
      (momentBefore momentJump : ℕ → ℝ → Prop),
      let lower := max (B*zMin) (C/Real.sqrt L)
      let D := physicalContinuationData P L m hm hr₀ hα hBclamp strength ε (φ.sample W ε)
        (φ.measurable_sample W ε) q s f meanConstant c zMin zMax lower d rareRate momentBefore momentJump counterterm
      let r (i : ℕ) (u : ℝ) := r₀*Real.exp (s i+(s (i+1)-s i)*u)
      let hR (i : ℕ) (u : ℝ) : 0 < r i u := mul_pos hr₀ (Real.exp_pos _)
      (∀ i ≤ n, ∀ u ∈ Icc (0:ℝ) 1, r i u ≤ 2*r i 0 ∧ r i u ≤ 1 ∧
        2*Real.pi*r i u ≤ 1 ∧ 4*(α*(r i u)^2) ≤ 1) →
      (∀ i (hi : i ≤ n), D.History i → ∀ u ∈ Icc (0:ℝ) 1,
        let q' := q ∘ Fin.castLE hi
        let μ := physicalScreeningProductLaw P L q'
        let U := physicalScreeningOnProduct m hm (clampedScreeningInitial hBclamp strength ε counterterm
          (φ.sample W ε) (φ.measurable_sample W ε)) q'
        ∀ᵐ ω ∂μ, physicalScreeningGapAt m hm (hR i 0) δ (U.operator ω) ∧
          physicalScreeningGapAt m hm (hR i u) δ (U.operator ω)) →
      ∀ i, D.History i → D.Rough (D.tailBefore i 0) →
        ∀ u ∈ Icc (0:ℝ) 1, D.weakBefore i u := by
  obtain ⟨B,C,d,hB,hC,hd,hWeak⟩ :=
    exists_physicalContinuation_weakTail_of_left_origin hm hδ hα hα₁ hc (le_rfl : (1:ℝ) ≤ 1) hzMax
  refine ⟨B,C,d,hB,hC,hd,?_⟩
  intro zMin hzMin hzOrder Ω _ P _ φ W L r₀ Bclamp ε hL hr₀ hBclamp hε
    strength counterterm meanConstant n q s hs f rareRate momentBefore momentJump lower D r hR hGeo hGap
    i hHist hTail u hu
  by_cases hi : i ≤ n
  · let q' := q ∘ Fin.castLE hi
    let μ := physicalScreeningProductLaw P L q'
    let U₀ := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
    let U := physicalScreeningOnProduct m hm U₀ q'
    let ta := mul_pos hα (pow_pos (hR i 0) 2)
    let tb := mul_pos hα (pow_pos (hR i u) 2)
    let V (ω : Ω × (Fin i → UnitTorusCandidate)) :=
      effectivePotential (cutoffGreen m ((r i 0)^2) hm (pow_pos (hR i 0) 2)) (U.operator ω)
    let F (ω : Ω × (Fin i → UnitTorusCandidate)) :=
      effectivePotential (cutoffGreen m ((r i u)^2) hm (pow_pos (hR i u) 2)) (U.operator ω)
    have hRr : r i 0 ≤ r i u := by
      dsimp only [r]
      rw [mul_zero,add_zero]
      exact mul_le_mul_of_nonneg_left (Real.exp_monotone
        (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (hs (Nat.le_succ i))) hu.1))) hr₀.le
    have hPrev (z : ℝ) (hz : z ∈ Icc zMin zMax) :
        μ (physicalRoughKernelGood ta (r i 0) z V 0)ᶜ ≤ ENNReal.ofReal (1*Real.exp (-(c*L*z^2))) := by
      rw [one_mul,← ofReal_measureReal (μ := μ)]
      apply ENNReal.ofReal_le_ofReal
      simpa only [D,physicalContinuationData,dif_pos hi,ContinuationData.roughBound,← neg_mul,
        physicalOrdinaryRoughTail_eq_at_cutoff,r,μ,U,U₀,V,ta,q'] using hTail z hz
    obtain ⟨hComp,h₁,hπ,hαTime⟩ := hGeo i hi u hu
    have hNow := hWeak P φ W hBclamp hε strength counterterm q' hL hzMin hzOrder (hR i 0) hRr
      hComp h₁ hπ hαTime (hGap i hi hHist u hu) hPrev
    intro z hz
    have h := hNow (0:UnitTorus) z ((le_max_left _ _).trans hz) ((le_max_right _ _).trans hz)
    have hReal := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne h
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hReal
    simpa only [D,physicalContinuationData,dif_pos hi,physicalOrdinaryRoughTail_eq_at_cutoff,
      r,μ,U,U₀,F,tb,q'] using hReal
  · intro z hz
    simp only [D,physicalContinuationData,dif_neg hi]
    positivity

set_option maxHeartbeats 2400000 in
theorem exists_physicalContinuationData_weakOnInterval
    {m δ α c zMin zMax : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα₁ : α ≤ 1/10)
    (hc : 0 < c) (hzMin : 0 ≤ zMin) (hzOrder : zMin ≤ zMax) (hzMax : 0 < zMax) :
    ∃ B C d : ℝ, 0 < B ∧ 0 < C ∧ 0 < d ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {L r₀ Bclamp ε : ℝ} (hL : 0 < L) (hr₀ : 0 < r₀) (hBclamp : 0 ≤ Bclamp) (hε : 0 < ε)
      (strength counterterm meanConstant : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius)
      (s : ℕ → ℝ) (hs : Monotone s) (f : UnitTorusL2) (rareRate : ℕ → ℝ)
      (momentBefore momentJump : ℕ → ℝ → Prop),
      let lower := max (B*zMin) (C/Real.sqrt L)
      let D := physicalContinuationData P L m hm hr₀ hα hBclamp strength ε (φ.sample W ε)
        (φ.measurable_sample W ε) q s f meanConstant c zMin zMax lower d rareRate momentBefore momentJump counterterm
      let r (i : ℕ) (u : ℝ) := r₀*Real.exp (s i+(s (i+1)-s i)*u)
      let hR (i : ℕ) (u : ℝ) : 0 < r i u := mul_pos hr₀ (Real.exp_pos _)
      (∀ i ≤ n, ∀ u ∈ Icc (0:ℝ) 1, r i u ≤ 2*r i 0 ∧ r i u ≤ 1 ∧
        2*Real.pi*r i u ≤ 1 ∧ 4*(α*(r i u)^2) ≤ 1) →
      (∀ i (hi : i ≤ n), D.History i → ∀ u ∈ Icc (0:ℝ) 1,
        let q' := q ∘ Fin.castLE hi
        let μ := physicalScreeningProductLaw P L q'
        let U := physicalScreeningOnProduct m hm (clampedScreeningInitial hBclamp strength ε counterterm
          (φ.sample W ε) (φ.measurable_sample W ε)) q'
        ∀ᵐ ω ∂μ, physicalScreeningGapAt m hm (hR i 0) δ (U.operator ω) ∧
          physicalScreeningGapAt m hm (hR i u) δ (U.operator ω)) →
      ∀ i, D.History i → D.Rough (D.tailBefore i 0) →
        ∀ u ∈ Icc (0:ℝ) 1, D.weakBefore i u := by
  obtain ⟨B,C,d,hB,hC,hd,h⟩ := exists_physicalContinuationData_weakOnInterval_uniform hm hδ hα hα₁ hc hzMax
  exact ⟨B,C,d,hB,hC,hd,h hzMin hzOrder⟩

end FixedMass
