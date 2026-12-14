import FixedMass.PhysicalContinuationGeometricPrefixBounds

/-! The completed intervals give their strong rough bound directly from
history. This readout uses no threshold bound on the current interval. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Interval

noncomputable section
namespace FixedMass

theorem continuation_tail_of_completed_interval
    (d : ContinuationData) {i j : ℕ} (hj : j < i) (hHistory : d.History i)
    {u ζ rate weakRate : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hζ : d.zMin ≤ ζ)
    (hL : 0 ≤ d.logScale) (hRate : rate ≤ d.tailConstant) (hWeakRate : rate ≤ weakRate)
    (hWeak : ∀ x ≥ d.zMax, d.tailBefore j u x ≤ Real.exp (-(weakRate*d.logScale*x^2))) :
    ∀ x ≥ ζ, d.tailBefore j u x ≤ Real.exp (-(rate*d.logScale*x^2)) := by
  intro x hx
  have hMon {a : ℝ} (h : rate ≤ a) : Real.exp (-(a*d.logScale*x^2)) ≤ Real.exp (-(rate*d.logScale*x^2)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h hL) (sq_nonneg _)))
  by_cases hUpper : x ≤ d.zMax
  · have h := (hHistory j hj).1 u hu x ⟨hζ.trans hx,hUpper⟩
    exact h.trans (by simpa only [ContinuationData.roughBound,neg_mul] using hMon hRate)
  · exact (hWeak x (le_of_not_ge hUpper)).trans (hMon hWeakRate)

set_option maxHeartbeats 1500000 in
theorem physicalContinuationData_geometric_past_rough
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    {L m r₀ α A ε a S : ℝ} (hL : 0 ≤ L) (hm : 0 < m) (hr₀ : 0 < r₀) (hα : 0 < α) (hA : 0 ≤ A)
    (ha : 1 < a) (strength C : ℝ) (ξ : Ω → C(UnitTorus, ℂ)) (hξ : Measurable ξ)
    {n : ℕ} (q : Fin n → ScreeningRadius) (hn : (n:ℝ)*Real.log a ≤ S)
    (meanConstant tailConstant zMin zMax weakLower weakRate : ℝ) (rareRate : ℕ → ℝ)
    (momentBefore momentJump : ℕ → ℝ → Prop) {i : ℕ} (hi : i ≤ n) {rate : ℝ} (hRate : rate ≤ tailConstant) :
    let s := physicalTerminalShootingClock a S
    let U := clampedScreeningInitial hA strength ε C ξ hξ
    let data := physicalContinuationData P L m hm hr₀ hα hA strength ε ξ hξ q s
      (unitTorusConstantDomain : UnitTorusL2) meanConstant tailConstant zMin zMax weakLower weakRate
      rareRate momentBefore momentJump C
    data.History i → ∀ j (hj : j < i) (v w : ℝ),
      v ∈ Icc ((j:ℝ)*Real.log a) (((j+1:ℕ):ℝ)*Real.log a) → w ∈ Icc zMin zMax →
      physicalOrdinaryRoughTail P L m hm hr₀ hα U ((q ∘ Fin.castLE hi) ∘ Fin.castLE hj.le) v w ≤
        Real.exp (-(rate*L*w^2)) := by
  intro s U data hHistory j hj v w hv hw
  have hjn : j ≤ n := hj.le.trans hi
  have hs₀ : s j = (j:ℝ)*Real.log a := physicalTerminalShootingClock_eq_at_prefix ha.le hn hjn
  have hs₁ : s (j+1) = ((j+1:ℕ):ℝ)*Real.log a :=
    physicalTerminalShootingClock_eq_at_prefix ha.le hn (hj.trans_le hi)
  have hMon : s j ≤ s (j+1) := physicalTerminalShootingClock_monotone ha.le (Nat.le_succ j)
  have hv' : v ∈ Icc (s j) (s j+(s (j+1)-s j)*1) := by
    rw [hs₀,hs₁,mul_one]
    exact ⟨hv.1,(show v ≤ ((j+1:ℕ):ℝ)*Real.log a from hv.2).trans_eq (by ring)⟩
  obtain ⟨u,hu,huv⟩ := exists_parameter_of_mem_clock_interval hMon (show (0:ℝ)≤1 from zero_le_one) hv'
  have h := (hHistory j hj).1 u hu w hw
  change (if h : j ≤ n then physicalOrdinaryRoughTail P L m hm hr₀ hα U (q ∘ Fin.castLE h)
    (s j+(s (j+1)-s j)*u) w else 0) ≤ Real.exp (-tailConstant*L*w^2) at h
  rw [dif_pos hjn,huv] at h
  have hEq : (q ∘ Fin.castLE hi) ∘ Fin.castLE hj.le = q ∘ Fin.castLE hjn :=
    funext fun p ↦ congrArg q (Fin.ext rfl)
  rw [hEq]
  exact h.trans (Real.exp_le_exp.mpr (by
    rw [neg_mul,neg_mul]
    apply neg_le_neg
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hRate hL) (sq_nonneg _)))

end FixedMass
