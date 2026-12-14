import FixedMass.PhysicalRareMarkedCellCover
import FixedMass.PhysicalCandidateScheduleBound

/-! Uniform occupied-cell bounds for each actual geometric screening
stage, with the physical prefix and its range of dependence. -/

open Filter Function MeasureTheory Metric PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3500 in
theorem exists_eventually_geometricRareMarked_cellCover
    (φ : UnitTorusMollifier) {m B c a δ d J : ℝ} (hm : 0 < m)
    (hB : 16 ≤ B) (hc : 0 < c) (ha : 1 < a) (hδ : 0 < δ) (hd : 0 < d) (hJ : 0 < J) :
    ∃ K : ℕ, ∀ {η M : ℝ}, 0 < η → 0 ≤ M → ∀ᶠ L : ℝ in atTop,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {D ε R r : ℝ} (hD : 0 ≤ D) (hε : 0 < ε) (hr : 0 < r)
      (strength counterterm : ℝ) (o : UnitTorus)
      (i : Fin (screeningCount (c*ε) a R)),
      let q := geometricScreeningSteps (mul_pos hc hε) ha (rFinal := R) B δ
      let Q := q i
      let u := physicalStagePrefix q i
      let U := clampedScreeningInitial hD strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let μ₀ := physicalScreeningProductLaw P L (u ∘ Fin.castSucc)
      let U₀ := physicalScreeningOnProduct m hm U (u ∘ Fin.castSucc)
      Q.width ≤ 8 → Q.radius/2 ≤ 1 → η*r ≤ Q.radius →
      μ₀ {p | screeningEnergy m hm Q U₀ p 0 < 5*Q.delta} ≤ ENNReal.ofReal (Real.exp (-(d*L))) →
      ∃ E, MeasurableSet E ∧
        (∀ p ∉ E, ∃ S : Finset UnitTorus, S.card ≤ K ∧
          ∀ y ∈ closedBall o (M*r),
            physicalScreeningLastJump m hm U u (screeningPrefixView i.isLt p) y ≠ 0 →
            ∃ x ∈ S, y ∈ closedBall x (Q.radius/2)) ∧
        physicalScreeningProductLaw P L q E ≤ ENNReal.ofReal (Real.exp (-(J*L))) := by
  let Δ := 2*(1+(5/2)*B+(5/2)*B*(a/(a-1))+φ.radius/c)
  have hB₀ : 0 ≤ B := (show (0:ℝ) ≤ 16 by norm_num).trans hB
  have ha₀ : 0 < a := zero_lt_one.trans ha
  have ha₁ : 0 < a-1 := sub_pos.mpr ha
  have hφ : 0 ≤ φ.radius := φ.radius_nonneg
  have hΔ : 0 ≤ Δ := by dsimp only [Δ]; positivity
  obtain ⟨K,hK⟩ := exists_eventually_physicalRareMarked_cellCover hm hB hd hJ hΔ
  refine ⟨K,?_⟩
  intro η M hη hM
  filter_upwards [hK hη hM] with L h
  intro Ω _ P _ W D ε R r hD hε hr strength counterterm o i q Q u U μ₀ U₀ hWidth hHalf hScale hRare
  have hPre : screeningScheduleInputReach (u ∘ Fin.castSucc) ≤ (5/2)*B*(a/(a-1))*Q.radius :=
    geometricScreeningSteps_prefixInputReach_le (mul_pos hc hε) ha hB₀ δ i
  have hLocal : Q.inputReach = (5/2)*B*Q.radius := by
    change (5/2)*max 0 (B*Q.radius) = _
    rw [max_eq_right (mul_nonneg hB₀ Q.radius_pos.le),mul_assoc]
  have hCut : c*ε ≤ Q.radius := le_mul_of_one_le_right (mul_nonneg hc.le hε.le) (one_le_pow₀ ha.le)
  have hNoise : ε*φ.radius ≤ (φ.radius/c)*Q.radius := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    calc
      _ = (c*ε)*φ.radius := by ring
      _ ≤ Q.radius*φ.radius := mul_le_mul_of_nonneg_right hCut φ.radius_nonneg
      _ = _ := mul_comm _ _
  have hReach : 2*(Q.radius+Q.inputReach+screeningScheduleInputReach (u ∘ Fin.castSucc)+ε*φ.radius) ≤
      Δ*Q.radius := by
    rw [hLocal]
    refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add_left hPre _) hNoise) (by norm_num)).trans_eq ?_
    dsimp only [Δ]
    ring
  have hRadLast : u (Fin.last i.val) = Q := congrArg q (Fin.ext rfl)
  have hδLast : 0 < (u (Fin.last i.val)).delta := by rwa [hRadLast]
  have hWidth' : (u (Fin.last i.val)).width = B*(u (Fin.last i.val)).radius := by
    rw [hRadLast]
    rfl
  have hFull := h φ W i.isLt q hD hε hr strength counterterm o hWidth'
    (by simpa only [hRadLast] using hWidth) hδLast
    (by simpa only [hRadLast] using hHalf) (by simpa only [hRadLast] using hScale)
    (by simpa only [hRadLast] using hReach) (by simpa only [hRadLast] using hRare)
  simpa only [hRadLast] using hFull

end FixedMass
