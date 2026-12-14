import FixedMass.PhysicalCoupledGeometricPrefix

/-! A single geometric schedule supplies the rare-count bounds at the
radius of every intermediate prefix. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass Topology

namespace FixedMass
noncomputable section

local instance physicalCoupledGeometricPrefixTail_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2300000 in
theorem eventually_geometricPrefixRareCandidateCount_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m : ℝ) (hm : 0 < m) {D B c a A strength ν γ δ : ℝ} (hD : 0 ≤ D) (hB : 0 < B) (hc : 0 < c)
    (ha : 1 < a) (hγ : 0 < γ) (hA : 1 ≤ A)
    (hBudget : ∀ t ∈ Icc (0 : ℝ) 1, 2 * (1 - t) + γ ≤ ldBudget strength ν t) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ᶠ ε in cutoffFilter,
      ∀ (hε : 0 < ε) (counterterm r : ℝ), c * ε ≤ r → r ≤ 1 → B * r ≤ 8 →
      let L := logCutoff ε
      let q := geometricScreeningSteps (mul_pos hc hε) ha (rFinal := r) B δ
      let U := clampedScreeningInitial hD strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      (∀ i, physicalScreeningProductLaw P L (physicalStagePrefix q i ∘ Fin.castSucc)
        {p | screeningEnergy m hm (q i) (physicalScreeningOnProduct m hm U (physicalStagePrefix q i ∘ Fin.castSucc))
          p 0 < 5 * (q i).delta} ≤
        ENNReal.ofReal (Real.exp (-(ldBudget strength ν (scaleFraction ε c (q i).radius)) * L))) →
      ∀ i x, (physicalScreeningProductLaw P L (physicalStagePrefix q i)).real {p |
        C₁ * L ^ 7 < physicalScheduleRareCandidateCount m hm U (physicalStagePrefix q i) (q i).radius
          (Metric.closedBall x (A*(q i).radius)) p} ≤ C₂ * Real.exp (-(L ^ 2 / 2)) := by
  let T := 2/Real.log a
  have hT : 0 ≤ T := div_nonneg (by norm_num) (Real.log_pos ha).le
  let U₀ := (5/2)*B*(a/(a-1))
  let d := 4*(1+(5/2)*B+U₀+φ.radius/c)
  let k := ⌈d⌉₊
  obtain ⟨C,hC,h⟩ := eventually_physicalScheduleRareCandidateCount_le φ W m hm hD hB hc hγ hA hT k strength
  refine ⟨T*(((2*k+1)^4 : ℕ) : ℝ),C,by positivity,hC,?_⟩
  have hεOne : ∀ᶠ ε : ℝ in cutoffFilter, ε < 1 :=
    (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun ε : ℝ ↦ ε) cutoffFilter (𝓝 0)).eventually_lt_const zero_lt_one
  filter_upwards [h,hεOne,tendsto_logCutoff_atTop.eventually_ge_atTop |Real.log c|] with ε hAll hε₁ hLog
  intro hε counterterm r hr₀ hr hBlarge L q U hRare i z
  have h₀ : 0 < c*ε := mul_pos hc hε
  have hN := geometricScreeningCount_log_bound hε hc ha hr₀ hr hLog
  let s := (q i).radius
  let q' := physicalStagePrefix q i
  have hLen : ((i.val+1 : ℕ) : ℝ) ≤ T*L :=
    (Nat.cast_le.mpr i.isLt).trans hN
  have hs : s ≤ r := geometricScreeningSteps_radius_upper h₀ ha hr₀ i
  have hScale (j : Fin (i.val+1)) : c*ε ≤ (q' j).radius ∧ (q' j).radius ≤ s ∧
      (q' j).width = B*(q' j).radius ∧ (q' j).width ≤ 8 := by
    have hLo := geometricScreeningSteps_radius_lower h₀ ha (B := B) (δ := δ) (Fin.castLE i.isLt j)
    have hHi := geometricScreeningSteps_radius_prefix_le h₀ ha (B := B) (δ := δ) i j
    exact ⟨hLo,hHi,rfl,(mul_le_mul_of_nonneg_left (hHi.trans hs) hB.le).trans hBlarge⟩
  have hReach (j : Fin (i.val+1)) : 2*((q' j).radius+(q' j).inputReach+
      screeningScheduleInputReach (physicalStagePrefix q' j ∘ Fin.castSucc)+ε*φ.radius) ≤
        (k : ℝ)*((q' j).radius/2) := by
    let b := (q' j).radius
    have hb : 0 < b := (q' j).radius_pos
    have hLocal : (q' j).inputReach = (5/2)*B*b := by
      change (5/2)*max 0 (B*b) = _
      rw [max_eq_right (mul_nonneg hB.le hb.le),mul_assoc]
    have hPre : screeningScheduleInputReach (physicalStagePrefix q' j ∘ Fin.castSucc) ≤ U₀*b := by
      rw [show physicalStagePrefix q' j = physicalStagePrefix q (Fin.castLE i.isLt j) from physicalStagePrefix_prefix q i j]
      exact geometricScreeningSteps_prefixInputReach_le h₀ ha hB.le δ (Fin.castLE i.isLt j)
    have hNoise : ε*φ.radius ≤ (φ.radius/c)*b := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hc]
      nlinarith only [mul_le_mul_of_nonneg_right (hScale j).1 φ.radius_nonneg]
    have hGrid : d*(b/2) ≤ (k : ℝ)*(b/2) := mul_le_mul_of_nonneg_right (Nat.le_ceil d) (half_pos hb).le
    rw [hLocal]
    change 2*(b+(5/2)*B*b+screeningScheduleInputReach (physicalStagePrefix q' j ∘ Fin.castSucc)+ε*φ.radius) ≤ _
    calc
      _ ≤ 2*(b+(5/2)*B*b+U₀*b+(φ.radius/c)*b) := by gcongr
      _ = d*(b/2) := by dsimp only [d]; ring
      _ ≤ _ := hGrid
  have hRare' (j : Fin (i.val+1)) : (physicalScreeningProductLaw P L (physicalStagePrefix q' j ∘ Fin.castSucc))
      {p | screeningEnergy m hm (q' j) (physicalScreeningOnProduct m hm U (physicalStagePrefix q' j ∘ Fin.castSucc))
        p 0 < 5*(q' j).delta} ≤
      ENNReal.ofReal (Real.exp (-(ldBudget strength ν (scaleFraction ε c (q' j).radius))*L)) := by
    rw [show physicalStagePrefix q' j = physicalStagePrefix q (Fin.castLE i.isLt j) from physicalStagePrefix_prefix q i j]
    exact hRare (Fin.castLE i.isLt j)
  exact hAll hε counterterm s (i.val+1) q' (fun j ↦ ldBudget strength ν (scaleFraction ε c (q' j).radius))
    hLen (hs.trans hr) hScale hReach (fun j ↦ hBudget _ (scaleFraction_mem hε hε₁ hc (hScale j).1)) hRare' z

end
end FixedMass
