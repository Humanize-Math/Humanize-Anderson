import FixedMass.PhysicalTerminalRough
import FixedMass.ScreeningSupply
import FixedMass.ScreeningPathLaw

/-! Transport of the terminal construction from the cutoff-dependent
physical simulation to the common noise and candidate probability space. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω]

set_option maxHeartbeats 2300000 in
def canonicalTerminalRoughInput_of_physical_origin_tail (P : Measure Ω) [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m strength α δ c B : ℝ} (hm : 0 < m) (hstrength : 0 < strength)
    (hα : 0 < α) (hαmax : α ≤ 1 / 2) (hδ : 0 < δ) (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k)
    (hB : 0 ≤ B) (C : ℝ → ℝ) {n : ℝ → ℕ} (q : ∀ ε, Fin (n ε) → ScreeningRadius)
    (hGap : ∀ᶠ ε in cutoffFilter,
      let μ := physicalScreeningProductLaw P (terminalLogScale ε) (q ε)
      let U := physicalScreeningOnProduct m hm (clampedScreeningInitial hB strength ε (C ε)
        (φ.sample W ε) (φ.measurable_sample W ε)) (q ε)
      ∀ᵐ p ∂μ, physicalScreeningGapAt m hm (terminalPhysicalRadius_pos ε) δ (U.operator p))
    (hTail : ∀ᶠ ε in cutoffFilter,
      let μ := physicalScreeningProductLaw P (terminalLogScale ε) (q ε)
      let U := physicalScreeningOnProduct m hm (clampedScreeningInitial hB strength ε (C ε)
        (φ.sample W ε) (φ.measurable_sample W ε)) (q ε)
      let r := terminalPhysicalRadius ε
      let τ := r ^ 2
      let z := roughThreshold strength (terminalLogScale ε) k
      let ht := mul_pos hα (sq_pos_of_pos (terminalPhysicalRadius_pos ε))
      let K := cutoffGreen m τ hm (sq_pos_of_pos (terminalPhysicalRadius_pos ε))
      let V p := effectivePotential K (U.operator p)
      μ (physicalRoughKernelGood ht r z V 0)ᶜ ≤ ENNReal.ofReal (Real.exp (-(c * terminalLogScale ε * z ^ 2)))) :
    CanonicalTerminalRoughInput (P.prod (screeningSupply terminalLogScale q)) m hm strength := by
  let Supply := Ω × (∀ ε, Fin (n ε) → UnitTorusCandidate)
  let Q : Measure Supply := P.prod (screeningSupply terminalLogScale q)
  let pε (ε : ℝ) (p : Supply) := (p.1, p.2 ε)
  let Uε (ε : ℝ) := physicalScreeningOnProduct m hm (clampedScreeningInitial hB strength ε (C ε)
    (φ.sample W ε) (φ.measurable_sample W ε)) (q ε)
  let μ (ε : ℝ) := physicalScreeningProductLaw P (terminalLogScale ε) (q ε)
  have hP (ε : ℝ) : MeasurePreserving (pε ε) Q (μ ε) :=
    measurePreserving_screeningSupply_projection terminalLogScale q P ε
  let U (ε : ℝ) := (Uε ε).reindex (pε ε) (hP ε).measurable
  have hEq (ε : ℝ) (p : Supply) : (U ε).operator p = (Uε ε).operator (pε ε p) :=
    (Uε ε).operator_reindex (pε ε) (hP ε).measurable p
  apply canonicalTerminalRoughInput_of_physical_tail Q hm hstrength hα hαmax hδ hc hk U
  · filter_upwards [hGap] with ε hGapε
    have h := (hP ε).quasiMeasurePreserving.ae hGapε
    filter_upwards [h] with p hp
    rwa [hEq]
  · filter_upwards [hTail, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hTailε hε
    intro x
    let r := terminalPhysicalRadius ε
    let τ := r ^ 2
    let z := roughThreshold strength (terminalLogScale ε) k
    let hτ := sq_pos_of_pos (terminalPhysicalRadius_pos ε)
    let ht := mul_pos hα hτ
    let K := cutoffGreen m τ hm hτ
    let V p := effectivePotential K ((Uε ε).operator p)
    have hV : ∀ f, Measurable (fun p ↦ V p f) := measurable_effectivePotential_total_apply
      (Uε ε).operator (Uε ε).bound_nonneg (Uε ε).operator_norm_le (Uε ε).operator_measurable m τ hm hτ
    let E := (physicalRoughKernelGood ht r z V x)ᶜ
    have hE : MeasurableSet E :=
      (measurableSet_physicalRoughKernelGood ht (terminalPhysicalRadius_pos ε) V hV x).compl
    change Q (physicalRoughKernelGood ht r z (fun p ↦ effectivePotential K ((U ε).operator p)) x)ᶜ ≤ _
    rw [show (physicalRoughKernelGood ht r z (fun p ↦ effectivePotential K ((U ε).operator p)) x)ᶜ =
      (pε ε) ⁻¹' E by ext p; simp only [E, V, mem_preimage, mem_compl_iff, physicalRoughKernelGood, mem_setOf_eq, hEq]]
    rw [← Measure.map_apply (hP ε).measurable hE, (hP ε).map_eq]
    refine le_of_eq_of_le ?_ hTailε
    exact measure_physicalRoughKernelGood_eq_origin P φ W m τ hm hτ hB hε ht
      (terminalPhysicalRadius_pos ε) strength (C ε) (terminalLogScale ε) (q ε) x

def terminalMicroscopicRadius (d ε : ℝ) : ℝ := if 0 < ε then d * ε else d

theorem terminalMicroscopicRadius_pos {d : ℝ} (hd : 0 < d) (ε : ℝ) :
    0 < terminalMicroscopicRadius d ε := by
  unfold terminalMicroscopicRadius
  split_ifs with h
  · exact mul_pos hd h
  · exact hd

theorem tendsto_cutoff_div_terminalPhysicalRadius :
    Tendsto (fun ε : ℝ ↦ ε / terminalPhysicalRadius ε) cutoffFilter (𝓝 0) := by
  have hl := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 16) 1 zero_lt_one).comp
    tendsto_logCutoff_atTop
  apply hl.congr'
  filter_upwards [terminalLogScale_eventually_eq, tendsto_logCutoff_atTop.eventually_ge_atTop 1,
    self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε hL hpos
  have hL₀ : 0 ≤ logCutoff ε := zero_le_one.trans hL
  change logCutoff ε ^ (1 / 16 : ℝ) * Real.exp (-1 * logCutoff ε) = ε / terminalPhysicalRadius ε
  rw [neg_one_mul, exp_neg_logCutoff hpos, terminalPhysicalRadius, hε, finalRadius,
    show (-1 / 16 : ℝ) = -(1 / 16) by ring, Real.rpow_neg hL₀, div_inv_eq_mul, mul_comm]

theorem eventually_terminalMicroscopicRadius_le (d : ℝ) :
    ∀ᶠ ε in cutoffFilter, terminalMicroscopicRadius d ε ≤ terminalPhysicalRadius ε := by
  have h := tendsto_cutoff_div_terminalPhysicalRadius.const_mul d
  filter_upwards [h.eventually (Iio_mem_nhds (show d * 0 < 1 by simp)),
    self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε hpos
  change 0 < ε at hpos
  rw [terminalMicroscopicRadius, if_pos hpos, ← div_le_one (terminalPhysicalRadius_pos ε), mul_div_assoc]
  exact hε.le

theorem eventually_microscopic_counterterm_small {strength d K : ℝ} (C : ℝ → ℝ)
    (hC : ∀ᶠ ε in cutoffFilter, |C ε| * (d * ε)^2 ≤ K * coupling strength ε ^ 2) :
    ∀ᶠ ε in cutoffFilter, |C ε| * (d * ε)^2 ≤ 1 / 8 := by
  have h := ((coupling_tendsto_real_cutoff_zero strength).pow 2).const_mul K
  filter_upwards [hC, h.eventually (Iio_mem_nhds (show K * (0 : ℝ)^2 < 1 / 8 by norm_num))] with ε hε hSmall
  exact hε.trans hSmall.le

set_option maxHeartbeats 1500000 in
theorem exists_geometric_terminal_gap_width_ge (P : Measure Ω) [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m δ a d B : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 4)
    (ha : 1 < a) (haSmall : a ^ 2 ≤ 1 + δ / 2) (hd : 0 < d)
    (hB : 0 ≤ B) (hLocal : B * d ^ 2 ≤ 1 / 8) (strength : ℝ) :
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ {B' : ℝ}, B₀ ≤ B' → ∀ C : ℝ → ℝ,
      (∀ᶠ ε in cutoffFilter, |C ε| * (d * ε)^2 ≤ 1 / 8) →
      ∀ᶠ ε in cutoffFilter,
        let q := geometricScreeningSteps (rFinal := terminalPhysicalRadius ε)
          (terminalMicroscopicRadius_pos hd ε) ha B' δ
        let U := physicalScreeningOnProduct m hm (clampedScreeningInitial hB strength ε (C ε)
          (φ.sample W ε) (φ.measurable_sample W ε)) q
        ∀ᵐ p ∂physicalScreeningProductLaw P (terminalLogScale ε) q,
          physicalScreeningGapAt m hm (terminalPhysicalRadius_pos ε) δ (U.operator p) := by
  obtain ⟨B₀,hB₀,hGap⟩ := exists_physicalScreeningOnProduct_terminal_gap_width_ge hm hδ (by linarith)
  refine ⟨B₀,hB₀,?_⟩
  intro B' hBwidth C hC
  have hWidth' (b : ℝ) : ∀ᶠ ε in cutoffFilter, b * terminalPhysicalRadius ε ≤ 1 := by
    have h := tendsto_terminalPhysicalRadius_zero.const_mul b
    exact (h.eventually (Iio_mem_nhds (show b * 0 < 1 by simp))).mono fun _ he ↦ he.le
  filter_upwards [hC, eventually_terminalMicroscopicRadius_le d, hWidth' (2 * Real.pi),
    hWidth' B', self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hCε hFine hSmall hWidth hε
  change 0 < ε at hε
  let U := clampedScreeningInitial hB strength ε (C ε) (φ.sample W ε) (φ.measurable_sample W ε)
  have hInitial (ω : Ω) : physicalScreeningGapAt m hm (terminalMicroscopicRadius_pos hd ε) (3 * δ)
      (U.operator ω) := by
    have h := physicalScreeningGapAt_of_initial_clamp (strength := strength) hm hB hε hd hδsmall hLocal hCε (φ.sample W ε ω)
    simp only [physicalScreeningGapAt, terminalMicroscopicRadius, if_pos hε] at ⊢ h
    rw [clampedScreeningInitial_operator_eq]
    exact h
  exact hGap hBwidth P (terminalLogScale ε) (terminalMicroscopicRadius_pos hd ε) ha hFine haSmall
    (terminalPhysicalRadius_le_one ε) hSmall hWidth U hInitial

set_option maxHeartbeats 1500000 in
theorem exists_geometric_terminal_gap (P : Measure Ω) [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m δ a d B : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 4)
    (ha : 1 < a) (haSmall : a ^ 2 ≤ 1 + δ / 2) (hd : 0 < d)
    (hB : 0 ≤ B) (hLocal : B * d ^ 2 ≤ 1 / 8) (strength : ℝ) :
    ∃ B' : ℝ, 0 < B' ∧ ∀ C : ℝ → ℝ,
      (∀ᶠ ε in cutoffFilter, |C ε| * (d * ε)^2 ≤ 1 / 8) →
      ∀ᶠ ε in cutoffFilter,
        let q := geometricScreeningSteps (rFinal := terminalPhysicalRadius ε)
          (terminalMicroscopicRadius_pos hd ε) ha B' δ
        let U := physicalScreeningOnProduct m hm (clampedScreeningInitial hB strength ε (C ε)
          (φ.sample W ε) (φ.measurable_sample W ε)) q
        ∀ᵐ p ∂physicalScreeningProductLaw P (terminalLogScale ε) q,
          physicalScreeningGapAt m hm (terminalPhysicalRadius_pos ε) δ (U.operator p) := by
  obtain ⟨B',hB',h⟩ := exists_geometric_terminal_gap_width_ge P φ W hm hδ hδsmall ha haSmall hd hB hLocal strength
  exact ⟨B',hB',h le_rfl⟩

set_option maxHeartbeats 1500000 in
theorem exists_canonicalTerminalRoughInput_of_geometric_origin_tail (P : Measure Ω) [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m strength α δ c a d B : ℝ} (hm : 0 < m) (hstrength : 0 < strength)
    (hα : 0 < α) (hαmax : α ≤ 1 / 2) (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 4) (hc : 0 < c)
    (ha : 1 < a) (haSmall : a ^ 2 ≤ 1 + δ / 2) (hd : 0 < d)
    (hB : 0 ≤ B) (hLocal : B * d ^ 2 ≤ 1 / 8) {k : ℕ} (hk : 1 ≤ k) :
    ∃ B' : ℝ, 0 < B' ∧
      let n (ε : ℝ) := screeningCount (terminalMicroscopicRadius d ε) a (terminalPhysicalRadius ε)
      let q (ε : ℝ) : Fin (n ε) → ScreeningRadius := geometricScreeningSteps (rFinal := terminalPhysicalRadius ε)
        (terminalMicroscopicRadius_pos hd ε) ha B' δ
      ∀ C : ℝ → ℝ, (∀ᶠ ε in cutoffFilter, |C ε| * (d * ε)^2 ≤ 1 / 8) →
        (∀ᶠ ε in cutoffFilter,
          let μ := physicalScreeningProductLaw P (terminalLogScale ε) (q ε)
          let U := physicalScreeningOnProduct m hm (clampedScreeningInitial hB strength ε (C ε)
            (φ.sample W ε) (φ.measurable_sample W ε)) (q ε)
          let r := terminalPhysicalRadius ε
          let τ := r ^ 2
          let z := roughThreshold strength (terminalLogScale ε) k
          let ht := mul_pos hα (sq_pos_of_pos (terminalPhysicalRadius_pos ε))
          let K := cutoffGreen m τ hm (sq_pos_of_pos (terminalPhysicalRadius_pos ε))
          let V p := effectivePotential K (U.operator p)
          μ (physicalRoughKernelGood ht r z V 0)ᶜ ≤ ENNReal.ofReal (Real.exp (-(c * terminalLogScale ε * z ^ 2)))) →
        Nonempty (CanonicalTerminalRoughInput (P.prod (screeningSupply terminalLogScale q)) m hm strength) := by
  obtain ⟨B',hB',hGap⟩ := exists_geometric_terminal_gap P φ W hm hδ hδsmall ha haSmall hd hB hLocal strength
  refine ⟨B',hB',?_⟩
  intro n q C hC hTail
  exact ⟨canonicalTerminalRoughInput_of_physical_origin_tail P φ W hm hstrength hα hαmax hδ hc hk hB C q
    (hGap C hC) hTail⟩

end FixedMass
