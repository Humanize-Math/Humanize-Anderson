import PAM4D.Noise
import PAM4D.HeatResolvent
import PAM4D.HeatMoment
import Mathlib.Analysis.Convolution

open Filter MeasureTheory Set
open scoped Convolution ENNReal

noncomputable section

namespace PAM4D

/-- The spatial weight obtained by minimizing the Euclidean weight over all
    periodic lifts, viewed as a function on the Haar torus. -/
def compactTorusHeatWeight (L r : ℝ) [Fact (0 < L)] (P : ℕ) (x : PAMTorus L) : ℝ≥0∞ :=
  periodHeatWeight L r P (torusRepresentative4 L x)

theorem compactTorusHeatWeight_measurable (L r : ℝ) [Fact (0 < L)] (P : ℕ) :
    Measurable (compactTorusHeatWeight L r P) := by
  have h : Measurable (periodHeatWeight L r P) := Measurable.iInf fun k : Grid 4 =>
    (heatWeight_measurable r P).ennreal_ofReal.comp (measurable_id.add_const (gridPoint L k))
  exact h.comp (torusRepresentative4_measurable L)

@[simp] theorem compactTorusHeatWeight_projection (L r : ℝ) [Fact (0 < L)] (P : ℕ)
    (x : Coordinates 4) :
    compactTorusHeatWeight L r P (torusProjection4 L x) = periodHeatWeight L r P x := by
  obtain ⟨k, hk⟩ := torusProjection4_eq_lift L (torusProjection4_representative L (torusProjection4 L x))
  rw [compactTorusHeatWeight, hk]
  unfold periodHeatWeight
  simp_rw [add_assoc, ← gridPoint_add]
  exact (Equiv.addLeft k).iInf_comp (g := fun j : Grid 4 =>
    ENNReal.ofReal (heatWeight r P (x + gridPoint L j)))

private theorem mollifierCorrelation4_eq_convolution (φ : Coordinates 4 → ℂ) :
    mollifierCorrelation4 φ = (fun y => φ (-y)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] φ := by
  funext x
  simp only [mollifierCorrelation4, convolution_def, ContinuousLinearMap.mul_apply']
  simp_rw [mul_comm]

theorem mollifierCorrelation4_continuous_compact {φ : Coordinates 4 → ℂ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Continuous (mollifierCorrelation4 φ) ∧ HasCompactSupport (mollifierCorrelation4 φ) := by
  have hψc : HasCompactSupport (fun y => φ (-y)) := hc.comp_homeomorph (Homeomorph.neg _)
  have hψ : Continuous (fun y => φ (-y)) := hφ.comp continuous_neg
  let M := ContinuousLinearMap.mul ℂ ℂ
  rw [mollifierCorrelation4_eq_convolution]
  exact ⟨hc.continuous_convolution_right M (hψ.integrable_of_hasCompactSupport hψc).locallyIntegrable hφ,
    hψc.convolution M hc⟩

theorem mollifierCorrelation4_mass {φ : Coordinates 4 → ℂ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    (∫ x, mollifierCorrelation4 φ x) = (∫ x, φ x) ^ 2 := by
  have hψc : HasCompactSupport (fun y => φ (-y)) := hc.comp_homeomorph (Homeomorph.neg _)
  have hψ : Continuous (fun y => φ (-y)) := hφ.comp continuous_neg
  have hneg : (∫ y, φ (-y)) = ∫ y, φ y := by
    simpa [abs_inv, abs_pow] using Measure.integral_comp_smul volume φ (-1)
  rw [mollifierCorrelation4_eq_convolution, integral_convolution _
    (hψ.integrable_of_hasCompactSupport hψc) (hφ.integrable_of_hasCompactSupport hc), hneg,
    ContinuousLinearMap.mul_apply', pow_two]

/-- A mollifier of mass one has periodized covariance of mass one, with
    no volume factor in the Haar normalization. -/
theorem periodizedMollifierCorrelation_mass {L : ℝ} [hL : Fact (0 < L)] (hL₁ : 1 ≤ L)
    {φ : Coordinates 4 → ℂ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    (∫ x, torusPeriodizedMollifier L (mollifierCorrelation4 φ) x) = (∫ x, φ x) ^ 2 := by
  let f := mollifierCorrelation4 φ
  obtain ⟨hf, hcf⟩ := mollifierCorrelation4_continuous_compact hφ hc
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Coordinates 4)).mp hcf.isBounded
  have hSupp (x : Coordinates 4) (hx : max R 0 < ‖x‖) : f x = 0 := by
    by_contra hn
    have h := hR (subset_closure hn : x ∈ tsupport f)
    rw [Metric.mem_closedBall, dist_zero_right] at h
    exact not_le_of_gt hx (h.trans (le_max_left _ _))
  have hm := torusPeriodizedMollifier_measurable hL₁ (le_max_right R 0) hf.measurable hSupp
  rw [← (torusProjection4_measurePreserving L).map_eq,
    integral_map (torusProjection4_measurePreserving L).measurable.aemeasurable hm.aestronglyMeasurable]
  simp_rw [torusPeriodizedMollifier_projection]
  exact (integral_complex_periodize hL.out hf.measurable (hf.integrable_of_hasCompactSupport hcf)).trans
    (mollifierCorrelation4_mass hφ hc)

/-- The unit ultraviolet covariance has uniform supremum and weighted
    Haar mass bounds for every period at least one. -/
theorem periodizedMollifierCorrelation_unit_bounds {φ : Coordinates 4 → ℂ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (P : ℕ) :
    ∃ B : ℝ, ∃ C : ℝ≥0∞, 0 ≤ B ∧ C < ∞ ∧ ∀ {L : ℝ} [Fact (0 < L)], 1 ≤ L →
      (∀ x, ‖torusPeriodizedMollifier L (mollifierCorrelation4 φ) x‖ ≤ B) ∧
      (∫⁻ x, compactTorusHeatWeight L 1 P x * ‖torusPeriodizedMollifier L (mollifierCorrelation4 φ) x‖ₑ) ≤ C := by
  let f := mollifierCorrelation4 φ
  obtain ⟨hf, hcf⟩ := mollifierCorrelation4_continuous_compact hφ hc
  have hW : Continuous (heatWeight 1 P) := by unfold heatWeight squareSum; fun_prop
  obtain ⟨B, C, hB, hC, huniform⟩ := compact_mollifier_uniform f hf hcf (heatWeight 1 P) hW
    (heatWeight_nonneg zero_le_one P)
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Coordinates 4)).mp hcf.isBounded
  have hSupp (x : Coordinates 4) (hx : max R 0 < ‖x‖) : f x = 0 := by
    by_contra hn
    have h := hR (subset_closure hn : x ∈ tsupport f)
    rw [Metric.mem_closedBall, dist_zero_right] at h
    exact not_le_of_gt hx (h.trans (le_max_left _ _))
  refine ⟨B, C, hB, hC, ?_⟩
  intro L hL hL₁
  obtain ⟨hSup, hInt⟩ := huniform hL₁
  refine ⟨fun x => hSup (torusRepresentative4 L x), ?_⟩
  have hm := torusPeriodizedMollifier_measurable hL₁ (le_max_right R 0) hf.measurable hSupp
  rw [← (torusProjection4_measurePreserving L).lintegral_comp
    ((compactTorusHeatWeight_measurable L 1 P).mul hm.enorm)]
  simp_rw [compactTorusHeatWeight_projection, torusPeriodizedMollifier_projection]
  exact hInt

end PAM4D
