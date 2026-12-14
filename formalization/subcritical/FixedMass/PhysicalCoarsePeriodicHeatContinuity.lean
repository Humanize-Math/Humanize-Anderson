import FixedMass.PhysicalCoarsePeriodicHeatProfile
import FixedMass.PhysicalCoarseHeatTests

/-! Continuous profiles of Euclidean tests on the large torus and their
literal heat-semigroup identity. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

variable {L : ℝ} [Fact (0 < L)]

private theorem bounded_coarsePeriodicHeat (t : ℝ) (ht : 0 < t) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : PAMTorus L, ‖compactTorusHeat4 L t x‖ ≤ B := by
  have hC := isCompact_range (uvCompactTorusHeat4_continuous (L := L) ht).norm
  obtain ⟨B,hB⟩ := hC.bddAbove
  exact ⟨B,(norm_nonneg _).trans (hB (mem_range_self 0)),fun x ↦ hB (mem_range_self x)⟩

set_option maxHeartbeats 850000 in
theorem continuous_coarsePeriodicHeatProfile {t : ℝ} (ht : 0 < t)
    (f : Coordinates 4 → ℝ) (hf : Measurable f) (hfi : Integrable f) :
    Continuous (coarsePeriodicHeatProfile L t f) := by
  obtain ⟨B,hB,hHeat⟩ := bounded_coarsePeriodicHeat (L := L) t ht
  rw [continuous_iff_continuousAt]
  intro x
  let F (u : PAMTorus L) (y : Coordinates 4) := compactTorusHeat4 L t (u-torusProjection4 L y) * f y
  have hπ := (torusProjection4_measurePreserving L).measurable
  have hF (u : PAMTorus L) : Measurable (F u) :=
    ((compactTorusHeat4_measurable L t).comp (measurable_const.sub hπ)).mul hf
  show Tendsto (fun u ↦ ∫ y, F u y) (𝓝 x) (𝓝 (∫ y, F x y))
  apply tendsto_integral_filter_of_dominated_convergence (fun y ↦ B*‖f y‖)
  · exact .of_forall fun u ↦ (hF u).aestronglyMeasurable
  · refine .of_forall fun u ↦ .of_forall fun y ↦ ?_
    exact norm_mul_le _ _ |>.trans (mul_le_mul_of_nonneg_right (hHeat _) (norm_nonneg _))
  · exact hfi.norm.const_mul B
  · refine .of_forall fun y ↦ ?_
    exact (((uvCompactTorusHeat4_continuous ht).comp (continuous_id.sub continuous_const)).mul continuous_const).continuousAt.tendsto

def coarsePeriodicHeatProfileContinuous {t : ℝ} (ht : 0 < t)
    (f : Coordinates 4 → ℝ) (hf : Measurable f) (hfi : Integrable f) : C(PAMTorus L, ℝ) :=
  ⟨coarsePeriodicHeatProfile L t f,continuous_coarsePeriodicHeatProfile ht f hf hfi⟩

set_option maxHeartbeats 1100000 in
theorem coarseRealHeatConvolution_periodicProfile {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (f : Coordinates 4 → ℝ) (hf : Measurable f) (hfi : Integrable f) :
    coarseRealHeatConvolution s hs (coarsePeriodicHeatProfileContinuous (L := L) ht f hf hfi) =
      coarsePeriodicHeatProfileContinuous (add_pos hs ht) f hf hfi := by
  ext x
  rw [coarseRealHeatConvolution_apply]
  let K (s : ℝ) (x y : PAMTorus L) := compactTorusHeat4 L s (x-y)
  let π := torusProjection4 L
  let F (p : PAMTorus L × Coordinates 4) := K s x p.1 * (K t p.1 (π p.2) * f p.2)
  obtain ⟨A,hA,hAs⟩ := bounded_coarsePeriodicHeat (L := L) s hs
  obtain ⟨B,hB,hBt⟩ := bounded_coarsePeriodicHeat (L := L) t ht
  have hπ := (torusProjection4_measurePreserving L).measurable
  have hF : Measurable F := ((compactTorusHeat4_measurable L s).comp (measurable_const.sub measurable_fst)).mul
    (((compactTorusHeat4_measurable L t).comp (measurable_fst.sub (hπ.comp measurable_snd))).mul
      (hf.comp measurable_snd))
  let V (p : PAMTorus L × Coordinates 4) := A * (B * ‖f p.2‖)
  have hVI : Integrable V ((volume : Measure (PAMTorus L)).prod volume) :=
    (integrable_const A).mul_prod (hfi.norm.const_mul B)
  have hFI : Integrable F ((volume : Measure (PAMTorus L)).prod volume) := hVI.mono'
    hF.aestronglyMeasurable (.of_forall fun p ↦ by
      rw [show ‖F p‖ = ‖K s x p.1‖ * (‖K t p.1 (π p.2)‖*‖f p.2‖) by simp only [F,norm_mul]]
      exact mul_le_mul (hAs _) (mul_le_mul_of_nonneg_right (hBt _) (norm_nonneg _)) (by positivity) hA)
  change (∫ y, K s x y * ∫ z, K t y (π z) * f z) = ∫ z, K (s+t) x (π z) * f z
  simp_rw [← integral_const_mul]
  change (∫ y, ∫ z, F (y,z)) = _
  rw [integral_integral_swap hFI]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [F,mul_assoc]
  have hEq : (fun y ↦ K s x y * (K t y (π z) * f z)) = fun y ↦ (K s x y * K t y (π z))*f z :=
    funext fun _ ↦ (mul_assoc _ _ _).symm
  rw [hEq,integral_mul_const]
  exact congrArg (· * f z) (compactTorusHeat4_semigroup L hs ht x (π z))

end FixedMass
