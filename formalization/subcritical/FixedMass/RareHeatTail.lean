import FixedMass.RareCenteredChart
import PAM4D.CompactHeatTail

/-! Heat tails in the expanding centered chart. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal InnerProductSpace Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000

theorem rareCenteredProjection_dist_zero (L : ℝ) [Fact (0 < L)] {x : Coordinates 4}
    (hx : x ∈ centeredFundamentalCell4 L) : dist (torusProjection4 L x) 0 = ‖x‖ := by
  have hL : 0 < L := Fact.out
  have hd (i : Fin 4) : dist (torusProjection4 L x i) 0 = |x i| := by
    rw [dist_zero_right]
    change ‖(x i : AddCircle L)‖ = |x i|
    apply (AddCircle.norm_coe_eq_abs_iff L hL.ne').2
    rw [abs_of_pos hL]
    exact abs_le.mpr ⟨by simpa only [neg_div] using (hx i (mem_univ i)).1,(hx i (mem_univ i)).2.le⟩
  apply le_antisymm
  · apply (dist_pi_le_iff (norm_nonneg x)).2
    intro i
    rw [Pi.zero_apply,hd,← Real.norm_eq_abs]
    exact norm_le_pi_norm x i
  · apply (pi_norm_le_iff_of_nonneg dist_nonneg).2
    intro i
    rw [Real.norm_eq_abs,← hd]
    simpa only [Pi.zero_apply] using
      (dist_pi_le_iff (dist_nonneg : 0 ≤ dist (torusProjection4 L x) 0)).1 le_rfl i

theorem rareCentered_periodHeat_integrable (L : ℝ) [Fact (0 < L)] {t : ℝ} (ht : 0 < t)
    (y : Coordinates 4) :
    IntegrableOn (fun x => periodHeat4Real L t (x - y)) (centeredFundamentalCell4 L) volume := by
  have hL : 0 < L := Fact.out
  let ν : Measure (Coordinates 4) := volume.restrict (centeredFundamentalCell4 L)
  letI : IsFiniteMeasure ν := ⟨by
    change (volume.restrict (centeredFundamentalCell4 L)) univ < ⊤
    rw [Measure.restrict_apply_univ]
    refine (measure_mono ?_).trans_lt ((isCompact_Icc (a := (fun _ : Fin 4 => -L / 2))
      (b := fun _ => L / 2)).measure_lt_top)
    exact fun x hx => ⟨fun i => (hx i (mem_univ i)).1,fun i => (hx i (mem_univ i)).2.le⟩⟩
  obtain ⟨C,hC,hKernel⟩ := periodHeat4Real_uniform
  have hMeas : Measurable (fun x : Coordinates 4 => periodHeat4Real L t (x - y)) :=
    (periodHeat4Real_measurable L t).comp (measurable_id.sub measurable_const)
  refine (integrable_const (μ := ν) (C * (t⁻¹ ^ 2 + L⁻¹ ^ 4))).mono' hMeas.aestronglyMeasurable
    (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (periodHeat4Real_nonneg _ _ _)]
  exact hKernel hL ht (x - y)

theorem rareCentered_periodHeat_mass (L : ℝ) [Fact (0 < L)] {t : ℝ} (ht : 0 < t) (y : Coordinates 4) :
    (∫ x in centeredFundamentalCell4 L, periodHeat4Real L t (x - y)) = 1 := by
  have hP := torusProjection4_centered_measurePreserving L
  let f (z : PAMTorus L) := compactTorusHeat4 L t (z - torusProjection4 L y)
  have hf : Measurable f := (compactTorusHeat4_measurable L t).comp (measurable_id.sub measurable_const)
  have hM : AEStronglyMeasurable f (Measure.map (torusProjection4 L)
      ((volume : Measure (Coordinates 4)).restrict (centeredFundamentalCell4 L))) := hf.aestronglyMeasurable
  have hI := integral_map hP.measurable.aemeasurable hM
  rw [hP.map_eq] at hI
  simp only [f,← torusProjection4_sub,compactTorusHeat4_projection] at hI
  rw [← hI]
  exact (integral_add_right_eq_self (compactTorusHeat4 L t) (-torusProjection4 L y)).trans
    (compactTorusHeat4_mass L ht)

/-- The centered periodic Gaussian retains its Gaussian tail mass,
uniformly in the growing period. -/
theorem rareCentered_periodHeat_tail (L : ℝ) [Fact (0 < L)] {t a R : ℝ}
    (ht : 0 < t) (ha : 0 ≤ a) {y : Coordinates 4} (hy : y ∈ centeredFundamentalCell4 L)
    (hyR : ‖y‖ ≤ R) :
    let C := centeredFundamentalCell4 L
    (∫ x in (C \ Metric.closedBall 0 (R + a)), periodHeat4Real L t (x - y)) ≤
      4 * Real.exp (-(a ^ 2) / (8 * t)) := by
  intro C
  let S := C \ Metric.closedBall (0 : Coordinates 4) (R + a)
  let K := 4 * Real.exp (-(a ^ 2) / (8 * t))
  have hC : MeasurableSet C := centeredFundamentalCell4_measurable L
  have hS : MeasurableSet S := hC.diff Metric.isClosed_closedBall.measurableSet
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hBounds (x : Coordinates 4) (hx : x ∈ S) :
      periodHeat4Real L t (x - y) ≤ K * periodHeat4Real L (2 * t) (x - y) := by
    have hxR : R + a < ‖x‖ := by
      have h := lt_of_not_ge (fun h => hx.2 (Metric.mem_closedBall.mpr h))
      simpa only [dist_zero_right] using h
    have hTri := dist_triangle (torusProjection4 L x) (torusProjection4 L y) 0
    rw [rareCenteredProjection_dist_zero L hx.1,rareCenteredProjection_dist_zero L hy] at hTri
    have hdist : a ≤ dist (torusProjection4 L (x - y)) 0 := by
      rw [torusProjection4_sub,dist_zero_right,← dist_eq_norm]
      linarith only [hTri,hxR,hyR]
    simpa only [compactTorusHeat4_projection] using compactTorusHeat4_tail_density ht ha hdist
  have hu := rareCentered_periodHeat_integrable L ht y
  have h2t : 0 < 2 * t := by positivity
  have hv : IntegrableOn (fun x => K * periodHeat4Real L (2 * t) (x - y)) C volume :=
    (rareCentered_periodHeat_integrable L h2t y).const_mul K
  refine (setIntegral_mono_on (hu.mono_set diff_subset) (hv.mono_set diff_subset) hS hBounds).trans ?_
  refine (integral_mono_measure (Measure.restrict_mono diff_subset le_rfl) (.of_forall fun x =>
    mul_nonneg hK (periodHeat4Real_nonneg _ _ _)) hv).trans_eq ?_
  rw [integral_const_mul,rareCentered_periodHeat_mass L h2t y,mul_one]

end FixedMass
