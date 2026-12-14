import FixedMass.RareHeatTail
import FixedMass.RareSpatialDilation
import FixedMass.RareMarkedChartRestriction

/-! Fixed centered Euclidean balls and their actual images in the
unit-torus resolvent estimates. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 850000

theorem rareCenteredRepresentative_mem (L : ℝ) [Fact (0 < L)] (z : PAMTorus L) :
    rareCenteredRepresentative L z ∈ centeredFundamentalCell4 L := by
  intro i _
  have hi := ((AddCircle.measurableEquivIco L (-L/2)) (z i)).2
  refine ⟨hi.1,?_⟩
  have h := hi.2
  change rareCenteredRepresentative L z i < -L/2+L at h
  change rareCenteredRepresentative L z i < L/2
  linarith only [h]

theorem rareCenteredRepresentative_dilation (L : ℝ) [Fact (0 < L)] (z : PAMTorus L) :
    rareCenteredRepresentative 1 (rareTorusDilation L z) = L⁻¹ • rareCenteredRepresentative L z := by
  have hL : 0 < L := Fact.out
  let x := rareCenteredRepresentative L z
  have hx : x ∈ centeredFundamentalCell4 L := rareCenteredRepresentative_mem L z
  have hCell : L⁻¹ • x ∈ centeredFundamentalCell4 1 := by
    intro i hi
    have h := hx i hi
    change -(1:ℝ)/2 ≤ L⁻¹*x i ∧ L⁻¹*x i < 1/2
    have hEq : L⁻¹*(L/2) = 1/2 := by rw [← mul_div_assoc,mul_comm L⁻¹ L,mul_inv_cancel₀ hL.ne']
    constructor
    · have h' := mul_le_mul_of_nonneg_left h.1 (inv_pos.mpr hL).le
      rw [neg_div,mul_neg,hEq] at h'
      simpa only [neg_div] using h'
    · exact (mul_lt_mul_of_pos_left h.2 (inv_pos.mpr hL)).trans_eq hEq
  rw [← rareCenteredRepresentative_projection 1 hCell,← rareTorusDilation_projection,
    torusProjection4_rareCenteredRepresentative]

theorem rareTorusDilation_dist_zero (L : ℝ) [Fact (0 < L)] (z : PAMTorus L) :
    dist (rareTorusDilation L z) 0 = L⁻¹*‖rareCenteredRepresentative L z‖ := by
  have hL : 0 < L := Fact.out
  have h := rareCenteredProjection_dist_zero 1 (rareCenteredRepresentative_mem 1 (rareTorusDilation L z))
  rw [torusProjection4_rareCenteredRepresentative,rareCenteredRepresentative_dilation,
    norm_smul,Real.norm_of_nonneg (inv_pos.mpr hL).le] at h
  exact h

theorem rareTorusDilation_closedBall_origin_iff (L : ℝ) [Fact (0 < L)] (z : PAMTorus L) (M : ℝ) :
    rareTorusDilation L z ∈ Metric.closedBall 0 (L⁻¹*M) ↔ ‖rareCenteredRepresentative L z‖ ≤ M := by
  have hL : 0 < L := Fact.out
  rw [Metric.mem_closedBall,rareTorusDilation_dist_zero,mul_le_mul_left (inv_pos.mpr hL)]

theorem rareTorusUnscaling_restriction_support (L : ℝ) [Fact (0 < L)]
    (f : EuclideanRealL2) {M : ℝ}
    (hf : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), x ∉ Metric.closedBall 0 M → f x = 0) :
    ∀ᵐ z ∂(volume : Measure UnitTorus), z ∉ Metric.closedBall 0 (L⁻¹*M) →
      (rareTorusRescaling L).symm (rareCenteredComplexRestriction L f) z = 0 := by
  have hL : 0 < L := Fact.out
  let g := (rareTorusRescaling L).symm (rareCenteredComplexRestriction L f)
  let D := rareTorusDilation L
  let E := Metric.closedBall (0 : UnitTorus) (L⁻¹*M)
  have hE : MeasurableSet {z : UnitTorus | z ∉ E → g z = 0} := by
    rw [show {z : UnitTorus | z ∉ E → g z = 0} = E ∪ g ⁻¹' ({0} : Set ℂ) by
      ext z
      by_cases hz : z ∈ E <;> simp [hz]]
    exact Metric.isClosed_closedBall.measurableSet.union
      ((Lp.stronglyMeasurable g).measurable (measurableSet_singleton _))
  have hP := rareCenteredRepresentative_measurePreserving L
  have hQ : Measure.QuasiMeasurePreserving (rareCenteredRepresentative L) (volume : Measure (PAMTorus L))
      (volume : Measure (Coordinates 4)) := by
    refine ⟨hP.measurable,?_⟩
    rw [hP.map_eq]
    exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hMP := rareTorusDilation_measurePreserving L
  change ∀ᵐ z ∂(volume : Measure UnitTorus), z ∉ E → g z = 0
  apply (Measure.ae_smul_measure_iff (ENNReal.ofReal_pos.mpr (pow_pos hL 4)).ne').1
  rw [← hMP.map_eq,ae_map_iff hMP.measurable.aemeasurable hE]
  have hJ := rareTorusRescaling_coe L g
  dsimp only [g] at hJ
  rw [LinearIsometryEquiv.apply_symm_apply] at hJ
  filter_upwards [hQ.ae hf,rareCenteredComplexRestriction_coe L f,hJ] with z hz hR hJz hzE
  have hzM : rareCenteredRepresentative L z ∉ Metric.closedBall 0 M := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using
      (mt (rareTorusDilation_closedBall_origin_iff L z M).2 hzE)
  have h₀ : (f (rareCenteredRepresentative L z) : ℂ) = 0 := by rw [hz hzM,Complex.ofReal_zero]
  change rareCenteredComplexRestriction L f z = ((L⁻¹ ^ 2 : ℝ) : ℂ)*g (D z) at hJz
  rw [hR,h₀,eq_comm] at hJz
  exact (mul_eq_zero.mp hJz).resolve_left (Complex.ofReal_ne_zero.mpr
    (pow_ne_zero _ (inv_ne_zero hL.ne')))

end FixedMass
