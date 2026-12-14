import FixedMass.RareHeatSchur
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! From the fine marked cell bound to a coarser Morrey cell. -/

open Filter Function MeasureTheory Metric PAM4D Set
open scoped ENNReal FixedMass Topology

namespace FixedMass
noncomputable section

set_option maxHeartbeats 3200000 in
/-- Integrating the radius-r cell bound over centers in the enlarged ball
controls the mass inside a ball of any nonnegative radius. -/
theorem rareL2_closedBall_mass_le_of_fine_cells (v : EuclideanRealL2) {r C : ℝ} (hr : 0 < r)
    (hC : ∀ z : Coordinates 4, (∫ y in closedBall z r,(v y)^2) ≤ C*r^4)
    (x : Coordinates 4) {R : ℝ} (hR : 0 ≤ R) :
    (∫ y in closedBall x R,(v y)^2) ≤ C*(R+r)^4 := by
  let μ : Measure (Coordinates 4) := volume
  let F := closedBall x (R+r)
  let E := closedBall x R
  let ν := μ.restrict F
  have hE : MeasurableSet E := isClosed_closedBall.measurableSet
  letI : IsFiniteMeasure ν :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  let g (y : Coordinates 4) := (v y)^2
  have hg : Integrable g μ := by
    simpa only [g,pow_two] using (Lp.memLp v).integrable_mul (Lp.memLp v)
  let D : Set (Coordinates 4 × Coordinates 4) := {p | dist p.1 p.2 ≤ r}
  have hD : MeasurableSet D := (isClosed_le (continuous_fst.dist continuous_snd) continuous_const).measurableSet
  let G := D.indicator (fun p => g p.2)
  have hG : Integrable G (ν.prod μ) := by
    have hInt : Integrable (fun p : Coordinates 4 × Coordinates 4 => g p.2) (ν.prod μ) := by
      simpa only [one_mul] using (integrable_const (1 : ℝ) (μ := ν)).mul_prod hg
    exact hInt.indicator hD
  have hG₀ (z y : Coordinates 4) : 0 ≤ G (z,y) :=
    indicator_nonneg (fun _ _ => sq_nonneg _) _
  have hGleft (z : Coordinates 4) :
      (∫ y, G (z,y) ∂μ) = ∫ y in closedBall z r,g y ∂μ := by
    rw [← integral_indicator isClosed_closedBall.measurableSet]
    apply integral_congr_ae
    refine .of_forall fun y => ?_
    change G (z,y) = (closedBall z r).indicator g y
    have hy : (z,y) ∈ D ↔ y ∈ closedBall z r := by
      change dist z y ≤ r ↔ dist y z ≤ r
      rw [dist_comm z y]
    by_cases h : y ∈ closedBall z r
    · rw [show G (z,y) = g y from indicator_of_mem (hy.mpr h) _,indicator_of_mem h]
    · rw [show G (z,y) = 0 from indicator_of_not_mem (mt hy.mp h) _,indicator_of_not_mem h]
  have hGright (y : Coordinates 4) :
      (∫ z, G (z,y) ∂ν) = ν.real (closedBall y r)*g y := by
    calc
      _ = ∫ z, (closedBall y r).indicator (fun _ => g y) z ∂ν := by
        apply integral_congr_ae
        refine .of_forall fun z => ?_
        change G (z,y) = (closedBall y r).indicator (fun _ => g y) z
        have hzy : (z,y) ∈ D ↔ z ∈ closedBall y r := Iff.rfl
        by_cases h : z ∈ closedBall y r
        · rw [show G (z,y) = g y from indicator_of_mem (hzy.mpr h) _,indicator_of_mem h]
        · rw [show G (z,y) = 0 from indicator_of_not_mem (mt hzy.mp h) _,indicator_of_not_mem h]
      _ = ∫ z in closedBall y r,g y ∂ν := integral_indicator isClosed_closedBall.measurableSet
      _ = _ := by rw [setIntegral_const,smul_eq_mul]
  let V := μ.real (closedBall (0 : Coordinates 4) 1)
  have hV : 0 < V := ENNReal.toReal_pos (measure_closedBall_pos μ (0 : Coordinates 4) zero_lt_one).ne'
    measure_closedBall_lt_top.ne
  have hMeasure (z : Coordinates 4) {s : ℝ} (hs : 0 ≤ s) : μ.real (closedBall z s) = s^4*V := by
    have hdim : Module.finrank ℝ (Coordinates 4) = 4 := by
      change Module.finrank ℝ (Fin 4 → ℝ) = 4
      rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
    change (μ (closedBall z s)).toReal = _
    rw [Measure.addHaar_closedBall' μ z hs,hdim,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hs _)]
    rfl
  have hLower : r^4*V*(∫ y in E,g y ∂μ) ≤ ∫ y,∫ z,G (z,y) ∂ν ∂μ := by
    rw [← integral_const_mul,← integral_indicator hE]
    refine integral_mono ((hg.const_mul _).indicator hE) hG.integral_prod_right ?_
    intro y
    change E.indicator (fun x => r^4*V*g x) y ≤ ∫ z,G (z,y) ∂ν
    by_cases hy : y ∈ E
    · have hSub : closedBall y r ⊆ F := by
        intro z hz
        exact mem_closedBall.mpr ((dist_triangle z y x).trans
          ((add_le_add (mem_closedBall.mp hz) (mem_closedBall.mp hy)).trans_eq (add_comm _ _)))
      rw [indicator_of_mem hy,hGright]
      have hVol : ν.real (closedBall y r) = r^4*V := by
        change (μ.restrict F (closedBall y r)).toReal = _
        rw [Measure.restrict_apply isClosed_closedBall.measurableSet,inter_eq_left.mpr hSub]
        exact hMeasure y hr.le
      rw [hVol]
    · rw [indicator_of_not_mem hy]
      exact integral_nonneg fun z => hG₀ z y
  have hUpper : (∫ z,∫ y,G (z,y) ∂μ ∂ν) ≤ μ.real F*(C*r^4) := by
    have hB := integral_mono hG.integral_prod_left (integrable_const (C*r^4) (μ := ν))
      fun z => (hGleft z).le.trans (hC z)
    rw [integral_const,smul_eq_mul] at hB
    have hVol : ν.real univ = μ.real F := by
      simp only [ν,Measure.real_def,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    rwa [hVol] at hB
  have hPos : 0 < r^4*V := mul_pos (pow_pos hr _) hV
  have hBound : r^4*V*(∫ y in E,g y ∂μ) ≤ r^4*V*(C*(R+r)^4) := by
    calc
      _ ≤ ∫ y,∫ z,G (z,y) ∂ν ∂μ := hLower
      _ = ∫ z,∫ y,G (z,y) ∂μ ∂ν :=
        (integral_integral_swap (f := fun z y => G (z,y)) hG).symm
      _ ≤ μ.real F*(C*r^4) := hUpper
      _ = _ := by
        rw [show μ.real F = (R+r)^4*V from hMeasure x (add_nonneg hR hr.le)]
        ring
  exact le_of_mul_le_mul_left hBound hPos

end
end FixedMass
