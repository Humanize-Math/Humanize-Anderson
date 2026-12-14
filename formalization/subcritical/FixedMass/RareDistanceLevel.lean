import PAM4D.Heat
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Positive distance levels to closed sets in the maximum-norm
Euclidean chart have zero volume. -/

open Filter Function MeasureTheory Metric PAM4D Set
open scoped ENNReal Pointwise Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000

private theorem rareDistanceLevel_not_density_point
    (A : Set (Coordinates 4)) (hA : IsClosed A) (hNE : A.Nonempty)
    {r : ℝ} (hr : 0 < r) {x : Coordinates 4} (hx : infDist x A = r) :
    ¬ Tendsto (fun t => (volume : Measure (Coordinates 4)) ({z | infDist z A = r} ∩ closedBall x t) /
      volume (closedBall x t)) (𝓝[>] 0) (𝓝 1) := by
  intro hDensity
  obtain ⟨y,hy,hy'⟩ := hA.exists_infDist_eq_dist hNE x
  have hxy : ‖x-y‖ = r := by rw [← dist_eq_norm,← hy',hx]
  let d : Coordinates 4 := r⁻¹ • (y-x)
  let D := ball d (1/2)
  let S : Set (Coordinates 4) := {z | infDist z A = r}
  have hVol : (volume : Measure (Coordinates 4)) D ≠ 0 :=
    (measure_ball_pos volume d (by norm_num : (0 : ℝ) < 1/2)).ne'
  have h := Measure.eventually_nonempty_inter_smul_of_density_one (volume : Measure (Coordinates 4)) S x hDensity
    D isOpen_ball.measurableSet hVol
  have hSmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < r := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)
  have hPos : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi 0 := self_mem_nhdsWithin
  obtain ⟨t,ht,ht',hInter⟩ := (hPos.and (hSmall.and h)).exists
  obtain ⟨z,hz,hzd⟩ := hInter
  rw [singleton_add] at hzd
  obtain ⟨q,hq',hq⟩ := hzd
  obtain ⟨w,hw,rfl⟩ := hq'
  have hqEq : z = x+t • w := hq.symm
  have hDist : ‖w-d‖ < 1/2 := by
    have h := mem_ball.mp hw
    rwa [dist_eq_norm] at h
  have hT : 0 < t := ht
  have hD₁ : 0 ≤ 1 - t/r := sub_nonneg.mpr ((div_le_iff₀ hr).2 (by simpa only [one_mul] using ht'.le))
  have hV : z-y = (1-t/r) • (x-y) + t • (w-d) := by
    have hD : t • d = -(t/r) • (x-y) := by
      dsimp only [d]
      rw [smul_smul,← div_eq_mul_inv,neg_smul,← smul_neg,neg_sub]
    rw [hqEq,sub_smul,one_smul,smul_sub t w d,hD,neg_smul]
    abel
  have hFar : dist z y < r := by
    rw [dist_eq_norm,hV]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hD₁,Real.norm_of_nonneg hT.le,hxy]
    have hBound := mul_lt_mul_of_pos_left hDist hT
    have hAlgebra : (1-t/r)*r = r-t := by field_simp [hr.ne']
    rw [hAlgebra]
    linarith only [hBound,hT]
  have hInf : infDist z A = r := hz
  have hLe : r ≤ dist z y := hInf ▸ infDist_le_dist_of_mem hy
  exact (not_lt_of_ge hLe) hFar

/-- In the actual four-dimensional chart, the open and closed parallel
sets at any positive radius differ only on a null set. -/
theorem rare_measure_infDist_level_zero
    (A : Set (Coordinates 4)) (hA : IsClosed A) {r : ℝ} (hr : 0 < r) :
    (volume : Measure (Coordinates 4)) {x | infDist x A = r} = 0 := by
  by_cases hNE : A.Nonempty
  · let S : Set (Coordinates 4) := {x | infDist x A = r}
    have hS : MeasurableSet S := (continuous_infDist_pt A).measurable (measurableSet_singleton r)
    have hNever : ∀ᵐ _ ∂((volume : Measure (Coordinates 4)).restrict S), False := by
      filter_upwards [Besicovitch.ae_tendsto_measure_inter_div (volume : Measure (Coordinates 4)) S,
        ae_restrict_mem hS] with x hx hx'
      exact rareDistanceLevel_not_density_point A hA hNE hr hx' hx
    have hZero : (volume : Measure (Coordinates 4)).restrict S = 0 := by
      simpa only [ae_eq_bot,Filter.eventually_false_iff_eq_bot] using hNever
    have hApply := congrArg (fun μ : Measure (Coordinates 4) => μ univ) hZero
    simpa [Measure.restrict_apply_univ,S] using hApply
  · rw [not_nonempty_iff_eq_empty.mp hNE]
    have hEmpty : {x : Coordinates 4 | infDist x ∅ = r} = ∅ := by
      ext x
      simp [infDist_empty,hr.ne',Ne.symm hr.ne']
    rw [hEmpty,measure_empty]

end FixedMass
