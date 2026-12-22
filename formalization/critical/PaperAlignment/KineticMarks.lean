import PaperAlignment.KineticMarkedState
import Critical.AlarmByMasks

/-! Resolve the earlier marks in the limiting metric of the original realization. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Seed Shield.Alarm.Series
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance movingMarksBaseUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3100



variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {e V : EuclideanRealL2} {J : ℝ}

variable {F : KineticMatrix} (h : F.det ≠ 0) (x : Series v z)

theorem correction_bound {σ : ℝ} (hs : 0 < σ) : ‖correction h hs‖ ≤ σ⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hs.le) fun f => ?_
  rw [correction,revert_apply,LinearIsometryEquiv.norm_map]
  simpa only [LinearIsometryEquiv.norm_map] using
    (rareEuclideanCorrection hs).le_of_opNorm_le (rareEuclideanCorrection_norm_le hs) (unitary h f)

theorem marked_norm (f : EuclideanRealL2) (j : ℕ) :
    Tendsto (fun n => ‖pastLift h x f (j,n)‖) atTop (𝓝 (Real.sqrt (earlierMark h x f j))) := by
  have ht : Tendsto (fun n => ‖pastLift h x f (j,n)‖^2) atTop (𝓝 (earlierMark h x f j)) :=
    (x.limits (j+1)).marked (earlierInput h x f j)
  simpa only [Real.sqrt_sq (norm_nonneg _)] using ht.sqrt

theorem mark_nonneg (f : EuclideanRealL2) (j : ℕ) : 0 ≤ earlierMark h x f j :=
  ge_of_tendsto' ((x.limits (j+1)).marked (earlierInput h x f j)) fun _ => sq_nonneg _

theorem mark_change (hj : Tendsto (fun n => (v n).j) atTop atTop)
    (f g : EuclideanRealL2) (j : ℕ) :
    |Real.sqrt (earlierMark h x f j) - Real.sqrt (earlierMark h x g j)| ≤ (10*q.setup.δ)⁻¹ * ‖f-g‖ := by
  let D := 10*q.setup.δ
  let r n := ((x.track n).level (j+1)).s/(v n).time
  have hd : 0 < D := mul_pos (by norm_num) q.setup.pos
  have ht : Tendsto (fun n => r n/D * ((x.scale j)⁻¹ * ‖f-g‖)) atTop
      (𝓝 (D⁻¹ * ‖f-g‖)) := by
    have hh := x.positive j
    convert ((x.ratio hj j).div_const D).mul_const ((x.scale j)⁻¹ * ‖f-g‖) using 2
    field_simp
    ring
  refine le_of_tendsto_of_tendsto' (((marked_norm h x f j).sub (marked_norm h x g j)).abs)
    ht fun n => ?_
  let y := (x.track n).level (j+1)
  refine (abs_norm_sub_norm_le _ _).trans ?_
  change ‖y.output (correction h (x.positive j) f) -
    y.output (correction h (x.positive j) g)‖ ≤ _
  rw [← map_sub,← map_sub]
  refine (y.bound_ratio hd _).trans (mul_le_mul_of_nonneg_left ?_
    (div_pos (div_pos y.stage.pos (windows v z n).pos) hd).le)
  exact ((correction h (x.positive j)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (correction_bound h _) (norm_nonneg _))


variable {x} (a : x.Marked J)

theorem cube_compact (hr : ∀ n, (v n).p.Origin W φ L B)
    (hj : Tendsto (fun n => (v n).j) atTop atTop)
    (hp : Tendsto (fun n => (windows v z n).L) atTop atTop)
    (hg : CubeMatrices F v) (k : RareWeakPDETest) :
    Tendsto (fun j => Real.sqrt (earlierMark h x k.asLp j)) atTop
      (𝓝 (Real.sqrt a.μ * ‖k.asLp‖)) := by
  have hat : Tendsto (fun p => ‖x.perturbed a.pos k.asLp p‖) rareIteratedLimit
      (𝓝 (Real.sqrt a.μ * ‖k.asLp‖)) := by
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul a.nonnegative]
      using (a.tests k).sqrt
  have hh : Tendsto (fun p => ‖pastLift h x k.asLp p‖) rareIteratedLimit
      (𝓝 (Real.sqrt a.μ * ‖k.asLp‖)) := by
    refine hat.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun p => ?_)
      (show Tendsto (fun p => ‖x.perturbed a.pos k.asLp p-pastLift h x k.asLp p‖)
        rareIteratedLimit (𝓝 0) by simpa using (state_limit h x hr hj hp hg a.pos k).norm))
    rw [Real.dist_eq]
    exact abs_norm_sub_norm_le _ _
  exact iterated_outer (marked_norm h x k.asLp) hh

theorem cube_dense (hr : ∀ n, (v n).p.Origin W φ L B)
    (hj : Tendsto (fun n => (v n).j) atTop atTop)
    (hp : Tendsto (fun n => (windows v z n).L) atTop atTop)
    (hg : CubeMatrices F v) (f : EuclideanRealL2) :
    Tendsto (fun j => Real.sqrt (earlierMark h x f j)) atTop (𝓝 (Real.sqrt a.μ * ‖f‖)) := by
  let C := (10*q.setup.δ)⁻¹
  have hc : 0 < C := inv_pos.mpr (mul_pos (by norm_num) q.setup.pos)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hd : 0 < C + Real.sqrt a.μ := add_pos_of_pos_of_nonneg hc (Real.sqrt_nonneg _)
  obtain ⟨k,hk⟩ := denseRange_rareWeakPDETest_asLp.exists_dist_lt f
    (div_pos (half_pos hε) hd)
  rw [dist_eq_norm,lt_div_iff₀ hd,mul_comm,add_mul] at hk
  filter_upwards [Metric.tendsto_nhds.mp (cube_compact h a hr hj hp hg k) _ (half_pos hε)] with j hj'
  have hu : dist (Real.sqrt (earlierMark h x f j)) (Real.sqrt (earlierMark h x k.asLp j)) ≤
      C * ‖f-k.asLp‖ := by
    rw [Real.dist_eq]
    exact mark_change h x hj f k.asLp j
  have hv : dist (Real.sqrt a.μ * ‖k.asLp‖) (Real.sqrt a.μ * ‖f‖) ≤
      Real.sqrt a.μ * ‖f-k.asLp‖ := by
    rw [dist_comm,Real.dist_eq,← mul_sub,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (Real.sqrt_nonneg _)
  have he := dist_triangle (Real.sqrt (earlierMark h x f j)) (Real.sqrt (earlierMark h x k.asLp j))
    (Real.sqrt a.μ * ‖f‖)
  have he' := dist_triangle (Real.sqrt (earlierMark h x k.asLp j)) (Real.sqrt a.μ * ‖k.asLp‖)
    (Real.sqrt a.μ * ‖f‖)
  linarith only [hu,hv,he,he',hj',hk]

theorem cube_limit (hr : ∀ n, (v n).p.Origin W φ L B)
    (hj : Tendsto (fun n => (v n).j) atTop atTop)
    (hp : Tendsto (fun n => (windows v z n).L) atTop atTop)
    (hg : CubeMatrices F v) (f : EuclideanRealL2) :
    Tendsto (earlierMark h x f) atTop (𝓝 (a.μ * ‖f‖^2)) := by
  have he := (cube_dense h a hr hj hp hg f).pow 2
  simp only [Real.sq_sqrt (mark_nonneg h x f _),mul_pow,Real.sq_sqrt a.nonnegative] at he
  exact he


end Critical.Modes.Anisotropic
