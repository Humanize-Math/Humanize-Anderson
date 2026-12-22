import Critical.ResetCells
import Critical.SeedVolume

/-! Average a ball estimate at a possibly sample-dependent microscopic
radius over its centres. The larger ball can be chosen independently
of this radius. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 420000
local notation "ν" => (volume : Measure UnitTorus)

open Metric

theorem enlarge {s w A : ℝ} (u : UnitTorusL2) (hs : 0 < s) (hu : s ≤ 1/2)
    (hl : s ≤ 24*w) (hp : 0 < w) (hA : 0 ≤ A)
    (h : ∀ x, (∫ y in ball x s, ‖u y‖^2 ∂ν) ≤ s^4*A) (x : UnitTorus) :
    (∫ y in ball x w, ‖u y‖^2 ∂ν) ≤ (25*w)^4*A := by
  let X := ball x (25*w)
  let Y := ball x w
  let F (z y : UnitTorus) := (ball z s).indicator (fun y => ‖u y‖^2) y
  have hm : MeasurableSet {p : UnitTorus × UnitTorus | dist p.2 p.1 < s} :=
    measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const
  have hi : Integrable (Function.uncurry F) (((ν).restrict X).prod ((ν).restrict Y)) := by
    have hu' : Integrable (fun y => ‖u y‖^2) ((ν).restrict Y) :=
      (Lp.memLp u).norm.integrable_sq.integrableOn
    have hf : Integrable (fun z : UnitTorus × UnitTorus => ‖u z.2‖^2)
        (((ν).restrict X).prod ((ν).restrict Y)) := by
      simpa only [one_mul] using (integrable_const (μ := (ν).restrict X) (1:ℝ)).mul_prod hu'
    exact hf.indicator hm
  have hlower (y : UnitTorus) (hy : y ∈ Y) :
      (∫ z in X, F z y ∂ν) = (2*s)^4*‖u y‖^2 := by
    have he : (fun z => F z y) = (ball y s).indicator (fun _ => ‖u y‖^2) := by
      funext z
      simp only [F,indicator,mem_ball,dist_comm y z]
    have hsub : ball y s ⊆ X := by
      intro z hz
      exact (dist_triangle z y x).trans_lt (by linarith only [mem_ball.mp hy,mem_ball.mp hz,hl])
    rw [he,integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul,
      Measure.real,Measure.restrict_apply measurableSet_ball,inter_eq_left.mpr hsub,← Measure.real,
      ball_small y hs hu]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (2*s)^4 by positivity)
  rw [← integral_const_mul]
  calc
    _ = ∫ y in Y, ∫ z in X, F z y ∂ν ∂ν :=
      integral_congr_ae (by filter_upwards [ae_restrict_mem (show MeasurableSet Y from
        measurableSet_ball)] with y hy; exact (hlower y hy).symm)
    _ = ∫ z in X, ∫ y in Y, F z y ∂ν ∂ν := (integral_integral_swap hi).symm
    _ ≤ ∫ _z in X, s^4*A ∂ν := by
      apply integral_mono hi.integral_prod_left (integrable_const _)
      intro z
      have hf : Integrable (F z) ν :=
        (Lp.memLp u).norm.integrable_sq.indicator measurableSet_ball
      refine (setIntegral_le_integral hf (.of_forall fun y =>
        indicator_nonneg (fun _ _ => sq_nonneg _) y)).trans ?_
      unfold F
      rw [integral_indicator measurableSet_ball]
      exact h z
    _ ≤ _ := by
      rw [setIntegral_const,smul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (ball_upper x (show 0 < 25*w by positivity))
        (mul_nonneg (by positivity) hA)).trans_eq (by ring)

end Critical.Shield.Reset
