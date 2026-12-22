import Critical.JointHighProbe
import Critical.JointOffModulus
import Critical.AlarmConjugate
import Critical.AlarmScalePeel
import FixedMass.RareOrdinaryPointLimit

/-! Compact lifts relative to the first heat endpoint and continuity at
the moving second endpoint, at the actual peeling time. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Filter Set Function
open scoped FixedMass InnerProductSpace ContinuousMap Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000

namespace Point.High
open Mass Force OffBall.Source Seed

theorem lifts {w : ℕ → ℝ} (hw : ∀ n, 0 < w n)
    (u v : ℕ → UnitTorus) {C : ℝ} (hc : ∀ᶠ n in atTop, dist (u n) (v n)/w n ≤ C) :
    ∃ (θ : ℕ → ℕ) (y : Coordinates 4), StrictMono θ ∧
      Tendsto (fun n => dist (u (θ n)) (v (θ n))/w (θ n)) atTop (𝓝 (dist 0 y)) ∧
      Tendsto (fun n => dist (site (w (θ n)) (u (θ n)) y) (v (θ n))/w (θ n))
        atTop (𝓝 0) := by
  obtain ⟨θ,_,y,hθ,_,_,_,hy⟩ :=
    exists_rareOrdinaryPoint_lift_subsequence w hw u u v (C := 0)
      (hc.mono fun n hn => ⟨by rw [dist_self,zero_mul],hn⟩)
  refine ⟨θ,y,hθ,?_,?_⟩
  · rw [dist_zero_left]
    exact hy.norm.congr fun n =>
      (norm_rareCandidateLift_sub_eq (hw _) _ _).trans (congrArg (· / w (θ n)) (dist_comm _ _))
  have hz := (tendsto_const_nhds (x := y)).dist hy
  rw [dist_self] at hz
  refine squeeze_zero (fun n => div_nonneg dist_nonneg (hw _).le) (fun n => ?_) hz
  have hh := dist_rareRoughCellProjection_le (hw (θ n)).le (u (θ n)) y
    (rareCandidateLift (w (θ n)) (v (θ n)-u (θ n)))
  rw [rareRoughCellProjection_lift (hw _),mul_comm] at hh
  exact (div_le_iff₀ (hw _)).mpr hh

theorem site_zero (w : ℝ) (u : UnitTorus) : site w u 0 = u := by
  rw [site,smul_zero,show torusProjection4 1 0 = 0 by ext i; simp [torusProjection4],add_zero]

theorem moving {x : ℕ → ℝ} {D : ℝ} {V : ℕ → UnitTorusOperator}
    {u v : ℕ → UnitTorus} {y : Coordinates 4}
    (hy : Tendsto (fun n => dist (site (Real.exp (x n)) (u n) y) (v n)/Real.exp (x n))
      atTop (𝓝 0))
    (hs : ∀ᶠ n in atTop, Smooth (peeling (x n)) (Real.exp (x n)) D (V n))
    (hr : ∀ n, PreservesReal (V n))
    {a : ℝ} (hl : Tendsto (fun n =>
      (Real.exp (x n))^6*(physicalHeatSmoothedKernel (peeling (x n)) (V n)
        (site (Real.exp (x n)) (u n) 0,site (Real.exp (x n)) (u n) y)).re)
      atTop (𝓝 a)) :
    Tendsto (fun n => (Real.exp (x n))^6*
      ‖physicalHeatSmoothedKernel (peeling (x n)) (V n) (u n,v n)‖) atTop (𝓝 |a|) := by
  have hd := hy.const_mul D
  rw [mul_zero] at hd
  refine hl.abs.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hd)
  filter_upwards [hs,hy.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with n hn hm
  let w := Real.exp (x n)
  have hw : 0 < w := Real.exp_pos _
  let b := site w (u n) y
  have hb : dist b (v n) ≤ w := by simpa only [one_mul] using (div_le_iff₀ hw).mp hm.le
  let Q := physicalHeatSmoothedKernel (peeling (x n)) (V n)
  have he : ‖Q (u n,b)‖ = |(Q (u n,b)).re| :=
    (congrArg norm (physicalHeatSmoothedKernel_real_of_conjugation (peeling (x n))
      _ (hr n) (u n) b).symm).trans (by rw [Complex.norm_real,Real.norm_eq_abs])
  have ht := hn (u n) b (u n) (v n) (by rw [dist_self]; exact hw.le) hb
  simp only [dist_self,zero_div,zero_add] at ht
  rw [site_zero,abs_mul,abs_of_nonneg (pow_nonneg hw.le _),← he,dist_comm,dist_eq_norm,
    ← mul_sub,norm_mul,Real.norm_of_nonneg (pow_nonneg hw.le _)]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hw.le 6)) ht
  have hn := dist_norm_norm_le (Q (u n,v n)) (Q (u n,b))
  rw [dist_eq_norm] at hn
  exact hn

end Point.High
end Critical.Shield.Alarm
