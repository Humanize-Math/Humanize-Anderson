import Critical.AnnulusFreeTwinBeam
import Critical.AnnulusFreeTwinEntry

noncomputable section
namespace Critical.Tangent.FreeSum.View
open PAM4D MeasureTheory Metric FixedMass Set
open scoped ENNReal FixedMass InnerProductSpace
open Cylindrical.Channel Cylindrical.Local
local instance whirlCellAveragingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 630000
set_option synthInstance.maxHeartbeats 100000

variable {n l : ℕ} [NeZero n] {N θ M g κ B : ℝ} {x : UnitTorus}
    {v : View n N θ} {F : Directions l →L[ℝ] UnitTorusOperator}
    {i j : Cell n} {u : Directions l}
local notation "R₁" => 256*(1+|M|)*Real.log N/(n:ℝ)
local notation "t₀" => 1/(n:ℝ)
local notation "D₁" => Directions l


open Real
private theorem point_charge {D t C d : ℝ}
    (hn : 1 ≤ N) (hu : D * B ≤ N/16)
    (hg : 0 < g) (ht : 0 ≤ t) (hd : 12*log N+κ/128*d ≤ κ*C) :
    D * (g*B*exp (-κ*C)*t) ≤
      (g/N^11 * exp (-(κ/128)*d))/2*t := by
  have hp := zero_lt_one.trans_le hn
  have he : exp (-κ*C) ≤ exp (-(κ/128)*d) / N^12 := by
    rw [le_div_iff₀ (by positivity),show N^12 = exp (12*log N) by
      rw [show (12:ℝ) = (↑(12:ℕ) : ℝ) by norm_num,exp_nat_mul,exp_log hp],←exp_add,exp_le_exp]
    linarith only [hd]
  rw [←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ ht
  calc
    _ = g * (D * B * exp (-κ*C)) := by ring
    _ ≤ g * (N/16 * (exp (-(κ/128)*d) / N^12)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hu he (exp_pos _).le (by positivity)) hg.le
    _ = (g/N^11 * exp (-(κ/128)*d))/16 := by
      field_simp
      ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)



local notation "loc" => M*Real.log N
local notation "PT" => UnitTorus × UnitTorus

theorem Pattern.at_point (h : Pattern v x M g κ B F) (hκ : 0 < κ)
    (hB : 0 ≤ B) (hg : 0 < g) (j : Cell n) (p : PT) (u : Directions l) :
    |v.pointForm (loc) x j p (F u)| ≤ testCost (loc) * (g*B*‖u‖) := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  exact v.pointForm_le _ _ _ _ _ (by positivity) <|
    (h.spatial u _).trans <| mul_le_of_le_one_right (by positivity) <|
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (by positivity)) (by positivity))

theorem far_point (h : Pattern v x M g κ B F) (hκ : 0 < κ)
    (hB : 0 ≤ B) (hn : 1 ≤ N) (hu : testCost (loc) * B ≤ N/16)
    (hg : 0 < g) (hm : 1 ≤ M) (hq : 24 ≤ κ*M)
    (hd : (R₁)/8 < dist (tile x i) (tile x j)) (u : Directions l)
    {p : PT} (hw : p ∈ closure (patch (t₀) (loc) 0)) :
    |v.pointForm (loc) x j p (F (beams l (tile x i) ((R₁)/16) u))| ≤
      (g/N^11 * Real.exp (-(κ/128)*FreeSum.separation x i j))/2 * ‖u‖ := by
  have hp : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have hd' : 256*(1+|M|)*Real.log N/8 ≤ FreeSum.separation x i j := by
    unfold FreeSum.separation
    rw [le_div_iff₀ (by positivity)]
    exact le_trans (le_of_eq (by ring : _ = (R₁)/8)) hd.le
  let T := F (beams l (tile x i) ((R₁)/16) u)
  have hc : Continuous (fun p => v.pointForm (loc) x j p T) := by
    simp only [pointForm_apply]
    exact continuous_const.mul (v.localValue_cont x T j)
  refine closure_minimal ?_ (isClosed_le hc.abs continuous_const) hw
  intro p h₀
  refine (v.pointForm_le _ _ _ p T
    (show 0 ≤ g*B*Real.exp (-κ*FreeSum.separation x i j)*‖u‖ by positivity) ?_).trans
    (point_charge hn hu hg (norm_nonneg u) (far_exponent hκ hm hq hn hd'))
  have h₁ : dist (baseAt x j p).1 (tile x j) < (t₀)/2 := by
    simpa [baseAt] using h₀.1
  exact (h.remote i j hd u _ h₁).trans <| mul_le_of_le_one_right (by positivity) <|
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ.le) (by positivity))
theorem beam_point (h : Pattern v x M g κ B F) (hκ : 0 < κ)
    (hB : 0 ≤ B) (hn : 1 ≤ N) (hu : testCost (loc) * B ≤ N/16)
    (hg : 0 < g) (hm : 1 ≤ M) (hq : 24 ≤ κ*M)
    {p : PT} (hw : p ∈ closure (patch (t₀) (loc) 0))
    (hs : ∀ a, Supported (u a) (closedBall (tile x i) ((R₁)/16))) :
    |v.pointForm (loc) x j p (F (u - beams l (tile x j) ((R₁)/4) u))| ≤
      (g/N^11 * Real.exp (-(κ/128)*FreeSum.separation x i j)) * ‖u‖ := by
  have hn' := zero_lt_one.trans_le hn
  let Q := beams l (tile x j) ((R₁)/4)
  have he : beams l (tile x i) ((R₁)/16) u = u := beams_fix hs
  rcases le_or_gt (dist (tile x i) (tile x j)) ((R₁)/8) with hd|hd
  · have hs' : ∀ a, Supported (u a) (closedBall (tile x j) ((R₁)/4)) := by
      intro a
      filter_upwards [hs a] with y hy
      exact fun he' => hy fun hy' => he' <| mem_closedBall.mpr <|
        (dist_triangle y (tile x i) (tile x j)).trans
          (by linarith only [mem_closedBall.mp hy',hd,dist_nonneg (x:=tile x i) (y:=tile x j)])
    rw [beams_fix hs',sub_self,map_zero]
    rw [map_zero,abs_zero]
    positivity
  have he' : beams l (tile x i) ((R₁)/16) (u - Q u) = u - Q u := by
    have hc := DFunLike.congr_fun (crossed_eq l (tile x i) (tile x j) ((R₁)/16) ((R₁)/4)) u
    simp only [crossBeams,ContinuousLinearMap.comp_apply,he] at hc
    rw [map_sub,he]
    exact congrArg (u - ·) hc
  have hb : ‖u - Q u‖ ≤ 2*‖u‖ := by
    simpa only [two_mul] using (norm_sub_le _ _).trans (add_le_add le_rfl
      ((Q.le_of_opNorm_le (beam_norm _ _ _ ) u).trans (one_mul _).le))
  have ht := far_point h hκ hB hn hu hg hm hq hd (u - Q u) hw
  rw [he'] at ht
  exact ht.trans ((mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring))

end Critical.Tangent.FreeSum.View
