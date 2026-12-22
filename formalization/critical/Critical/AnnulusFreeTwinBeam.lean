import Critical.AnnulusFreeMissingPlane
import Critical.AnnulusFreeApertureCommutation

noncomputable section
namespace Critical.Tangent.FreeSum.View
open PAM4D MeasureTheory Metric FixedMass Set
open scoped ENNReal FixedMass InnerProductSpace
open Cylindrical.Channel Cylindrical.Local
local instance whirlCellFineCoverFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 630000
set_option synthInstance.maxHeartbeats 100000

variable {n l : ℕ} [NeZero n] {N θ M g κ B : ℝ} {x : UnitTorus}
    {v : View n N θ} {F : Directions l →L[ℝ] UnitTorusOperator}
    {i j : Cell n} {u : Directions l}
local notation "R₁" => 256*(1+|M|)*Real.log N/(n:ℝ)
local notation "t₀" => 1/(n:ℝ)
local notation "D₁" => Directions l

theorem far_stripe (h : Pattern v x M g κ B F) (hκ : 0 < κ)
    (hB : 0 ≤ B) (hn : 1 ≤ N) (hu : decayVolume hκ * B ≤ N/16)
    (hg : 0 < g) (hm : 1 ≤ M) (hq : 24 ≤ κ*M)
    (hd : (R₁)/8 < dist (tile x i) (tile x j)) (u : Directions l) :
    |v.cellMean (M*Real.log N) x (F (beams l (tile x i) ((R₁)/16) u)) j| ≤
      (g/N^11 * Real.exp (-(κ/128)*FreeSum.separation x i j))/2 * ‖u‖ := by
  have hp : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have hd' : 256*(1+|M|)*Real.log N/8 ≤ FreeSum.separation x i j := by
    unfold FreeSum.separation
    rw [le_div_iff₀ (by positivity)]
    exact le_trans (le_of_eq (by ring : _ = (R₁)/8)) hd.le
  exact (v.cell_stripe _ _ _ (M*Real.log N) hκ
    (show 0 ≤ g*B*Real.exp (-κ*FreeSum.separation x i j)*‖u‖ by positivity)
    (h.remote i j hd u)).trans
    (gradient_charge hκ hB hn hu hg (norm_nonneg u) (far_exponent hκ hm hq hn hd'))

theorem beam_stripe (h : Pattern v x M g κ B F) (hκ : 0 < κ)
    (hB : 0 ≤ B) (hn : 1 ≤ N) (hu : decayVolume hκ * B ≤ N/16)
    (hg : 0 < g) (hm : 1 ≤ M) (hq : 24 ≤ κ*M)
    (hs : ∀ a, Supported (u a) (closedBall (tile x i) ((R₁)/16))) :
    |v.cellMean (M*Real.log N) x (F (u - beams l (tile x j) ((R₁)/4) u)) j| ≤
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
    have hz : v.cellMean (M*Real.log N) x 0 j = 0 := by
      simp [cellMean,localValue,kernel,physicalHeatSmoothedKernel]
    rw [hz,abs_zero]
    positivity
  have he' : beams l (tile x i) ((R₁)/16) (u - Q u) = u - Q u := by
    have hc := DFunLike.congr_fun (crossed_eq l (tile x i) (tile x j) ((R₁)/16) ((R₁)/4)) u
    simp only [crossBeams,ContinuousLinearMap.comp_apply,he] at hc
    rw [map_sub,he]
    exact congrArg (u - ·) hc
  have hb : ‖u - Q u‖ ≤ 2*‖u‖ := by
    simpa only [two_mul] using (norm_sub_le _ _).trans (add_le_add le_rfl
      ((Q.le_of_opNorm_le (beam_norm _ _ _ ) u).trans (one_mul _).le))
  have ht := far_stripe h hκ hB hn hu hg hm hq hd (u - Q u)
  rw [he'] at ht
  exact ht.trans ((mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring))

end Critical.Tangent.FreeSum.View
