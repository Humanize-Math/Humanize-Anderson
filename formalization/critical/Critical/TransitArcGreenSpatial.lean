import Critical.TransitArcGreenForm

noncomputable section
namespace Critical.Tangent.FreeSum.View
open PAM4D MeasureTheory Metric FixedMass Set
open scoped ENNReal FixedMass InnerProductSpace
open Cylindrical.Channel Cylindrical.Local
local instance arcGreenSpatialFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 630000
set_option synthInstance.maxHeartbeats 100000

variable {n l : ℕ} [NeZero n] {N θ M g κ B δ : ℝ} {x : UnitTorus}
    {v : View n N θ} {F : Directions l →L[ℝ] UnitTorusOperator}
    {i j : Cell n} {u : Directions l}
local notation "R₁" => 256*(1+|M|)*Real.log N/(n:ℝ)
local notation "t₀" => 1/(n:ℝ)
local notation "D₁" => Directions l


open Real
private theorem outside_charge {D t C d : ℝ}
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

theorem Pattern.outside (h : Pattern v x M g κ B F) (hκ : 0 < κ)
    (hB : 0 ≤ B) (hg : 0 < g) (p : PT) (u : Directions l)
    (hdist : Real.exp (-κ*(dist p.1 p.2/(t₀))) ≤ δ) :
    |v.greenForm p (F u)| ≤ g*δ*B*‖u‖ := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  apply greenForm_bound
  have he : Real.exp (-(2*κ)*(dist p.1 p.2/(t₀))) ≤ δ :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hκ]) (by positivity))).trans hdist
  exact (h.spatial u p).trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring))

theorem closure_tile (n : ℕ) [NeZero n] (x y : UnitTorus) :
    ∃ i : Cell n, y ∈ closure (ball (tile x i) ((1/(n:ℝ))/2)) := by
  let S := fun i : Cell n => ball (tile x i) ((1/(n:ℝ))/2)
  have he : ∀ᵐ z ∂(volume : Measure UnitTorus), z ∈ ⋃ i, closure (S i) := by
    filter_upwards [cells_ae (n:=n) x] with z hz
    obtain ⟨i,hi⟩ := hz
    exact mem_iUnion.mpr ⟨i,subset_closure hi⟩
  have hc : IsClosed (⋃ i, closure (S i)) := isClosed_iUnion_of_finite fun _ => isClosed_closure
  have hm := Measure.dense_of_ae he y
  change y ∈ closure (⋃ i, closure (S i)) at hm
  rw [hc.closure_eq] at hm
  exact mem_iUnion.mp hm

theorem outside_far (h : Pattern v x M g κ B F) (hκ : 0 < κ)
    (hB : 0 ≤ B) (hn : 1 ≤ N) (hu : B ≤ N/16)
    (hg : 0 < g) (hm : 1 ≤ M) (hq : 24 ≤ κ*M)
    (hd : (R₁)/8 < dist (tile x i) (tile x j)) (u : Directions l)
    {p : PT} (hw : p.1 ∈ closure (ball (tile x j) ((t₀)/2)))
    (hδ : 0 < δ) (hdist : Real.exp (-κ*(dist p.1 p.2/(t₀))) ≤ δ) :
    |v.greenForm p (F (beams l (tile x i) ((R₁)/16) u))| ≤
      (g*δ/N^11 * Real.exp (-(κ/128)*FreeSum.separation x i j))/2 * ‖u‖ := by
  have hp : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have hd' : 256*(1+|M|)*Real.log N/8 ≤ FreeSum.separation x i j := by
    unfold FreeSum.separation
    rw [le_div_iff₀ (by positivity)]
    exact le_trans (le_of_eq (by ring : _ = (R₁)/8)) hd.le
  refine (greenForm_bound p _ (a:=g*δ*B*Real.exp (-κ*FreeSum.separation x i j)*‖u‖) ?_).trans ?_
  · let T := F (beams l (tile x i) ((R₁)/16) u)
    let L := g*B*Real.exp (-κ*FreeSum.separation x i j)*‖u‖/(t₀)^6
    have hc : Continuous (fun y : UnitTorus => (v.kernel T (y,p.2)).re) :=
      Complex.continuous_re.comp ((v.kernel_cont T).comp (continuous_id.prodMk continuous_const))
    have hr : Continuous (fun y : UnitTorus => L*Real.exp (-κ*(dist y p.2/(t₀)))) := by
      fun_prop
    have he : |(v.kernel T p).re| ≤ L*Real.exp (-κ*(dist p.1 p.2/(t₀))) :=
      closure_minimal (fun y hy => h.remote i j hd u (y,p.2) (mem_ball.mp hy))
        (isClosed_le hc.abs hr) hw
    unfold L at he
    refine he.trans ?_
    exact (mul_le_mul_of_nonneg_left hdist (by positivity)).trans_eq (by ring)
  simpa only [one_mul] using outside_charge (D:=1) (B:=B) hn (by simpa only [one_mul] using hu)
    (mul_pos hg hδ) (norm_nonneg u) (far_exponent hκ hm hq hn hd')

theorem outside_beam (h : Pattern v x M g κ B F) (hκ : 0 < κ)
    (hB : 0 ≤ B) (hn : 1 ≤ N) (hu : B ≤ N/16)
    (hg : 0 < g) (hm : 1 ≤ M) (hq : 24 ≤ κ*M)
    {p : PT} (hw : p.1 ∈ closure (ball (tile x j) ((t₀)/2)))
    (hδ : 0 < δ) (hdist : Real.exp (-κ*(dist p.1 p.2/(t₀))) ≤ δ)
    (hs : ∀ a, Supported (u a) (closedBall (tile x i) ((R₁)/16))) :
    |v.greenForm p (F (u - beams l (tile x j) ((R₁)/4) u))| ≤
      (g*δ/N^11 * Real.exp (-(κ/128)*FreeSum.separation x i j)) * ‖u‖ := by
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
  have ht := outside_far h hκ hB hn hu hg hm hq hd (u - Q u) hw hδ hdist
  rw [he'] at ht
  exact ht.trans ((mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring))

end Critical.Tangent.FreeSum.View
