import Critical.AlarmMassPacking
import Critical.AlarmTail
import FixedMass.PhysicalJumpFromGap
import FixedMass.ScreeningGridComponents

/-! Local L² bounds on the screened inverse. All constants are uniform
in the number of cells. In particular a spatially constant right-hand
side can be treated without using its global norm. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Decay Modes Set
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {w δ κ : ℝ} {a : RealAxis.HeatSymbol} {d : Kinetic}
    {p : Medium a d (w^2) δ} {x y : UnitTorus} {f : UnitTorusL2}

def localGreen (δ κ C : ℝ) :=
  2/δ * Real.exp (1+κ*(1+2*Real.pi)+(2*κ/3)*(C+1))

theorem green_nonneg (hd : 0 < δ) (κ C : ℝ) : 0 ≤ localGreen δ κ C := by
  unfold localGreen
  positivity

theorem screen_off (hw : 0 < w) (hu : w ≤ 1) (hd : 0 < δ) (hk : 0 < κ)
    (ht : p.Transfer w κ) (hf : Inside f y w) (x : UnitTorus) (C : ℝ) :
    ‖restrictedTorusL2 (testing (C*w) x) measurableSet_closedBall (p.step.R f)‖ ≤
      w^2*localGreen δ κ C * Real.exp (-(2*κ/3)*(dist x y/w)) * ‖f‖ := by
  let R := dist x y - (C+1)*w
  let ψ := Decay.shell y w κ R
  have he : ∀ z ∈ testing (C*w) x, 0 ≤ ψ z := by
    intro z hz
    refine (shell_zero y hw hu hk.le _ z ?_).symm.le
    change dist z x ≤ C*w at hz
    unfold R
    linarith only [hw,hz,dist_triangle x z y,dist_comm x z]
  have hc : ∀ z ∈ testing w y, ψ z ≤ 1+κ*(1+2*Real.pi)-(2*κ/3)*(R/w) := by
    intro z hz
    have hl := (screeningDistanceWeight_bounds y z hw hu hk.le).2
    have hh : screeningDistanceWeight y w κ z ≤ κ*(1+2*Real.pi) := by
      have hh : dist z y ≤ w := hz
      refine (hl.trans (mul_le_mul_of_nonneg_left (add_le_add_left
        (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*Real.pi)) w)
        (by positivity : 0 ≤ κ/w))).trans_eq ?_
      field_simp
      ring
    exact (cap_bound (screeningDistanceWeight y w κ z - (2*κ/3)*(R/w))).trans
      (by linarith only [hh])
  have hh := norm_restricted_le_of_exponentialWeight ψ measurableSet_closedBall he (p.step.R f)
  rw [neg_zero,Real.exp_zero,one_mul] at hh
  refine (hh.trans (ht y R f)).trans ((mul_le_mul_of_nonneg_left
      (norm_exponentialWeight_source_le ψ hc f hf) (by positivity)).trans_eq ?_)
  rw [show R/w = dist x y/w-(C+1) by unfold R; rw [sub_div,mul_div_cancel_right₀ _ hw.ne'],
      show 1+κ*(1+2*Real.pi)-(2*κ/3)*(dist x y/w-(C+1)) =
        (1+κ*(1+2*Real.pi)+(2*κ/3)*(C+1)) + -(2*κ/3)*(dist x y/w) by ring,Real.exp_add]
  unfold localGreen
  ring


def slice (p : Cover w) (i : Fin p.n) (f : UnitTorusL2) :=
  restrictedTorusL2 (p.label ⁻¹' {i}) (p.meas (measurableSet_singleton i)) f

theorem slice_ae (p : Cover w) (i : Fin p.n) (f : UnitTorusL2) :
    ⇑(slice p i f) =ᵐ[(volume : Measure UnitTorus)] (p.label ⁻¹' {i}).indicator f :=
  by
    unfold slice
    exact MemLp.coeFn_toLp _

theorem slice_inside (p : Cover w) (i : Fin p.n) (f : UnitTorusL2) :
    Inside (slice p i f) (p.center i) w := by
  filter_upwards [slice_ae p i f] with x hx h'
  rw [hx,indicator_of_not_mem]
  intro hi
  change p.label x = i at hi
  exact h' (hi ▸ p.near x)

theorem slice_sum (p : Cover w) (f : UnitTorusL2) : ∑ i, slice p i f = f := by
  have hh (s : Finset (Fin p.n)) : ⇑(∑ i ∈ s, slice p i f) =ᵐ[(volume : Measure UnitTorus)]
      fun x => ∑ i ∈ s, slice p i f x := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (Lp.coeFn_zero ℂ 2 (volume : Measure UnitTorus))
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      filter_upwards [Lp.coeFn_add (slice p i f) (∑ j ∈ s, slice p j f),ih] with x hx h'
      rw [hx,Pi.add_apply,h',Finset.sum_insert hi]
  apply Lp.ext
  filter_upwards [eventually_all.mpr (fun i => slice_ae p i f),
    hh Finset.univ] with x hx he
  rw [he]
  simp [hx,indicator]

def ballNorm (x : UnitTorus) (R : ℝ) (u : UnitTorusL2) :=
  ‖restrictedTorusL2 (testing R x) measurableSet_closedBall u‖

theorem ball_sum (hw : 0 < w) (hu : w ≤ 1) (hd : 0 < δ) (hk : 0 < κ)
    (ht : p.Transfer w κ) (b : Cover w) (f : UnitTorusL2) (x : UnitTorus) (C : ℝ) :
    ballNorm x (C*w) (p.step.R f) ≤ w^2 * localGreen δ κ C *
      ∑ i, Real.exp (-(2*κ/3)*(dist x (b.center i)/w)) * ‖slice b i f‖ := by
  have he : p.step.R f = ∑ i, p.step.R (slice b i f) := by rw [← map_sum,slice_sum]
  rw [ballNorm,he,restrictedTorusL2_sum,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_assoc]
  exact screen_off hw hu hd hk ht (slice_inside b i f) x C

def greenCost (δ κ C : ℝ) := localGreen δ κ C * packing (2*κ/3)

theorem ball_uniform (hw : 0 < w) (hu : w ≤ 1) (hd : 0 < δ) (hk : 0 < κ)
    (ht : p.Transfer w κ) (b : Cover w) {M : ℝ} (hm : 0 ≤ M)
    (hf : ∀ i, ‖slice b i f‖ ≤ M) (x : UnitTorus) (C : ℝ) :
    ballNorm x (C*w) (p.step.R f) ≤ w^2 * greenCost δ κ C * M := by
  have hg := green_nonneg hd κ C
  have hh := (Finset.sum_le_sum (s := Finset.univ) fun i _ => mul_le_mul_of_nonneg_left
    (hf i) (Real.exp_pos (-(2*κ/3)*(dist x (b.center i)/w))).le)
  rw [← Finset.sum_mul] at hh
  refine (ball_sum hw hu hd hk ht b f x C).trans
    ((mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_right
      (decay_sum b hw hu (by positivity) x) hm)) (by positivity)).trans_eq ?_)
  unfold greenCost
  ring

end Critical.Shield.Alarm.Mass
