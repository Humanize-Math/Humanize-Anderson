import Critical.AlarmMassSlices

/-! A difference of distorted constants is propagated from the support
of the perturbation. Only a bound on the action of that perturbation
per cell is needed, even for an initial field of very large amplitude. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Decay Modes Set
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {w δ κ M R : ℝ} {a : RealAxis.HeatSymbol} {d : Kinetic}
    {p q : Medium a d (w^2) δ} {x : UnitTorus} {f : UnitTorusL2}

def remote (δ κ C : ℝ) :=
  localGreen δ κ C * Real.exp (κ/3) * packing (κ/3)

theorem remote_nonneg (hd : 0 < δ) (κ C : ℝ) : 0 ≤ remote δ κ C :=
  mul_nonneg (mul_nonneg (green_nonneg hd _ _) (Real.exp_pos _).le)
    (tsum_nonneg fun _ => by unfold shell; positivity)

theorem screen_outer (hw : 0 < w) (hu : w ≤ 1) (hd : 0 < δ) (hk : 0 < κ)
    (ht : p.Transfer w κ) (b : Cover w) (hm : 0 ≤ M) (hf : ∀ i, ‖slice b i f‖ ≤ M)
    (ha : ∀ v, Inside v x R → ⟪v,f⟫_ℂ = 0) (C : ℝ) :
    ballNorm x (C*w) (p.step.R f) ≤
      w^2 * remote δ κ C * Real.exp (-(κ/3)*(R/w))*M := by
  let d (i) := dist x (b.center i)/w
  let E := M*Real.exp (κ/3)*Real.exp (-(κ/3)*(R/w))
  have hE : 0 ≤ E := by unfold E; positivity
  have he (i) : Real.exp (-(2*κ/3)*d i)*‖slice b i f‖ ≤ E*Real.exp (-(κ/3)*d i) := by
    by_cases h : dist x (b.center i)+w ≤ R
    · have h₀ : Inside (slice b i f) x R := by
        filter_upwards [slice_inside b i f] with z hz h'
        apply hz
        intro hz'
        apply h'
        change dist z x ≤ R
        change dist z (b.center i) ≤ w at hz'
        linarith only [hz',h,dist_triangle z (b.center i) x,dist_comm x (b.center i)]
      have hh := ha _ h₀
      rw [← slice_inner b i f,inner_self_eq_zero] at hh
      rw [hh,norm_zero,mul_zero]
      exact mul_nonneg hE (Real.exp_pos _).le
    · refine (mul_le_mul_of_nonneg_left (hf i) (Real.exp_pos _).le).trans ?_
      unfold E
      rw [mul_comm _ M,mul_assoc,mul_assoc,← Real.exp_add,← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hm
      have hh : R/w ≤ d i + 1 := by
        have hu := div_le_div_of_nonneg_right (le_of_not_ge h) hw.le
        rwa [add_div,div_self hw.ne'] at hu
      linarith only [mul_le_mul_of_nonneg_left hh hk.le]
  have hg := green_nonneg hd κ C
  have hh := (Finset.sum_le_sum (s := Finset.univ) fun i _ => he i)
  rw [← Finset.mul_sum] at hh
  refine (ball_sum hw hu hd hk ht b f x C).trans
    ((mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left
      (decay_sum b hw hu (by positivity) x) hE)) (by positivity)).trans_eq ?_)
  unfold E remote
  ring

theorem state_close (hw : 0 < w) (hu : w ≤ 1) (hd : 0 < δ) (hk : 0 < κ)
    (ht : q.Transfer w κ) (b : Cover w) (hm : 0 ≤ M) (u : UnitTorusDomain)
    (hf : ∀ i, ‖slice b i ((p.U-q.U) (p.state u))‖ ≤ M)
    (ha : ∀ v, Inside v x R → p.U v = q.U v) (C : ℝ) :
    ballNorm x (C*w) (q.state u-p.state u) ≤
      w^2 * remote δ κ C * Real.exp (-(κ/3)*(R/w))*M := by
  rw [show q.state u-p.state u = q.step.R ((p.U-q.U) (p.state u)) by
    have he := p.perturb q u
    exact sub_eq_iff_eq_add.mpr ((eq_sub_iff_add_eq.mp he).symm.trans (add_comm _ _))]
  refine screen_outer hw hu hd hk ht b hm hf ?_ C
  intro v hv
  rw [ContinuousLinearMap.sub_apply,inner_sub_right,← p.symm,← q.symm,ha v hv,sub_self]

end Critical.Shield.Alarm.Mass
