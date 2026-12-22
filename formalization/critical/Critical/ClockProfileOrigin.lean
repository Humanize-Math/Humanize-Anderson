import Critical.ClockProfileStart

/-! The physical initial expansion and the piecewise scalar contraction
bounds imply the measured clock conditions uniformly on large records. -/
noncomputable section
namespace Critical.TwoLoop.Profile
open Filter Topology
set_option maxHeartbeats 450000

variable {i C N K δ D L q A : ℝ} {s : Schedule i C N K δ}

theorem log_eventually (hc : 1 ≤ C) (hδ : δ < 1) :
    ∀ᶠ N : ℝ in atTop, C*(Real.log N+2) ≤ N*N^(-δ) := by
  have ht := (isLittleO_log_rpow_atTop
    (sub_pos.mpr hδ)).tendsto_div_nhds_zero.const_mul (2*C)
  rw [mul_zero] at ht
  filter_upwards [eventually_gt_atTop (0:ℝ),ht.eventually (ge_mem_nhds zero_lt_one),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 2)] with N hn hh hl
  change 2*C*(Real.log N / N^(1-δ)) ≤ 1 at hh
  rw [← mul_div_assoc,div_le_iff₀ (Real.rpow_pos_of_pos hn _),one_mul,
    sub_eq_add_neg,Real.rpow_add hn,Real.rpow_one] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left hl (zero_le_one.trans hc)]

namespace Start
variable (p : Start s D L q A)

theorem radius (p : Start s D L q A) : Real.exp (2*s.time 0) ≤ N^(-δ) := by
  have hn := zero_lt_one.trans_le p.size.large
  refine (Real.exp_le_exp.mpr p.tiny).trans (le_trans ?_ p.size.lower)
  rw [Real.exp_neg,one_div,inv_le_inv₀ (Real.exp_pos _) hn]
  linarith only [Real.add_one_le_exp N]

theorem cubic (hlog : C*(Real.log N+2) ≤ N*N^(-δ)) : p.point.CubicTest K (N^(-δ)) := by
  have hc : 0 < C := zero_lt_one.trans_le p.size.unit
  have hq := p.variance
  have hn := zero_lt_one.trans_le p.size.large
  have ha := Real.rpow_pos_of_pos hn (-δ)
  have he (y : ℝ) (hy : 0 < y) : y*C*N^(-δ) ≤ y*(K*N^(-δ))/24 := by
    linarith only [mul_le_mul_of_nonneg_left p.size.budget (mul_pos hy ha).le]
  have hk : 0 < K := hc.trans_le p.size.bound
  constructor
  · refine ⟨p.micro.m,p.micro.M,p.micro.Z,p.micro.matched.trans (he q hq),
      p.micro.wick.trans ?_,p.micro.backwards.trans (he q hq),p.micro.lattice.trans ?_⟩
    · change q^2*C*N^(-δ) ≤ q^2*(K*N^(-δ))/6
      linarith only [he (q^2) (by positivity),show 0 ≤ q^2*(K*N^(-δ)) by positivity]
    · linarith only [he 1 zero_lt_one,mul_pos hk ha]
  · have hs : q ≤ C := p.scale.trans (div_le_self hc.le p.size.large)
    have h := p.micro.close (Real.exp_pos _) p.actual hq p.pos ha.le hc
      p.cap_small hs p.upper (p.lattice_bound hlog)
    refine h.trans ?_
    change q*(14*C^3*N^(-δ)) ≤ q*(K*N^(-δ))/3
    have hu : 42*C^3 ≤ K := by
      linarith only [p.size.level 3 (by decide),pow_pos hc 3]
    linarith only [mul_le_mul_of_nonneg_left hu (mul_pos hq ha).le]
  · change D*Real.exp (2*s.time 0) ≤ K*N^(-δ)/3
    exact (mul_le_mul p.upper p.radius (Real.exp_pos _).le hc.le).trans (by
      linarith only [he 1 zero_lt_one,mul_pos hk ha])

theorem measured (hlog : C*(Real.log N+2) ≤ N*N^(-δ)) :
    Trajectory.Chart.Measured p.point K N δ :=
  ⟨p.start.trans (mul_le_mul_of_nonneg_right p.size.bound (Real.log_nonneg p.size.large)),
    p.const.trans p.size.bound,p.cubic hlog,p.trace_test,⟨s.observations⟩⟩

end Start
end Critical.TwoLoop.Profile
