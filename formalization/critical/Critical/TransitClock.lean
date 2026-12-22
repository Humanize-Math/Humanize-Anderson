import Critical.PathGuardRange

/-! A quantitative relative clock bound on all complete dyadic
records. It also holds at the physical cutoff with its own length. -/
noncomputable section
namespace Critical
open Filter Topology
set_option maxHeartbeats 230000

theorem Seed.sqrt_clock (A : ℝ) :
    ∀ᶠ N : ℝ in atTop, ∀ Y : ℝ, 2 ≤ Y → |couplingClock Y - N| ≤ A →
      |Y/N - 1| ≤ 1/Real.sqrt N := by
  have htend : Tendsto Real.sqrt atTop atTop := by
    rw [show Real.sqrt = (fun x : ℝ => x ^ (1/2:ℝ)) from funext Real.sqrt_eq_rpow]
    exact tendsto_rpow_atTop (by norm_num)
  have hl := htend.eventually
    (Real.isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ) < 1/8))
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop ((4*A)^2),hl]
    with N hn ha hlog
  intro Y hy hc
  have hn' : 1 ≤ N := by linarith only [hn]
  have hp := zero_lt_one.trans_le hn'
  have h₀ := Real.log_nonneg hn'
  have hs := Real.sqrt_pos.mpr hp
  have ht := Real.le_sqrt_of_sq_le ha
  simp only [id_eq,Real.norm_eq_abs,Real.log_sqrt hp.le,abs_of_nonneg
    (div_nonneg h₀ (by norm_num : (0:ℝ) ≤ 2)),abs_of_pos hs] at hlog
  have hdiff := abs_sub_le (couplingClock Y) N (couplingClock N)
  have hcorr : |N - couplingClock N| = (21/32)*Real.log N := by
    rw [couplingClock, sub_sub_cancel, abs_of_nonneg (by positivity)]
  rw [hcorr] at hdiff
  rw [div_sub_one hp.ne',abs_div,abs_of_pos hp,div_le_div_iff₀ hp hs,one_mul]
  have hb : |Y-N| ≤ Real.sqrt N := by
    linarith only [clock_inverse_bound hy hn, hdiff, hc, hlog, h₀, ht]
  exact (mul_le_mul_of_nonneg_right hb hs.le).trans_eq (Real.mul_self_sqrt hp.le)

theorem Seed.sqrt_defect {u : ℝ} :
    ∀ᶠ i in Cutoff.approach u, |i.y/i.length - 1| ≤ 1/Real.sqrt i.length := by
  filter_upwards [Seed.terminal_clock (u := u),
    Cutoff.length_tendsto.eventually (Seed.sqrt_clock (4+2*|u|))] with i hi h
  exact h _ hi.1 hi.2

namespace Trajectory.Chart
open PAM4D FixedMass Modes

theorem Guard.sqrt_range (q : Chart) (u : ℝ) :
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u, ∀ x : ℝ, ∀ l, j ≤ l → l < i.last →
      q.Guard i x l →
      let p := q.point l (q.record i x l)
      matrixCube p.G (1/16) ∧ |p.i.y*Real.sqrt p.G.det/p.i.length - 1| ≤ 1/Real.sqrt p.i.length ∧
        matrixCube p.G (1/Real.sqrt p.i.length) := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp
    (scale_tendsto.eventually (Seed.sqrt_clock (5+2*|u|)))
  filter_upwards [eventually_ge_atTop k,scale_tendsto.eventually
    (eventually_ge_atTop (256:ℝ))] with j hj hn
  filter_upwards [Seed.terminal_clock (u := u)] with i hi x l hl hk' hg
  have hN := hn.trans (scale_mono hl)
  let p := q.point l (q.record i x l)
  have he : p.i.length = scale l := (q.record i x l).length l
  have hv := hg.2
  rw [matrixAt,if_pos hk'] at hv
  change matrixCube p.G (1/16) ∧ |p.i.y*Real.sqrt p.G.det/p.i.length - 1| ≤ 1/Real.sqrt p.i.length ∧
    matrixCube p.G (1/Real.sqrt p.i.length)
  rw [he]
  refine ⟨fun a b => (hv a b).trans ?_,?_,hv⟩
  · exact one_div_le_one_div_of_le (by norm_num)
      (Real.le_sqrt_of_sq_le (by linarith only [hN]))
  let Y := Record.Box.clock l (q.record i x l)
  have hy : 2 ≤ Y := (q.record i x l).clock_lower l (by linarith only [hN])
  refine hk l (hj.trans hl) Y hy ?_
  have h₀ : allowance l ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
  have h₁ := hg.1.trans h₀
  simp only [adjusted,clockAt,lengthAt,if_pos hk'] at h₁
  have h₂ := abs_sub_le (couplingClock Y-scale l) (couplingClock i.y-i.length) 0
  simp only [sub_zero] at h₂
  unfold Y at *
  linarith only [h₁,h₂,hi.2]

end Trajectory.Chart
end Critical
