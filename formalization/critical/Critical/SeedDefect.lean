import Critical.ClockSingle

/-!
# Clock defects of the physical cutoff and of its records

The terminal tuning gives a bounded error in the logarithmically corrected
clock. Summing the adjacent estimates gives the same bound up to one on
every sufficiently late suffix. Inverting the clock then gives a relative
error tending to zero, uniformly in all records of that suffix.
-/
noncomputable section
namespace Critical
open Filter Topology

namespace Seed

theorem relative_clock {ε : ℝ} (he : 0 < ε) (A : ℝ) :
    ∀ᶠ N : ℝ in atTop, ∀ Y : ℝ, 2 ≤ Y → |couplingClock Y - N| ≤ A →
      |Y/N - 1| ≤ ε := by
  have hl := Real.isLittleO_log_id_atTop.bound (show 0 < ε/4 by positivity)
  filter_upwards [eventually_ge_atTop (2:ℝ), eventually_ge_atTop (4*A/ε), hl]
    with N hn ha hlog
  intro Y hy hc
  have hn' : 1 ≤ N := by linarith only [hn]
  have hp := zero_lt_one.trans_le hn'
  have h₀ := Real.log_nonneg hn'
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg h₀, abs_of_pos hp] at hlog
  have hdiff := abs_sub_le (couplingClock Y) N (couplingClock N)
  have hcorr : |N - couplingClock N| = (21/32)*Real.log N := by
    rw [couplingClock, sub_sub_cancel, abs_of_nonneg (by positivity)]
  rw [hcorr] at hdiff
  rw [div_sub_one hp.ne', abs_div, abs_of_pos hp, div_le_iff₀ hp]
  linarith only [clock_inverse_bound hy hn, hdiff, hc, hlog, h₀, (div_le_iff₀ he).mp ha]

theorem terminal_clock {u : ℝ} :
    ∀ᶠ i in Cutoff.approach u,
      2 ≤ i.y ∧ |couplingClock i.y - i.length| ≤ 4 + 2*|u| := by
  have he : Tendsto (fun i : Cutoff => Paths.terminalError i.length i.y u)
      (Cutoff.approach u) (𝓝 0) :=
    (Cutoff.tendsto_iff.mp
      (show Tendsto id (Cutoff.approach u) (Cutoff.approach u) from tendsto_id)).2
  filter_upwards [Paths.terminal_range Cutoff.length_tendsto he,
    Cutoff.length_tendsto.eventually (eventually_ge_atTop 2)] with i hi h₂
  obtain ⟨hl,hy,herr⟩ := hi
  refine ⟨h₂.trans hy, ?_⟩
  have ht := Paths.terminal_clock hl hy herr
  have hw : i.length ^ (-(1/2) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hl (by norm_num)
  have hu := mul_le_of_le_one_right (show 0 ≤ 3+|u| by positivity) hw
  rw [← sub_add_cancel (couplingClock i.y - i.length) u]
  exact (abs_add_le _ _).trans (by linarith only [ht, herr, hu])

theorem defect {u ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in Cutoff.approach u, |i.y / i.length - 1| ≤ ε := by
  filter_upwards [terminal_clock (u := u),
    Cutoff.length_tendsto.eventually (relative_clock he (4+2*|u|))] with i hi h
  exact h _ hi.1 hi.2

end Seed

namespace Trajectory.Chart

theorem SinglePath.defect {q : Chart} {u : ℝ} (h : q.SinglePath u)
    {R : ℝ} (hR : 0 < R) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u, ∀ b : ℝ, |b| ≤ R →
      ∀ k ∈ Finset.Ico j i.last,
        |Record.Box.clock k (q.record i ((q.plan i).base+i.width*b) k) / scale k - 1| ≤ ε := by
  obtain ⟨C,δ,hC,hδ,hp⟩ := h.propagate hR
  obtain ⟨m,hm⟩ := eventually_atTop.mp
    (scale_tendsto.eventually (Seed.relative_clock he (5+2*|u|)))
  filter_upwards [hp, eventually_ge_atTop m, scale_tendsto.eventually (eventually_ge_atTop 16),
    (Dyadic.poly_lim C hδ).eventually (ge_mem_nhds zero_lt_one)] with j hj hmj hn hd
  filter_upwards [hj, Seed.terminal_clock (u := u)] with i hi ht
  intro b hb k hk
  obtain ⟨hjk, hki⟩ := Finset.mem_Ico.mp hk
  let x := (q.plan i).base + i.width*b
  let y := Record.Box.clock k (q.record i x k)
  have hy : 2 ≤ y := (q.record i x k).clock_lower k (hn.trans (scale_mono hjk))
  apply hm k (hmj.trans hjk) y hy
  have hs := Paths.sum_poly (q.adjusted i x) hC hδ hki.le (fun l hl hl' => by
    rw [Real.dist_eq]
    exact ((hi b hb).1 l (hjk.trans hl) hl').record.bound)
  rw [Real.dist_eq] at hs
  simp only [adjusted, clockAt, lengthAt, if_pos hki, lt_self_iff_false, if_false] at hs
  have hsum : |(couplingClock y - scale k) - (couplingClock i.y - i.length)| ≤ 1 :=
    hs.trans ((Dyadic.poly_anti hC hδ hjk).trans hd)
  have hu := abs_sub_le (couplingClock y - scale k) (couplingClock i.y - i.length) 0
  simp only [sub_zero] at hu
  linarith only [hu, hsum, ht.2]

end Trajectory.Chart
end Critical
