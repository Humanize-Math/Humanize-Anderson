import PaperAlignment.ShapeArrayIntervals
import PaperAlignment.VaryCrossTrace
import Critical.SeedDefect

/-! Any two arrays with a vanishing terminal clock error fit one
common box for the strip comparisons. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 855000
set_option synthInstance.maxHeartbeats 95000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
open Alarm Alarm.Selection Vary Vary.Gauge Body.Link Vary.Batch
variable {J A H κ D : ℝ} {w z : ℕ → ℕ → Record.Box}


theorem CrossTrace.edges {u β : ℝ} (h : CrossTrace u w) (hb : 0 < β) :
    ∀ᶠ D in atTop, ∀ᶠ j in atTop, ∀ᶠ n in atTop, RegularEdge β D j (w n) := by
  obtain ⟨e,A,δ,he,hA,hδ,ha⟩ := h
  have hh := he.abs
  rw [abs_zero] at hh
  have hC := Seed.relative_clock (show 0 < 2*(β/2)/1000 by positivity) (A+1+|u|)
  filter_upwards [eventually_ge_atTop A] with D hD
  have hu : ∀ᶠ j in atTop, ∀ᶠ n in atTop, Ends (β/2) D j (w n j) (w n j) := by
    filter_upwards [ha,scale_tendsto.eventually hC,
      scale_tendsto.eventually (eventually_ge_atTop (1:ℝ))] with j hj hc hsize
    filter_upwards [hj,hh.eventually (ge_mem_nhds zero_lt_one)] with n hn hen
    have hg := hn.2.trans (div_le_div_of_nonneg_right hD (scale_pos j).le)
    have hcl : |couplingClock (Record.Box.clock j (w n j)) - scale j| ≤ A+1+|u| := by
      have hpow := Real.rpow_le_one_of_one_le_of_nonpos hsize (neg_nonpos.mpr hδ.le)
      have ht := (abs_sub_le (couplingClock (Record.Box.clock j (w n j)) - scale j) u 0)
      rw [sub_zero,sub_zero] at ht
      exact ht.trans (add_le_add (hn.1.2.trans (add_le_add (mul_le_of_le_one_right hA.le hpow) hen)) le_rfl)
    have hr := hc _ hn.1.1 hcl
    exact ⟨hr,hr,hg,hg⟩
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp hu
  filter_upwards [eventually_ge_atTop j₀] with j hj
  exact (h₀ j hj).and (h₀ (j+1) (Nat.le_succ_of_le hj))

end Critical.Trajectory.Chart
