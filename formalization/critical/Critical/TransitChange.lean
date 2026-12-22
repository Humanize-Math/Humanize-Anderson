import Critical.TransitMeasured
import Critical.TransitAllShifts

/-! Quantitative estimate on the change of a measured displacement,
including the interface with the original physical cutoff. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitChangeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)

open Alarm Alarm.Selection
variable {J A ρ : ℝ} {f : ℕ}


variable (scope : Course (Space Ω) m → Prop)

theorem measured_change (hB : 0 < B) (norms : Collar.normalized m)
    (bounds : SurveyBounds W φ m (q.L+1) B scope (|m.badRate|+12))
    (hη : 0 < q.η) (hη' : q.η < 1/2) (hc : 0 < q.massRate) (a : ℝ) (f : ℕ) :
    ∀ᶠ j in atTop, ∀ i : Cutoff, Record.Corridor i.length i →
      |i.y/i.length-1| ≤ 1/Real.sqrt i.length →
      |(q.plan i).base| ≤ q.L*Real.exp (2*i.length) → ∀ y : ℝ,
      let x := (q.plan i).base+i.width*y
      |x| ≤ q.L*Real.exp (2*i.length) → j < i.last →
      q.ShortClock (q.point (j+1) (q.record i x (j+1))) →
      (∀ l, j ≤ l → l ≤ j+1 → q.ExactAt φ W d B s m l (q.record i (q.plan i).base l)) →
      (∀ l, j ≤ l → l ≤ j+1 → q.ExactAt φ W d B s m l (q.record i x l)) →
      q.LinePair φ W d B s m scope (q.align φ W d B s m) i x j a f →
      |q.measuredShift i y j-q.measuredShift i y (j+1)| ≤
        7*scale j^(-q.η)*|q.measuredShift i y (j+1)|+7*Real.exp (-q.massRate*scale j) := by
  have ht := ((tendsto_rpow_neg_atTop hη).comp scale_tendsto).const_mul ((7:ℝ)/7)
  rw [mul_zero] at ht
  filter_upwards [q.measured_lines φ W d B s m scope hB norms bounds hη' a f,
    reading_budget s.beta (C:=7) le_rfl hc,scale_tendsto.eventually (eventually_ge_atTop (1:ℝ)),
    ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with j hj hr hn he
  intro i hi hdef hb y x hx hv hclock h₁ h₂ hline
  have hm := hj i hi hdef hb x hx hv hclock hline
  have hh := (hm.radii h₁ h₂ hr (by norm_num) hn).step φ (Seed.copy W 0) hv (by norm_num) he
  have hg := hh.bound
  rw [q.V_measured,q.V_measured] at hg
  exact hg

end Critical.Trajectory.Chart
