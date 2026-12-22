import Critical.TransitSlope
import Critical.TransitChord

/-! The derivative estimates can also be used before the final
assembly of the path comparison. This lets the radial argument use
every previously measured displacement simultaneously. -/


noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitMeasuredInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)

open Alarm Alarm.Selection
variable {J A ρ : ℝ} {f : ℕ}

private theorem slope_budget {δ β ρ : ℝ} (hd : 0 < δ) (hb : 0 < β) (hr : ρ < 1/2) :
    ∀ᶠ S : ℝ in atTop,
      1/Real.sqrt S ≤ 10*δ/256 ∧ 1/Real.sqrt S ≤ 2*β/1000 ∧
      512*(1/Real.sqrt S)/(5*δ)^3 ≤ S^(-ρ)/16 := by
  have he := tendsto_rpow_atTop (sub_pos.mpr hr)
  have hsqrt : Tendsto Real.sqrt atTop atTop := by
    simpa only [Real.sqrt_eq_rpow,show Real.sqrt = (fun t : ℝ => t^(1/2:ℝ)) from
      funext Real.sqrt_eq_rpow] using tendsto_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)
  have ht := tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop hsqrt
  filter_upwards [ht.eventually (ge_mem_nhds (by positivity : 0 < 10*δ/256)),
    ht.eventually (ge_mem_nhds (by positivity : 0 < 2*β/1000)),eventually_gt_atTop (0:ℝ),
    he.eventually_ge_atTop (16*512/(5*δ)^3)] with S h₁ h₂ hs h₃
  refine ⟨h₁,h₂,?_⟩
  rw [sub_eq_add_neg,Real.rpow_add hs,← Real.sqrt_eq_rpow] at h₃
  rw [show 512*(1/Real.sqrt S)/(5*δ)^3 = (512/(5*δ)^3)/Real.sqrt S by ring,
    div_le_iff₀ (Real.sqrt_pos.mpr hs)]
  rw [mul_div_assoc] at h₃
  linarith only [h₃]


variable (scope : Course (Space Ω) m → Prop)

theorem measured_line (hB : 0 < B) (norms : Collar.normalized m)
    (bounds : SurveyBounds W φ m (q.L+1) B scope (|m.badRate|+12))
    (hη : q.η < 1/2) (a : ℝ) (f : ℕ) :
    ∀ᶠ j in atTop, ∀ l : ℕ, j ≤ l → l ≤ j+1 → ∀ {N : ℝ} (p : Record.Point N q.L),
      scale l ≤ N → N ≤ 2*scale l → ∀ x : ℝ, |x| ≤ q.L*Real.exp (2*N) →
      q.ShortClock p →
      ∀ b z, q.LineTest φ W d B s m scope p x l b z q.η (scale j) a f →
        q.ReturnLine φ W d B s m j l b z
          (q.physicalMean φ W d B s m (q.radialChoice d B s) l p.i p.G) N x p.c 7 := by
  let mesh := q.radialChoice d B s
  filter_upwards [q.off_slope φ W d B s m mesh scope hB norms bounds q.η a f,
    scale_tendsto.eventually (slope_budget s.pos s.beta hη)] with j hj ht
  intro l hl hu N p hn hm x hx hc b z h
  have he := one_div_le_one_div_of_le (Real.sqrt_pos.mpr (scale_pos j))
    (Real.sqrt_le_sqrt ((scale_mono hl).trans hn))
  have hg : matrixCube p.G (1/Real.sqrt (scale j)) := fun i k => (hc.1 i k).trans he
  have hp := hj l hl hu p hn hm (fun i k => (hg i k).trans ht.1)
    (hc.2.trans (he.trans ht.2.1)) hx (by positivity) hg ht.2.2 h.1
  obtain ⟨D,hD,hbound⟩ := hp.marked
  refine ⟨⟨hp.lip,D,hD,?_⟩,h.2⟩
  filter_upwards [hbound] with c hc
  intro hmem
  have hn' := (scale_pos l).trans_le hn
  refine (hc hmem).trans (mul_le_mul_of_nonneg_right ?_
    (Real.rpow_nonneg (div_nonneg hn'.le (mul_pos s.beta (scale_pos l)).le) _))
  exact mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg (scale_pos j).le _)

theorem measured_lines (hB : 0 < B) (norms : Collar.normalized m)
    (bounds : SurveyBounds W φ m (q.L+1) B scope (|m.badRate|+12))
    (hη : q.η < 1/2) (a : ℝ) (f : ℕ) :
    ∀ᶠ j in atTop, ∀ i : Cutoff, Record.Corridor i.length i →
      |i.y/i.length-1| ≤ 1/Real.sqrt i.length →
      |(q.plan i).base| ≤ q.L*Real.exp (2*i.length) → ∀ x : ℝ,
      |x| ≤ q.L*Real.exp (2*i.length) → j < i.last →
      q.ShortClock (q.point (j+1) (q.record i x (j+1))) →
      q.LinePair φ W d B s m scope (q.align φ W d B s m) i x j a f →
        q.ReturnLines φ W d B s m i x j 7 := by
  filter_upwards [q.measured_line φ W d B s m scope hB norms bounds hη a f] with j hj
  intro i hi hdef hb x hx hv hc hh
  have hn := scale_pos (j+1)
  have he : scale (j+1) ≤ 2*scale j := by rw [scale_succ,mul_comm]
  let r := q.point (j+1) (q.record i x (j+1))
  refine ⟨hj j le_rfl (Nat.le_succ j) r (scale_mono (Nat.le_succ j)) he _ hh.1 hc _ _ hh.2.1,
    hj (j+1) (Nat.le_succ j) le_rfl r le_rfl (by linarith only [hn]) _ hh.1 hc _ _ hh.2.2.1,?_⟩
  intro ht
  have hd := dyadic_of_lt hv
  rw [← ht] at hd
  exact hj (j+1) (Nat.le_succ j) le_rfl (q.terminalPoint i x hi hx) hd.1 hd.2.le
    _ hb (q.short_terminal hi hx hdef) _ _ (hh.2.2.2 ht hi hx)

end Critical.Trajectory.Chart
