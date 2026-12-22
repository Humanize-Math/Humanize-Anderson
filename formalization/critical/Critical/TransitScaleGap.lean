import Critical.TransitOriginal

/-! Conversion from stored to physical units and stability at the
original cutoff. Both errors tend to zero uniformly in the shot. -/

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitScaleGapInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)

open Alarm Alarm.Selection
variable {J A ρ : ℝ} {f : ℕ}


theorem MassSlope.close_value {F : ℝ → ℝ} {β N M α x y : ℝ}
    (h : MassSlope F (β*M) N α x y) (hb : 0 < β) (hm : 0 < M) (hn : 0 < N)
    (hu : N ≤ 2*M) (ha : α ≤ 1) :
    |F x-F y| ≤ 2*(2/β)^(1/4:ℝ)*|y-x| := by
  let c := (N/(β*M))^(1/4:ℝ)
  have hc : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  have hd : c ≤ (2/β)^(1/4:ℝ) := by
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    rw [div_le_div_iff₀ (by positivity) hb]
    linarith only [mul_le_mul_of_nonneg_right hu hb.le]
  have hw := (h.secant (mul_pos hb hm) hn).trans
    (mul_le_of_le_one_left (mul_nonneg hc.le (abs_nonneg _)) ha)
  have hh := abs_sub_le (F x-F y) (c*(y-x)) 0
  rw [sub_zero,sub_zero,abs_mul,abs_of_pos hc] at hh
  change |F x-F y-c*(y-x)| ≤ c*|y-x| at hw
  linarith only [hw,hh,mul_le_mul_of_nonneg_right hd (abs_nonneg (y-x))]

theorem stored_gap (R : ℝ) :
    ∀ᶠ k in atTop, ∀ {i : Cutoff} {a : ℝ}, k < i.last →
      let b := (q.plan i).base
      let z := q.record i (b + i.width*a) k
      let p := q.record i b k
      q.ExactAt φ W d B s m k p → q.ExactAt φ W d B s m k z →
      |q.measuredShift i a k| ≤ 2*R+1 →
      |q.localMean φ W d B s m k z - q.localMean φ W d B s m k p| ≤
        Real.sqrt (d.s.β/2)/2 := by
  have he := (tendsto_rpow_atTop (show (0:ℝ) < 1/4 by norm_num)).comp
    (scale_tendsto.const_mul_atTop s.beta)
  have ht := (tendsto_const_nhds (x := 2*R+1)).div_atTop he
  filter_upwards [ht.eventually (ge_mem_nhds
    (half_pos (Real.sqrt_pos.mpr (half_pos s.beta))))] with k hk
  intro i a hl b z p hp hz hm
  rw [measuredShift,if_pos hl] at hm
  unfold ExactAt at hp hz
  rw [← hz,← hp,unscaled,unscaled,← sub_div,abs_div,abs_of_pos
    (Real.rpow_pos_of_pos (mul_pos s.beta (scale_pos k)) _),neg_sub_neg,abs_sub_comm]
  exact (div_le_div_of_nonneg_right hm
    (Real.rpow_pos_of_pos (mul_pos s.beta (scale_pos k)) _).le).trans hk

end Critical.Trajectory.Chart
