import Critical.JointHighRegular

/-! In the positive-height regime a whole polynomial neighbourhood
of every earlier insertion can be excluded at once. The neighbourhood
is measured in units of each insertion radius. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut.Look
open Set Point.High Classical
variable {b : Look Ω m} {K : ℝ} {v : ℕ → Look Ω m} {ω : ℕ → Space Ω}

def nearby (b : Look Ω m) (j : ℕ) :=
  Finset.univ.filter fun k => b.u ∈ Metric.ball ((b.a.r.tiles j).center k)
    (b.N^23 * Real.sqrt (b.a.r.t (j+1)))

def alarms (b : Look Ω m) : Set (Space Ω) :=
  ⋃ j ∈ Finset.range b.j, ⋃ k ∈ b.nearby j, (b.a.site j k).event

theorem nearby_bound (hb : b.Valid W φ L B J rates e K) (j : ℕ) (hj : j < b.j) :
    ((b.nearby j).card:ℝ) ≤ 3^4*b.N^92 := by
  have hw := Real.sqrt_pos.mpr (b.a.r.pos (j+1))
  have hu : Real.sqrt (b.a.r.t (j+1)) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using b.a.r.unit _ (hj.trans_le hb.level)⟩
  have hl : 1 ≤ b.N := hb.record.origin.regular.large.le
  have hp := b.a.i.length_pos
  have he := (b.a.r.tiles j).overlap hw hu (show 0 < b.N^23 by unfold N; positivity) b.u
  simp only [Set.indicator,Finset.sum_boole] at he
  refine he.trans ((pow_le_pow_left₀ (by positivity)
    (show 2*b.N^23+1 ≤ 3*b.N^23 by linarith only [one_le_pow₀ (n := 23) hl]) 4).trans_eq ?_)
  rw [mul_pow,← pow_mul]

theorem Valid.alarms (h : b.Valid W φ L B J rates e K) :
    (supply P).real b.alarms ≤ q.setup.loss.K*3^4*b.N^93*Real.exp (-(β/2)*b.N) := by
  let c := Real.exp (-(β/2)*b.N)
  have hc : 0 ≤ c := (Real.exp_pos _).le
  have hl : 0 < b.N := b.a.i.length_pos
  have he (j) (hj : j ∈ Finset.range b.j) :
      (supply P).real (⋃ k ∈ b.nearby j, (b.a.site j k).event) ≤ 3^4*b.N^92*c := by
    have hh := Finset.mem_range.mp hj
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum
      (fun k _ => priorSafe.exponential h.record h.level h.safe j hh k)).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (nearby_bound h j hh) hc
  have hk : 0 ≤ q.setup.loss.K := by
    refine le_trans ?_ q.setup.capacity
    have hg := Real.log_pos (show 1 < 1+q.setup.g by linarith only [q.setup.ratio])
    positivity
  have hj : (b.j:ℝ) ≤ q.setup.loss.K*b.N := (Nat.cast_le.mpr h.level).trans
    (b.a.r.count.trans (mul_le_mul_of_nonneg_left h.record.origin.start.low hk))
  rw [Look.alarms]
  refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum he).trans ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ 3^4*b.N^92*c)).trans_eq ?_
  unfold c
  ring

theorem rare_alarms (h : ∀ n, (v n).Valid W φ L B J rates e K)
    (hN : Tendsto (fun n => (v n).N) atTop atTop) :
    ∀ᶠ n in atTop, supply P (v n).alarms ≤
      ENNReal.ofReal (Real.exp (-(β/4)*(v n).N)) := by
  have hh := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(93:ℕ))
    (β/4) (div_pos q.setup.beta (by norm_num))).comp hN).const_mul (q.setup.loss.K*3^4)
  rw [mul_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds zero_lt_one)] with n hn
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  refine (h n).alarms.trans ?_
  simp only [Function.comp_apply,Real.rpow_natCast] at hn
  rw [← mul_assoc] at hn
  rw [show -(β/2)*(v n).N = -(β/4)*(v n).N + -(β/4)*(v n).N by ring,
    Real.exp_add,← mul_assoc]
  exact mul_le_of_le_one_left (Real.exp_pos _).le hn.le

end PointCut.Look
end Critical.Shield.Method
