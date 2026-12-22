import Critical.MeterAccount

/-! Division by the constant-mode Green multiplier costs at most a
fixed multiple of the inverse microscopic time. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open RealAxis.HeatSymbol
namespace Shot
variable {X : ℝ} (p : s.Account X) (b : s.Shot y)

include b in
theorem time_upper : time (-y) ≤ 1 := by
  have hh : s.grid.logPoint s.grid.k = -β*A := final_radius (s.sample 0)
  have he := b.arc.2.trans ((s.grid.log_terminal _).trans_eq hh)
  have hy : y ≤ 0 := he.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr q.beta.le) s.pos.le)
  rw [time,neg_neg]
  exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr hy)

private theorem half {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) : t/2 ≤ 1-Real.exp (-t) := by
  have he : Real.exp (-t)*(t+1) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero])
  apply le_of_mul_le_mul_right _ (by positivity : 0 < t+1)
  nlinarith only [he,mul_le_mul_of_nonneg_left hu ht.le]

include p b

theorem inverse_width : (refValue y)⁻¹ ≤ X^4 := by
  have hh : s.startTime/2 ≤ refValue y := by
    refine (div_le_div_of_nonneg_right ((s.grid.first _ b.bound).trans
      (s.grid.onArc b.bound b.arc).before) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    simpa [refValue,cutoffGreenSymbol,freeHeatSymbol] using half (time_pos (-y)) b.time_upper
  have hp := p.pos
  rw [← one_div]
  refine (one_div_le_one_div_of_le (half_pos s.startTime_pos) hh).trans ?_
  rw [div_div_eq_mul_div,one_mul,← mul_one_div]
  exact (mul_le_mul (by linarith only [p.large] : (2:ℝ) ≤ X) p.start
    (one_div_nonneg.mpr s.startTime_pos.le) hp.le).trans_eq (by ring)

theorem score_cost : ‖e₀‖^2/refValue y^2 ≤ X^9 := by
  rw [div_eq_mul_inv,← inv_pow]
  exact (mul_le_mul p.mode (pow_le_pow_left₀ (inv_nonneg.mpr (ref_pos y).le)
    (inverse_width p b) 2) (sq_nonneg _) p.pos.le).trans_eq (by ring)

theorem resolver_cost :
    let T := time (-y)/(β/2)
    T*(8*(1+q.setup.potential/s.startTime*T)+T) ≤ X^7 := by
  let T := time (-y)/(β/2)
  have hT : T ≤ X :=
    (div_le_div_of_nonneg_right b.time_upper (half_pos q.beta).le).trans p.gap
  have ht : 0 ≤ T := div_nonneg (time_pos _).le (half_pos q.beta).le
  have hp := p.pos
  have hm := (mul_le_mul p.spread hT ht (by positivity)).trans_eq (show X^4*X = X^5 by ring)
  refine (mul_le_mul hT ?_ (by have := q.setup.bound; have := s.startTime_pos; positivity)
    hp.le).trans_eq (show X*X^6 = X^7 by ring)
  have hv : X ≤ X^5 := by simpa only [pow_one] using pow_le_pow_right₀ p.one (by decide : 1 ≤ 5)
  rw [pow_succ X 5]
  change 8*(1+q.setup.potential/s.startTime*T)+T ≤ _
  linarith only [hm,hT,hv,one_le_pow₀ p.one (n := 5),
    mul_le_mul_of_nonneg_left p.large (by positivity : 0 ≤ X^5)]

end Shot
end Gauge
end Critical.Shield.Method.Vary
