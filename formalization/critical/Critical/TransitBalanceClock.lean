import Critical.TransitMeters
import Critical.AlarmFluxClock

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance transitBalanceClockInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}


/-- The order one offset at the lower end includes rounding down the cutoff length. -/
def startFee (L B : ℝ) := 1 + |Real.log (8*(L+B+1))/2|

theorem start_fee (ho : v.p.Origin W φ L B) :
    |v.p.i.length + Boot.start v| ≤ startFee L B := by
  have ht : v.p.τ = micro L B v.p.i := by
    rcases ho with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,he⟩
    exact congrArg Course.τ he |>.trans
      (congrArg (micro L B) (congrArg Course.i he).symm)
  have he : Boot.start v = Real.log (Real.sqrt (v.p.r.t 0)) := rfl
  have hh : 0 < 8*(L+B+1) := by linarith only [ho.start.hl, ho.start.hb]
  rw [he,v.p.r.start,ht,Real.log_sqrt (micro_pos ho.start.hl ho.start.hb _).le,
    micro,Real.log_div (Real.exp_pos _).ne' hh.ne',Real.log_exp,startFee]
  have hu := Nat.lt_floor_add_one v.p.i.length
  have hl := Nat.floor_le v.p.i.length_pos.le
  apply abs_le.mpr
  constructor
  · linarith only [hl,le_abs_self (Real.log (8*(L+B+1))/2)]
  · linarith only [hu,neg_le_abs (Real.log (8*(L+B+1))/2)]

private theorem quarter_abs {r : ℝ} (hr : 0 < r) : |r^(1/4:ℝ)-1| ≤ |r-1| := by
  rcases le_total r 1 with h|h
  · have hi := Real.rpow_le_rpow_of_exponent_ge hr h (by norm_num : (1:ℝ)/4 ≤ 1)
    rw [Real.rpow_one] at hi
    have hu := Real.rpow_le_one hr.le h (by norm_num : (0:ℝ) ≤ 1/4)
    rw [abs_of_nonpos (sub_nonpos.mpr hu),abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [hi]
  · have hi := Real.rpow_le_rpow_of_exponent_le h (by norm_num : (1:ℝ)/4 ≤ 1)
    rw [Real.rpow_one] at hi
    have hl := Real.one_le_rpow h (by norm_num : (0:ℝ) ≤ 1/4)
    rw [abs_of_nonneg (sub_nonneg.mpr hl),abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [hi]

private theorem close_fraction {D n c b h u v : ℝ} (hn : 1 ≤ n) (hb : 0 < b)
    (hu : b*n ≤ 2*u) (hu' : u ≤ n) (hd : 1/2 ≤ 1 + h)
    (hs : |h| ≤ 1 / Real.sqrt n) (hc : |c| ≤ D) (hv : v = h*n + u + c) :
    |v/((1+h)*n) * (n/u) - 1| ≤ (4*(1+D)/b) / Real.sqrt n := by
  have hp := zero_lt_one.trans_le hn
  have hup : 0 < u := by linarith only [hu,mul_pos hb hp]
  have hh : 0 < 1+h := by linarith only [hd]
  have hf := (abs_nonneg _).trans hc
  have h₀ : 0 < Real.sqrt n := Real.sqrt_pos.mpr hp
  have h₁ : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr hn
  rw [hv,show (h*n + u + c)/((1+h)*n) * (n/u) - 1 =
    (h*(n-u)+c)/((1+h)*u) by field_simp; ring,
    abs_div,abs_of_pos (mul_pos hh hup),div_le_div_iff₀ (mul_pos hh hup) h₀,
    div_mul_eq_mul_div,le_div_iff₀ hb]
  have hs' : |h*(n-u)+c| ≤ (1+D)*Real.sqrt n := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hu')]
    have he := mul_le_mul hs (sub_le_self n hup.le) (sub_nonneg.mpr hu')
      (show 0 ≤ 1/Real.sqrt n by positivity)
    rw [show (1:ℝ) / Real.sqrt n * n = Real.sqrt n by
      rw [div_mul_eq_mul_div,one_mul,div_eq_iff h₀.ne',← sq,Real.sq_sqrt hp.le]] at he
    linarith only [he,hc,mul_le_mul_of_nonneg_left h₁ hf]
  have hl : b*n ≤ 4*((1+h)*u) := by
    linarith only [hu,mul_le_mul_of_nonneg_right hd hup.le]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hs' h₀.le) hb.le).trans ?_
  rw [mul_assoc (1+D),← sq,Real.sq_sqrt hp.le]
  linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ 1+D by positivity)]

theorem quarter_error (ho : v.p.Origin W φ L B) (hj : v.j+1 = v.p.r.k)
    (hn : 1 ≤ v.p.i.length) (hx : |v.p.x| ≤ 1/Real.sqrt v.p.i.length) :
    |multiplier v * v.p.quarter - 1| ≤ (4*(1+startFee L B)/β) / Real.sqrt v.p.i.length := by
  have hp : 0 < v.p.N := by linarith only [ho.high,v.p.i.length_pos]
  have hm := mul_pos q.beta hp
  have he := horizon_pos ho
  have hr := remaining_pos ho le_rfl
  have ht : Scan.top v 0 = -β*v.p.N := by
    change Real.log (Real.sqrt (v.p.r.t (v.j+1))) = _
    rw [hj,v.p.r.stop,Real.sqrt_eq_rpow,← Real.exp_mul,Real.log_exp]
    ring
  change |((remaining v (Scan.top v 0))^(1/4:ℝ)/horizon v^(1/4:ℝ)) *
    (v.p.i.length/(β*v.p.N))^(1/4:ℝ)-1| ≤ _
  rw [← Real.div_rpow hr.le he.le, ← Real.mul_rpow (div_nonneg hr.le he.le)
    (div_nonneg v.p.i.length_pos.le hm.le)]
  refine (quarter_abs (mul_pos (div_pos hr he) (div_pos v.p.i.length_pos hm))).trans
    (close_fraction hn q.beta ?_ ?_ ?_ hx (start_fee ho) ?_)
  · linarith only [mul_le_mul_of_nonneg_left ho.high q.beta.le]
  · exact (mul_le_of_le_one_left hp.le q.short).trans ho.start.low
  · linarith only [q.short,(abs_le.mp ho.clock).1]
  · rw [remaining,ht,horizon]
    ring

end Critical.Shield.Alarm.OffBall.Source.Mark

