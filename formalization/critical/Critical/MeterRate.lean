import Critical.MeterOscillation

/-! The terminal quarter-power contraction absorbs the full two-point
kernel scaling and the exclusions, uniformly in the chosen radius. -/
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

open Trajectory (Rules)
namespace Shot
variable {r : Rules} {C σ D : ℝ}

theorem read_cost (hb : 0 < β) (hu : β ≤ 1/100000000)
    (hc : 0 ≤ C) (hr : r.c ≤ 1/16)
    (hn : 32*C*(1+8/β)^2 ≤ N) (ha : N ≤ A)
    (hy : -2*β*N ≤ y) (hs : σ ≤ -A/2)
    (hd : D ≤ C*Real.exp ((σ-y)/4)) :
    D*(1+8/β)^2/RealAxis.HeatSymbol.time (-y)^3 + 6*Real.exp (-A) ≤ cost r N := by
  have hn' : 0 ≤ N := (by positivity : 0 ≤ 32*C*(1+8/β)^2).trans hn
  have hf : C*(1+8/β)^2 ≤ Real.exp (N/32) := by
    linarith only [hn,Real.add_one_le_exp (N/32)]
  have he : N/32 + (σ-y)/4 - 6*y ≤ -r.c*N := by
    linarith only [hn',ha,hy,hs,mul_le_mul_of_nonneg_right hr hn',
      mul_le_mul_of_nonneg_right hu hn']
  have hp : D*(1+8/β)^2/RealAxis.HeatSymbol.time (-y)^3 ≤ Real.exp (-r.c*N) := by
    rw [RealAxis.HeatSymbol.time,neg_neg,← pow_mul,← Real.exp_nat_mul]
    norm_num
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd (sq_nonneg _))
      (Real.exp_pos _).le).trans ?_
    rw [mul_right_comm C]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le)
      (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,← Real.exp_sub,Real.exp_le_exp]
    exact he.trans_eq (neg_mul _ _)
  have hx : Real.exp (-A) ≤ Real.exp (-r.c*N) := Real.exp_le_exp.mpr
    (by linarith only [ha,hn',mul_le_mul_of_nonneg_right hr hn'])
  rw [cost]
  linarith only [hp,hx,mul_le_mul_of_nonneg_right r.size (Real.exp_pos (-r.c*N)).le,
    Real.exp_pos (-r.c*N)]

theorem short_scale (s : Gauge W φ m B A) :
    Real.log (Real.sqrt s.startTime) ≤ -A/2 := by
  rw [startTime,micro,record_length,Real.log_sqrt (by have hb := (s.start 0).hb; positivity),
    Real.log_div (Real.exp_pos _).ne' (by have hb := (s.start 0).hb; positivity),
    Real.log_exp]
  have hb := (s.start 0).hb
  have hl := Real.log_nonneg (show 1 ≤ 8*(2+1+B+1) by linarith only [hb])
  have hn : A < (⌊A⌋₊:ℝ)+1 := Nat.lt_floor_add_one A
  apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 2)
  exact (sub_le_self _ hl).trans (by linarith only [hn,s.pos])

end Shot
end Gauge
end Critical.Shield.Method.Vary
