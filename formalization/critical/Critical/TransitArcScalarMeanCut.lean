import Critical.TransitArcScalarTailResponse

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 440000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω} {Y : ℝ → Channels Ω}
variable {K N σ d e r : ℝ} {x L : Coordinates.Kinetic}
open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos continuum)
open LinearFlow.Meter.Trace
local notation "I" => Grid 4

open Origin
local notation "H" => Origin.root N
variable {b v s : ℝ}

open LinearFlow.Meter (metricSymbol)
open Shield.Alarm.Mass (radius_deriv)
variable {B V₀ : ℝ → ℝ} {β ν : ℝ}


variable {T C : ℝ}

theorem early_terminal_decay (hn : Wide N) (ht : t ≤ T-(3/5)*Real.log N) :
    Real.exp (t-T) ≤ 1/(H)^60 := by
  have hp := zero_lt_one.trans_le hn.1
  unfold Origin.root
  rw [← Real.rpow_mul_natCast hp.le,Real.rpow_def_of_pos hp,one_div,
    ← Real.exp_neg,Real.exp_le_exp]
  push_cast
  linarith only [ht]

theorem early_terminal_mass (hn : Wide N) (ht : t ≤ T-(3/5)*Real.log N)
    (hc : C ≤ H) (hs : 0 ≤ σ) :
    tangentSize (H) σ + 4*(Real.exp (t-T)*(C*σ)) ≤ σ/(H)^29 := by
  have hp : 1 ≤ H := by linarith only [hn.2.1]
  have hh : 0 < H := zero_lt_one.trans_le hp
  have h₀ : Real.exp (t-T)*C ≤ 1/(H)^30 := by
    refine (mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le).trans
      ((mul_le_mul_of_nonneg_right (early_terminal_decay hn ht) hh.le).trans ?_)
    rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
      ← pow_succ']
    exact pow_le_pow_right₀ hp (by decide)
  have h₁ : 5*(1/(H)^30) ≤ 1/(H)^29 := by
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul,pow_succ' (H) 29]
    exact mul_le_mul_of_nonneg_right (by linarith only [hn.2.1] : 5 ≤ H) (by positivity)
  rw [tangentSize,div_eq_mul_one_div,div_eq_mul_one_div σ]
  linarith only [mul_le_mul_of_nonneg_right h₀ hs,mul_le_mul_of_nonneg_right h₁ hs]

end Critical.Tangent.Cubic.Feed.Scalar
