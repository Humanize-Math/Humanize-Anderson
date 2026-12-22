import Critical.TransitArcScalarMassTerminal
import Critical.TransitArcScalarMassPrepare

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


open Set
variable {tick : ℕ → ℝ} {a₀ m : ℕ} {y f : ℝ} {U : ℕ → ℝ → Channels Ω}
variable {Q : ℕ → ℝ → Coordinates.Kinetic}


def BackwardMass (μ : Measure Ω) (V : Channels Ω) (N σ r y t : ℝ)
    (L : Coordinates.Kinetic) : Prop :=
  |radiusTime t*(Z μ V 0).re + massModel (base μ V)| ≤
    Real.exp (2*(t-y))*(2*(1/Origin.root N^99)) + 3*cornerCost N r t 75 ∧
  |radiusTime t*((Feed.B μ V 0).re/σ) + massTilt (base μ V) (mark μ V σ) L| ≤
    Real.exp (2*(t-y))*(8*(1/Origin.root N^30)) + 3*cornerCost N r t 14

theorem Following.backward [IsProbabilityMeasure μ]
    (h : Following μ U a tick a₀ m N σ r y)
    (hc : Comparison μ U tick a₀ m N σ r y f)
    (hr : MassRates μ U tick a₀ m N σ r y)
    (hf : fees tick (massPlain μ U) a₀ m ≤ 1/(H)^200 ∧
      fees tick (massLinear μ U σ) a₀ m ≤ 1/(H)^200)
    (he : radiusTime y*‖Feed.B μ (U m y) 0‖ ≤ σ*(5*(1/(H)^30))) :
    Each tick a₀ m r y (fun n t =>
      BackwardMass μ (U n t) N σ r y t (actualAxis μ U σ n t)) := by
  obtain ⟨hp,hq⟩ := h.correctable hc hr
  obtain ⟨hf₀,hf₁⟩ := hc.model_changes h.directions
  have ha := hp.reverse hc.wide hc.mono hc.last (hf.1.trans (cheaper hc.wide (by decide))) hf₀
  have hb := hq.reverse hc.wide hc.mono hc.last (hf.2.trans (cheaper hc.wide (by decide))) hf₁
  have hm : m ∈ Icc a₀ m := ⟨hc.index,le_rfl⟩
  have hy : y ∈ Icc r y := ⟨hc.order,le_rfl⟩
  have ht := (h.readings m hm y hc.last hy).terminal hc.wide hc.positive
    (h.directions.small m hm y hc.last hy) (h.tiers m hm y hc.last hy) he
  intro n hn t hu hv
  have hu₀ := (Real.exp_pos (2*(t-y))).le
  exact ⟨(ha n hn t hu hv).trans (add_le_add (mul_le_mul_of_nonneg_left ht.1 hu₀) le_rfl),
    (hb n hn t hu hv).trans (add_le_add (mul_le_mul_of_nonneg_left ht.2 hu₀) le_rfl)⟩

theorem BackwardMass.interior (h : BackwardMass μ V N σ r y t L)
    (hn : Wide N) (ht : t ≤ y-Real.log N) :
    |radiusTime t*(Z μ V 0).re + massModel (base μ V)| ≤ 4*cornerCost N r t 75 ∧
    |radiusTime t*((Feed.B μ V 0).re/σ) + massTilt (base μ V) (mark μ V σ) L| ≤
      4*cornerCost N r t 14 := by
  have hp := zero_lt_one.trans_le hn.1
  have hh : 1 ≤ H := by linarith only [hn.2.1]
  have hk := zero_lt_one.trans_le hh
  have he : Real.exp (2*(t-y)) ≤ 1/(H)^200 := by
    rw [show (H)^200 = N*N by rw [show (200:ℕ) = 100+100 by decide,pow_add,hundred hp],
      one_div,show N*N = Real.exp (Real.log N+Real.log N) by rw [Real.exp_add,Real.exp_log hp],
      ← Real.exp_neg,Real.exp_le_exp]
    linarith only [ht]
  have hh₀ : 2*(1/(H)^99) ≤ 1 := by
    rw [← mul_div_assoc,div_le_one (by positivity),mul_one]
    exact (by linarith only [hn.2.1] : 2 ≤ H).trans (le_self_pow₀ hh (by decide))
  have hh₁ : 8*(1/(H)^30) ≤ 1 := by
    rw [← mul_div_assoc,div_le_one (by positivity),mul_one]
    exact (by linarith only [hn.2.1] : 8 ≤ H).trans (le_self_pow₀ hh (by decide))
  constructor
  · refine h.1.trans ?_
    have he₀ := (mul_le_of_le_one_right (Real.exp_pos (2*(t-y))).le hh₀).trans
      (he.trans (corner_unit hn (by decide : 75+100 ≤ 200) r t))
    linarith only [he₀]
  refine h.2.trans ?_
  have he₁ := (mul_le_of_le_one_right (Real.exp_pos (2*(t-y))).le hh₁).trans
    (he.trans (corner_unit hn (by decide : 14+100 ≤ 200) r t))
  linarith only [he₁]

end Critical.Tangent.Cubic.Feed.Scalar
