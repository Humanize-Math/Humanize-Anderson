import Critical.TransitArcScalarMassToll
import Critical.TransitArcScalarMeanCut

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

theorem terminal_price (hn : Wide N) (ht : t ≤ T-(3/5)*Real.log N)
    (hc : C ≤ H) (hs : 0 ≤ σ) :
    tangentSize (H) σ + 4*(Real.exp (t-T)*(C*σ)) ≤ σ*(5*(1/(H)^30)) := by
  have hp : 1 ≤ H := by linarith only [hn.2.1]
  have hh : 0 < H := zero_lt_one.trans_le hp
  have h₀ : Real.exp (t-T)*C ≤ 1/(H)^30 := by
    refine (mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le).trans
      ((mul_le_mul_of_nonneg_right (early_terminal_decay hn ht) hh.le).trans ?_)
    rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
      ← pow_succ']
    exact pow_le_pow_right₀ hp (by decide)
  rw [tangentSize,div_eq_mul_one_div]
  linarith only [mul_le_mul_of_nonneg_right h₀ hs]

theorem Midpoint.size [IsProbabilityMeasure μ] (hn : Wide N) (hs : 0 < σ)
    (ht : Ordered.tiers μ V (H) (1/Real.sqrt N) (duoScale N σ) r t)
    (h : Midpoint μ V N σ r t L) :
    |base μ V| ≤ 1/(H)^99 ∧ |mark μ V σ| ≤ 1/(H)^39 := by
  have hb := (read_pairs hn ht 0).1
  rw [h.pairs.1] at hb
  exact central_bound hs hb

theorem Midpoint.terminal [IsProbabilityMeasure μ] (hn : Wide N) (hs : 0 < σ) (hl : ‖L‖ ≤ 1)
    (ht : Ordered.tiers μ V (H) (1/Real.sqrt N) (duoScale N σ) r t)
    (h : Midpoint μ V N σ r t L)
    (he : radiusTime t*‖Feed.B μ V 0‖ ≤ σ*(5*(1/(H)^30))) :
    |radiusTime t*(Z μ V 0).re + massModel (base μ V)| ≤ 2*(1/(H)^99) ∧
    |radiusTime t*((Feed.B μ V 0).re/σ) + massTilt (base μ V) (mark μ V σ) L| ≤
      8*(1/(H)^30) := by
  obtain ⟨hb,hv⟩ := h.size hn hs ht
  have hp := pos t
  constructor
  · rw [two_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ((mass_model_price _).trans hb))
    rw [abs_mul,abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hp.le).trans h.center.plain
  refine (abs_add_le _ _).trans ?_
  have h₀ : |radiusTime t*((Feed.B μ V 0).re/σ)| ≤ 5*(1/(H)^30) := by
    rw [abs_mul,abs_of_pos hp,abs_div,abs_of_pos hs,← mul_div_assoc,div_le_iff₀ hs,mul_comm _ σ]
    exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hp.le).trans he
  refine (add_le_add h₀ (mass_tilt_price hl _ _)).trans ?_
  linarith only [hv.trans (cheaper hn (by decide : 30 ≤ 39)),hb.trans (cheaper hn (by decide : 30 ≤ 99))]

end Critical.Tangent.Cubic.Feed.Scalar
