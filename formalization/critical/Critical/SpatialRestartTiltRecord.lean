import Critical.SpatialRestartTiltBeam
import Critical.TransitArcScalarShapeBound

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 550000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω} {Y : ℕ → ℝ → Channels Ω}
variable {K N σ d e r s u : ℝ} {x L : Coordinates.Kinetic}
open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)
open LinearFlow.Meter (metricSymbol)
open Warm (leg shade shade_pos)
local notation "I" => Grid 4
local notation "H" => Origin.root N
variable {k i j l : I}

namespace Tilt
variable {m : I}

def skew (s σ : ℝ) (L : Coordinates.Kinetic) (k : I) : ℂ :=
  2*(σ:ℂ)*tiltAt s L k

theorem skew_bound (hσ : 0 ≤ σ) (hL : ‖L‖ ≤ 1) (hs : 0 < s) (k : I) :
    ‖skew s σ L k‖ ≤ 8*σ := by
  rw [skew,norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_of_nonneg hσ,
    Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (LinearFlow.Meter.Trace.insertion_le hs hL k)
    (by positivity : 0 ≤ 2*σ)).trans_eq (by ring)

theorem skew_small (hσ : 0 ≤ σ) (hL : ‖L‖ ≤ 1) (hs : 0 < s) (k : I) :
    ‖skew s σ L k‖ ≤ 8*σ*(s*frequency k) := by
  rw [skew,norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_of_nonneg hσ,
    Complex.norm_real,Real.norm_eq_abs,tiltAt,abs_mul,abs_of_pos
      (cutoffGreenSymbol_pos hs (massiveFrequency_pos zero_lt_one k))]
  have hf : 0 ≤ frequency k := squareSum_nonneg _
  have hx : |metricSymbol L k| ≤ 4*frequency k := by
    refine (LinearFlow.Meter.symbol_cost L k).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hL hf]
  have hk : cutoffGreenSymbol s (massiveFrequency 1 k) ≤ s := by
    have hp := massiveFrequency_pos zero_lt_one k
    rw [cutoffGreenSymbol,div_le_iff₀ hp]
    unfold freeHeatSymbol
    linarith only [Real.add_one_le_exp (-s*massiveFrequency 1 k)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hx hk
    (cutoffGreenSymbol_pos hs (massiveFrequency_pos zero_lt_one k)).le (by positivity))
      (by positivity : 0 ≤ 2*σ)).trans_eq (by ring)

theorem skew_deriv (t σ : ℝ) (L : Coordinates.Kinetic) (k : I) :
    HasDerivAt (fun z => skew (radiusTime z) σ L k) (blade (radiusTime t) σ L k) t := by
  have he := ((green_speed (massiveFrequency_pos zero_lt_one k) t).const_mul
    (metricSymbol L k)).ofReal_comp.const_mul (2*(σ:ℂ))
  convert he using 1
  unfold blade main
  push_cast
  ring

def plainError (μ : Measure Ω) (V : Channels Ω) (i j l m : I) : ℂ :=
  (port μ V i j l m).1 + (port μ V (-i) (-j) (-l) (-m)).1 - 2*(port μ V 0 0 0 0).1

def markedError (μ : Measure Ω) (V : Channels Ω) (s σ : ℝ) (L : Coordinates.Kinetic)
    (k i j l m : I) : ℂ :=
  (port μ V i j l m).2 + (port μ V (-i) (-j) (-l) (-m)).2 - 2*(port μ V 0 0 0 0).2 +
  skew s σ L k * ((port μ V i j l m).1 + (port μ V (-i) (-j) (-l) (-m)).1)

structure PathRate (μ : Measure Ω) (V : ℝ → Channels Ω) (a : RealAxis.HeatSymbol) (t : ℝ) : Prop where
  phase : Parity μ (V t) a t
  cycle : ∀ i j l m : I, i+l=j+m →
    Dynamics a t (fun z => port μ (V z) i j l m)
      (force μ (V t) i j l m) (poles μ (V t) a t i j l m)

theorem PathRate.raw {W : ℝ → Channels Ω} (p : PathRate μ W a t) (h : Layout k i j l m) :
    ∃ b : Column,
    HasSum (fun w => coeff a t w • force μ (W t) i j l m w) b ∧
    HasDerivAt (fun z => (port μ (W z) i j l m).1)
      (b.1+(port μ (W t) i j l m).1*zed μ (W t) a t k) t ∧
    HasDerivAt (fun z => (port μ (W z) i j l m).2)
      (b.2+((port μ (W t) i j l m).2*zed μ (W t) a t k+
        (port μ (W t) i j l m).1*bee μ (W t) a t k)) t := by
  have he := p.cycle i j l m h.balance
  refine ⟨_,he.source,?_,?_⟩
  · rw [poles_eq h p.phase,Prod.fst_sub,show
      (cross (port μ (W t) i j l m) (zed μ (W t) a t k,bee μ (W t) a t k)).1 =
      (port μ (W t) i j l m).1 * zed μ (W t) a t k from rfl,sub_add_cancel]
    exact he.plain
  rw [poles_eq h p.phase,Prod.snd_sub]
  simp only [cross,sub_add_cancel]
  exact he.marked

end Tilt
end Critical.Tangent.Cubic.Feed.Scalar

