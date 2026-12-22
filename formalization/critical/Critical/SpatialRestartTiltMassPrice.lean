import Critical.SpatialRestartTiltMass
import Critical.TransitArcScalarShiftBounds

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

namespace Drift
open LinearFlow.Meter.Trace
open Shield.Alarm.Mass (continuum)
variable {b v : ℝ}

variable {i₀ j₀ m : ℕ}

def price := 128*Stay.traceMass + (2*traceCost+8*spreadCost)+40

theorem price_pos : 0 < price := by
  have ha := Stay.traceMass_nonneg
  have hb := traceCost_positive
  have hc := spreadCost_pos
  unfold price
  positivity

theorem multiply (hn : Wide N) (hd : d ≤ 1/(H)^i₀) (he : e ≤ 1/(H)^j₀)
    (hp : 0 ≤ e) (hf : m ≤ i₀+j₀) :
    d*e ≤ 1/(H)^m := by
  have hh : 0 < H := by linarith only [hn.2.1]
  refine (mul_le_mul hd he hp (by positivity)).trans ?_
  rw [one_div_mul_one_div,← pow_add]
  exact cheaper hn hf

theorem defect_price (hn : Wide N) (hc : 0 ≤ d) (he : m ≤ 98+i₀) :
    (4*(H)/N)*(256*Stay.traceMass)*(d*(1/(H)^i₀)) ≤
      4*d*(1/(H)^m) := by
  have hp := zero_lt_one.trans_le hn.1
  have hh : 0 < H := by linarith only [hn.2.1]
  have hw : (H)^100 = N := Origin.hundred hp
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hn.2.2 (by positivity : 0 ≤ 4*(H)/N))
      (by positivity : 0 ≤ d*(1/(H)^i₀))).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (cheaper hn he) (by positivity))
  rw [show 4*(H)/N=4*(H)/(H)^100 by rw [hw],pow_add]
  field_simp
  ring

theorem weighted_time (hn : Wide N) (ht : s ≤ 1/N) :
    s ≤ 1/(H)^100 := by
  rw [Origin.hundred (zero_lt_one.trans_le hn.1)]
  exact ht

theorem weighted_root (hn : Wide N) (ht : s ≤ 1/N) :
    Real.sqrt s ≤ 1/(H)^50 := by
  have hh : 0 < H := by linarith only [hn.2.1]
  exact Real.sqrt_le_iff.mpr ⟨by positivity,by
    rw [div_pow,one_pow,← pow_mul]
    exact weighted_time hn ht⟩

theorem time_small (hn : Wide N) (ht : s ≤ 1/N) : s ≤ 1/12 := by
  have hp := zero_lt_one.trans_le hn.1
  have hh : 1 ≤ H := by linarith only [hn.2.1]
  refine ht.trans (one_div_le_one_div_of_le (by norm_num) ?_)
  rw [← Origin.hundred hp]
  exact le_trans (by linarith only [hn.2.1] : 12 ≤ H) (le_self_pow₀ hh (by decide))

theorem main_price (hn : Wide N) (hs : 0 < s) (hu : s ≤ 1/N)
    (hb : |b| ≤ 1/(H)^99) :
    |amplitude s*b - 2*continuum*b| ≤
      (2*traceCost+8*spreadCost)*plainSlice N r t := by
  have ht := traceCost_positive
  have hx := spreadCost_pos
  have hh : 0 < H := by linarith only [hn.2.1]
  have hc := multiply hn (weighted_time hn hu) hb (abs_nonneg _)
    (by decide : 177 ≤ 100+99)
  refine (amplitude_rate hs ((time_small hn hu).trans (by norm_num)) b).trans ?_
  rw [mul_assoc]
  exact mul_le_mul (le_add_of_nonneg_right (by positivity))
    (hc.trans (le_add_of_nonneg_right (by positivity))) (by positivity)
    (by positivity)

theorem marked_price (hn : Wide N) (hs : 0 < s) (hu : s ≤ 1/N)
    (hl : ‖L‖ ≤ 1) (hb : |b| ≤ 1/(H)^99) (hv : |v| ≤ 1/(H)^39) :
    |amplitudeMark s b v L - direction b v L| ≤
      (2*traceCost+8*spreadCost)*markedSlice N r t := by
  have ht := traceCost_positive
  have hx := spreadCost_pos
  have hh : 0 < H := by linarith only [hn.2.1]
  have hc := multiply hn (weighted_time hn hu) hv (abs_nonneg _)
    (by decide : 118 ≤ 100+39)
  have he := multiply hn (weighted_root hn hu) hb (abs_nonneg _)
    (by decide : 118 ≤ 50+99)
  have hm : 1/(H)^118 ≤ markedSlice N r t := le_add_of_nonneg_right (by positivity)
  refine (direction_rate hs (time_small hn hu) hl b v).trans ?_
  rw [add_mul,mul_assoc,mul_assoc (8*spreadCost)]
  exact add_le_add (mul_le_mul_of_nonneg_left (hc.trans hm) (by positivity))
    (mul_le_mul_of_nonneg_left (he.trans hm) (by positivity))

theorem shifted_bound (hn : Wide N) (hs : 0 < s) (hσ : 0 < σ)
    (hl : ‖L‖ ≤ 1) (hb : |b| ≤ 1/(H)^99) (hv : |v| ≤ 1/(H)^39) (k : I) :
    ‖(shifted s b v σ L k).2‖ ≤ (9*σ)*(1/(H)^39) := by
  simp only [shifted,central,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hσ]
  rw [show 9*σ*(1/(H)^39)=σ*(9*(1/(H)^39)) by ring]
  apply mul_le_mul_of_nonneg_left _ hσ.le
  refine (abs_sub _ _).trans ?_
  have hi : |tiltAt s L k| ≤ 4 := insertion_le hs hl k
  rw [abs_mul,abs_mul,abs_of_pos (zero_lt_two : (0:ℝ) < 2)]
  have hr := hb.trans (cheaper hn (by decide : 39 ≤ 99))
  exact (add_le_add hv (mul_le_mul (mul_le_mul_of_nonneg_left hi zero_le_two)
    hr (abs_nonneg _) (by norm_num))).trans_eq (by ring)
end Drift
end Critical.Tangent.Cubic.Feed.Scalar

