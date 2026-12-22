import Critical.SpatialRestartTiltMassPrice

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

theorem compare_plain (hn : Wide N) (ha : NearHeat a (4*(H)/N)) (ht : radiusTime t ≤ 1/N)
    (hb : |b| ≤ 1/(H)^99)
    (hp : Summable (fun k => coeff a t k * C μ V k))
    (hf : ∀ k, shade (radiusTime t) k * ‖C μ V k - (b:ℂ)‖ ≤ plainSlice N r t) :
    ‖(radiusTime t:ℂ)*center μ a t V - ((2*continuum*b:ℝ):ℂ)‖ ≤
      (128*Stay.traceMass + (2*traceCost+8*spreadCost)+4)*plainSlice N r t := by
  have hh : 0 < H := by linarith only [hn.2.1]
  have hp₀ := zero_lt_one.trans_le hn.1
  have he : 1/(H)^177 ≤ plainSlice N r t := le_add_of_nonneg_right (by positivity)
  have he' : 0 ≤ plainSlice N r t := le_trans (by positivity) he
  have hw (k : I) : ‖(b:ℂ)‖ ≤ 1*(1/(H)^99) := by
    rwa [one_mul,Complex.norm_real,Real.norm_eq_abs]
  have hw' := replace (G:=fun _ => (b:ℂ)) ha (by positivity) he' (by positivity)
    hp.hasSum (amplitude_law (pos t) b) hf hw
  have hd := (defect_price hn (by norm_num : (0:ℝ) ≤ 1) (by decide : 177 ≤ 98+99)).trans
    (mul_le_mul_of_nonneg_left he (by positivity))
  refine (norm_sub_le_norm_sub_add_norm_sub _
    ((amplitude (radiusTime t)*b:ℝ):ℂ) _).trans ?_
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact (add_le_add (hw'.trans (add_le_add le_rfl hd))
    (main_price hn (pos t) ht hb (r:=r) (t:=t))).trans_eq (by ring)

theorem compare_marked (hn : Wide N) (ha : NearHeat a (4*(H)/N)) (ht : radiusTime t ≤ 1/N)
    (hs : 0 < σ) (hl : ‖L‖ ≤ 1) (hb : |b| ≤ 1/(H)^99) (hv : |v| ≤ 1/(H)^39)
    (hp : Series μ a t V)
    (hf : ∀ k, shade (radiusTime t) k * ‖d2 μ (V 0 k) (V k 0) -
      (shifted (radiusTime t) b v σ L k).2‖ ≤ σ*markedSlice N r t) :
    ‖(radiusTime t:ℂ)*(Feed.raw μ a t V 0 - 2*P μ a t V 0*Feed.B μ V 0)
      - ((σ*direction b v L:ℝ):ℂ)‖ ≤
      (128*Stay.traceMass + (2*traceCost+8*spreadCost)+36)*(σ*markedSlice N r t) := by
  have hh : 0 < H := by linarith only [hn.2.1]
  have hp₀ := zero_lt_one.trans_le hn.1
  have he : 1/(H)^118 ≤ markedSlice N r t := le_add_of_nonneg_right (by positivity)
  have he' : 0 ≤ markedSlice N r t := le_trans (by positivity) he
  have hw := replace (G:=fun k => (shifted (radiusTime t) b v σ L k).2) ha
    (by positivity) (mul_nonneg hs.le he') (by positivity)
    (hp.connected 0) (marked_law (pos t) (time_small hn ht) b v σ L) hf
    (shifted_bound hn (pos t) hs hl hb hv)
  have hd := (defect_price hn (by positivity : 0 ≤ 9*σ) (by decide : 118 ≤ 98+39)).trans
    (mul_le_mul_of_nonneg_left he (by positivity))
  refine (norm_sub_le_norm_sub_add_norm_sub _
    ((σ*amplitudeMark (radiusTime t) b v L:ℝ):ℂ) _).trans ?_
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,← mul_sub,abs_mul,abs_of_pos hs]
  exact (add_le_add (hw.trans (add_le_add le_rfl hd))
    (mul_le_mul_of_nonneg_left (marked_price hn (pos t) ht hl hb hv (r:=r) (t:=t))
      hs.le)).trans_eq (by ring)

theorem back_zero (hn : Wide N) (hs : 0 ≤ σ)
    (hz : radiusTime t * ‖Z μ V 0‖ ≤ 1/(H)^99)
    (hb : radiusTime t * ‖Feed.B μ V 0‖ ≤ σ*(1/(H)^29)) :
    ‖(radiusTime t:ℂ)*(P μ a t V 0 * Z μ V 0)‖ ≤ 2*plainSlice N r t ∧
    ‖(radiusTime t:ℂ)*(2*P μ a t V 0 * Feed.B μ V 0)‖ ≤ 4*(σ*markedSlice N r t) := by
  have hh : 0 < H := by linarith only [hn.2.1]
  have hf := pos t
  have hp : ‖P μ a t V 0‖ ≤ 2*(1/(H)^99) := by
    rw [P,norm_mul]
    exact (mul_le_mul_of_nonneg_right (coeff_bound a t 0) (norm_nonneg _)).trans
      ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left hz zero_le_two))
  simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg hf.le,Complex.norm_ofNat]
  constructor
  · rw [mul_left_comm]
    have he := (multiply hn (le_refl (1/(H)^99)) hz
      (by positivity) (by decide : 177 ≤ 99+99)).trans
      (show 1/(H)^177 ≤ plainSlice N r t from le_add_of_nonneg_right (by positivity))
    exact (mul_le_mul_of_nonneg_right hp (by positivity)).trans
      ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left he zero_le_two))
  rw [mul_left_comm (radiusTime t)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hp zero_le_two) hb (by positivity)
    (by positivity)).trans ?_
  have he := (multiply hn (le_refl (1/(H)^99)) (le_refl (1/(H)^29))
    (by positivity) (by decide : 118 ≤ 99+29)).trans
    (show 1/(H)^118 ≤ markedSlice N r t from le_add_of_nonneg_right (by positivity))
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he hs) (by norm_num : (0:ℝ) ≤ 4))
end Drift
end Critical.Tangent.Cubic.Feed.Scalar

