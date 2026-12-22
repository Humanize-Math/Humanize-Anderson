import Critical.SpatialRestartTiltMassRate
import PaperAlignment.CommonSafePair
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
def safePlainSlice (N r t : ℝ) :=
  1/Origin.root N^147 + 1/Origin.root N^86 * Real.exp (r-t)

theorem safePlainSlice_le (hn : Wide N) (r t : ℝ) :
    plainSlice N r t ≤ safePlainSlice N r t :=
  add_le_add (cheaper hn (by decide : 147 ≤ 177)) le_rfl

theorem safe_defect_price (hn : Wide N) (hc : 0 ≤ d) (he : m ≤ 49+i₀) :
    (4/(H)^50)*(256*Stay.traceMass)*(d*(1/(H)^i₀)) ≤
      4*d*(1/(H)^m) := by
  have hh : 0 < H := by linarith only [hn.2.1]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hn.2.2 (by positivity : 0 ≤ 4/(H)^50))
      (by positivity : 0 ≤ d*(1/(H)^i₀))).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (cheaper hn he) (by positivity))
  rw [pow_add]
  field_simp
  ring

theorem safe_compare_plain (hn : Wide N) (ha : NearHeat a (4/(H)^50)) (ht : radiusTime t ≤ 1/N)
    (hb : |b| ≤ 1/(H)^99)
    (hp : Summable (fun k => coeff a t k * C μ V k))
    (hf : ∀ k, shade (radiusTime t) k * ‖C μ V k - (b:ℂ)‖ ≤ plainSlice N r t) :
    ‖(radiusTime t:ℂ)*center μ a t V - ((2*continuum*b:ℝ):ℂ)‖ ≤
      (128*Stay.traceMass + (2*traceCost+8*spreadCost)+4)*safePlainSlice N r t := by
  have hh : 0 < H := by linarith only [hn.2.1]
  have he : 1/(H)^147 ≤ safePlainSlice N r t := le_add_of_nonneg_right (by positivity)
  have he' : 0 ≤ safePlainSlice N r t := le_trans (by positivity) he
  have hw₀ := safePlainSlice_le hn r t
  have hw (k : I) : ‖(b:ℂ)‖ ≤ 1*(1/(H)^99) := by
    rwa [one_mul,Complex.norm_real,Real.norm_eq_abs]
  have hw' := replace (G:=fun _ => (b:ℂ)) ha (by positivity) he' (by positivity)
    hp.hasSum (amplitude_law (pos t) b) (fun k => (hf k).trans hw₀) hw
  have hd := (safe_defect_price hn (by norm_num : (0:ℝ) ≤ 1) (by decide : 147 ≤ 49+99)).trans
    (mul_le_mul_of_nonneg_left he (by positivity))
  refine (norm_sub_le_norm_sub_add_norm_sub _
    ((amplitude (radiusTime t)*b:ℝ):ℂ) _).trans ?_
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact (add_le_add (hw'.trans (add_le_add le_rfl hd))
    ((main_price hn (pos t) ht hb (r:=r) (t:=t)).trans (mul_le_mul_of_nonneg_left hw₀
       (by have ha := traceCost_positive; have hx := spreadCost_pos; positivity)))).trans_eq (by ring)

theorem safe_compare_marked (hn : Wide N) (ha : NearHeat a (4/(H)^50)) (ht : radiusTime t ≤ 1/N)
    (hs : 0 < σ) (hl : ‖L‖ ≤ 1) (hb : |b| ≤ 1/(H)^99) (hv : |v| ≤ 1/(H)^75)
    (hp : Series μ a t V)
    (hf : ∀ k, shade (radiusTime t) k * ‖d2 μ (V 0 k) (V k 0) -
      (shifted (radiusTime t) b v σ L k).2‖ ≤ σ*markedSlice N r t) :
    ‖(radiusTime t:ℂ)*(Feed.raw μ a t V 0 - 2*P μ a t V 0*Feed.B μ V 0)
      - ((σ*direction b v L:ℝ):ℂ)‖ ≤
      (128*Stay.traceMass + (2*traceCost+8*spreadCost)+36)*(σ*markedSlice N r t) := by
  have hh : 0 < H := by linarith only [hn.2.1]
  have he : 1/(H)^118 ≤ markedSlice N r t := le_add_of_nonneg_right (by positivity)
  have he' : 0 ≤ markedSlice N r t := le_trans (by positivity) he
  have hw := replace (G:=fun k => (shifted (radiusTime t) b v σ L k).2) ha
    (by positivity) (mul_nonneg hs.le he') (by positivity)
    (hp.connected 0) (marked_law (pos t) (time_small hn ht) b v σ L) hf
    (fun k => (safe_shifted hn hs (pos t) hl hb hv k).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hs] : σ ≤ 9*σ) (by positivity)))
  have hd := (safe_defect_price hn (by positivity : 0 ≤ 9*σ) (by decide : 118 ≤ 49+74)).trans
    (mul_le_mul_of_nonneg_left he (by positivity))
  refine (norm_sub_le_norm_sub_add_norm_sub _
    ((σ*amplitudeMark (radiusTime t) b v L:ℝ):ℂ) _).trans ?_
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,← mul_sub,abs_mul,abs_of_pos hs]
  exact (add_le_add (hw.trans (add_le_add le_rfl hd))
    (mul_le_mul_of_nonneg_left (marked_price hn (pos t) ht hl hb (hv.trans (cheaper hn (by decide))) (r:=r) (t:=t))
      hs.le)).trans_eq (by ring)
end Drift
end Critical.Tangent.Cubic.Feed.Scalar
