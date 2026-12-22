import Critical.TransitArcLoopLines
import Critical.TransitArcTurnCost

noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcScalarFaceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)
namespace Feed.Scalar
open Warm
variable {U V : Channels Ω} {X Y : Tap → Slot Ω} {N s D σ : ℝ}

def base (μ : Measure Ω) (V : Channels Ω) := (plain μ V 0 0).re
def mark (μ : Measure Ω) (V : Channels Ω) (σ : ℝ) := (marked μ V 0 0).re / σ

theorem base_shift (μ : Measure Ω) (V : Channels Ω) (s : ℝ) :
    C μ (slots s V) 0 = plain μ V 0 0 := by
  rw [raw_smooth,shade,zero,one_pow,Complex.ofReal_one,one_mul]
  rfl

theorem mark_shift (μ : Measure Ω) (V : Channels Ω) (s : ℝ) :
    marked μ (slots s V) 0 0 = marked μ V 0 0 := by
  rw [marked_smoothed,shade,zero,one_pow,Complex.ofReal_one,one_mul,one_mul]

theorem boundary [IsFiniteMeasure μ] (h : Boundary μ X Y s D σ)
    (hx : Line μ X) (hy : Line μ Y) (hu : bands X = slots s U) (hv : bands Y = slots s V)
    (hd : 0 ≤ D) (hs : 0 < σ) :
    |base μ V - base μ U| ≤ D ∧ |mark μ V σ - mark μ U σ| ≤ D := by
  have hb := read_bound hd ((raw_pay hx hy 0).trans h.core)
  have hc := read_bound (mul_nonneg hd hs.le) ((pulse_pay hx hy 0).trans h.pair)
  rw [hu,hv,base_shift,base_shift] at hb
  rw [hu,hv,mark_shift,mark_shift] at hc
  constructor
  · rw [base,base,← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans hb
  rw [mark,mark,← sub_div,abs_div,abs_of_pos hs,div_le_iff₀ hs,← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans hc

theorem small [IsFiniteMeasure μ]
    (h : Costs μ X s (allowanceScale N) (1/Real.sqrt N) (duoScale N σ))
    (hx : Line μ X) (hv : bands X = slots s V)
    (hn : Wide N) (hs : 0 < σ) :
    |mark μ V σ| ≤ 1/Origin.root N^25 := by
  have hp := zero_lt_one.trans_le hn.1
  have hr : 1 ≤ Origin.root N := by linarith only [hn.2.1]
  have hh := zero_lt_one.trans_le hr
  have hd : 0 ≤ allowanceScale N := by unfold allowanceScale;positivity
  have ht : 0 ≤ duoScale N σ := by unfold duoScale;positivity
  have hc : ‖marked μ (bands X) 0 0‖ ≤ allowanceScale N*(1/Real.sqrt N)*duoScale N σ :=
    read_bound (by positivity) ((hx.couple hx (0,0) (0,0)).trans h.second')
  rw [hv,mark_shift] at hc
  rw [mark,abs_div,abs_of_pos hs,div_le_iff₀ hs]
  refine (Complex.abs_re_le_norm _).trans (hc.trans
    ((mul_le_mul_of_nonneg_right hn.external.1 ht).trans ?_))
  rw [duoScale]
  refine le_trans (b:=1/Origin.root N^39*σ) (le_of_eq (by field_simp;ring)) ?_
  exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ hr (by decide))) hs.le

end Feed.Scalar
end Critical.Tangent.Cubic
