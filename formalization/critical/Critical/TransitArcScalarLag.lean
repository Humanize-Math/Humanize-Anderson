import Critical.TransitArcScalarPayments
import Critical.TransitArcScalarMismatch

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


theorem lag_bound (hn : Wide N) (hs : 0 < s) (hu : s ≤ 1/N) (hl : ‖L‖ ≤ 1)
    (hb : |b| ≤ 1/(H)^99) (hv : |v| ≤ 1/(H)^25)
    (hg : |β| ≤ cornerCost N r t 91) (hx : |ν| ≤ cornerCost N r t 17) (k : I) :
    |plainLag s b β k| ≤ cornerCost N r t 124 * weight s k ∧
    |markedLag s b v β ν L k| ≤ cornerCost N r t 114 * weight s k := by
  have hh : 256 ≤ H := by linarith only [hn.2.1]
  have hw : s ≤ weight s k := warm_small hs.le k
  have hb₁ := corner_product hn (by decide : 125 ≤ 99+91) hb hg
  have hb₂ := corner_product hn (by decide : 115 ≤ 25+91) hv hg
  have hb₃ := corner_product hn (by decide : 115 ≤ 99+17) hb hx
  have hb₄ := corner_product hn (by decide : 115 ≤ 99+91) hb hg
  have h₀ : |b| * |b| * s ≤ cornerCost N r t 115 := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul hb hb (abs_nonneg _) ((abs_nonneg _).trans hb)) hs.le).trans ?_
    rw [one_div_mul_one_div,← pow_add]
    unfold cornerCost
    exact mul_le_mul (cheaper hn (by decide : 115 ≤ 99+99)) (hu.trans
      (le_add_of_nonneg_right (Real.exp_pos _).le)) hs.le
        (by have : 0 < H := by linarith only [hh]
            positivity)
  have hc {i j : ℕ} (h : i+1 ≤ j) :
      256*(cornerCost N r t j*s) ≤ cornerCost N r t i * weight s k := by
    rw [← mul_assoc]
    exact mul_le_mul (corner_absorb hn h hh) hw hs.le (corner_pos hn r t i).le
  have hk := kernel_bound hs k
  constructor
  · rw [plainLag,abs_neg,abs_mul,abs_mul,abs_mul,abs_of_pos zero_lt_two,
      mul_assoc (2:ℝ) |b|]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hb₁ zero_le_two) hk
      (abs_nonneg _) (mul_nonneg zero_le_two (corner_pos hn r t 125).le)).trans ?_
    refine le_trans ?_ (hc (by decide : 124+1 ≤ 125))
    linarith only [mul_nonneg (corner_pos hn r t 125).le hs.le]
  have h₁ : |b^2 * mismatch s L k| ≤ 64*(cornerCost N r t 115*s) := by
    rw [abs_mul,sq b,abs_mul]
    refine (mul_le_mul_of_nonneg_left (mismatch_bound hs hl k) (by positivity :
      0 ≤ |b| * |b|)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right h₀ hs.le]
  have h₂ : |2*β*v+2*b*ν| ≤ 4*cornerCost N r t 115 := by
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul,abs_of_pos (zero_lt_two : (0:ℝ) < 2)]
    linarith only [hb₂,hb₃]
  have hd := corner_pos hn r t 115
  have h₃ : |(2*β*v+2*b*ν)*kernelSum s k| ≤ 4*cornerCost N r t 115*(6*s) := by
    rw [abs_mul]
    exact mul_le_mul h₂ hk (abs_nonneg _) (mul_nonneg (by norm_num) hd.le)
  have h₄ : |2*b*β*insertedSum s L k| ≤ 2*cornerCost N r t 115*(64*s) := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos zero_lt_two,mul_assoc (2:ℝ) |b|]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hb₄ zero_le_two) (insertion_bound hs hl k)
      (abs_nonneg _) (mul_nonneg zero_le_two hd.le)
  unfold markedLag
  refine (abs_sub _ _).trans ((add_le_add h₁ ((abs_add_le _ _).trans
    (add_le_add h₃ h₄))).trans (le_trans ?_ (hc (by decide : 114+1 ≤ 115))))
  linarith only [mul_nonneg hd.le hs.le]

end Critical.Tangent.Cubic.Feed.Scalar
