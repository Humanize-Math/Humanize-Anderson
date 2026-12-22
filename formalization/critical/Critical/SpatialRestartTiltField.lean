import Critical.SpatialRestartTiltBeam
import Critical.TransitArcScalarTierNumerics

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
open Origin (root)

def lag (N r t : ℝ) := 1/(root N)^27 + (root N)^14*Real.exp (r-t)

theorem lag_le (hn : Wide N) (hr : r ≤ t) : lag N r t ≤ 2*(H)^14 := by
  have hh : 1 ≤ H := by linarith only [hn.2.1]
  have hw : 1/(H)^27 ≤ 1 := div_le_self zero_le_one (one_le_pow₀ hh)
  have he := mul_le_of_le_one_right (pow_nonneg (zero_le_one.trans hh) 14)
    (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hr))
  rw [lag]
  linarith only [hw,he,one_le_pow₀ (n:=14) hh]

theorem lag_price (hn : Wide N) (hs : 0 ≤ σ) (ht : u-t ≤ H)
    (h : MeanSlice μ V N σ r u t L) (k : I) :
    let s := radiusTime t
    shade s k^2*(s * ‖Feed.B μ V k + (σ:ℂ)*metricSymbol L k‖) ≤ 2*σ*lag N r t := by
  intro s
  have hh : 1 ≤ H := by linarith only [hn.2.1]
  have hp := zero_lt_one.trans_le hh
  have he : (1+(u-t))/(H)^28 ≤ 2*(1/(H)^27) := by
    refine (div_le_div_of_nonneg_right
      (show 1+(u-t) ≤ 2*H by linarith only [ht,hh]) (by positivity)).trans_eq ?_
    field_simp
    ring
  refine (h k).2.trans ?_
  rw [lag,mul_comm 2 σ,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hs
  linarith only [he,show 0 ≤ (H)^14*Real.exp (r-t) by positivity]

theorem beam_price (hn : Wide N) (hs : 0 ≤ σ) (hl : ‖L‖ ≤ 1)
    (ha : NearHeat a (4*(H)/N)) (ht : u-t ≤ H)
    (h : MeanSlice μ V N σ r u t L) (k : I) :
    ‖zed μ V a t k‖ ≤ 8*(1/(H)^91) ∧
    ‖edge μ V a t σ L k‖ ≤ 18*σ*lag N r t := by
  constructor
  · have h₀ := apply_shade_square (h 0).1 a
    have h₁ := apply_shade_square (h k).1 a
    rw [zed,norm_mul,Complex.norm_ofNat]
    exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h₁ h₀))
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  let q := coeff a t k * (Feed.B μ V k + (σ:ℂ)*metricSymbol L k)
  let z := ((main (radiusTime t) k:ℂ) - coeff a t k) * (σ:ℂ)*metricSymbol L k
  have h₀ := apply_shade_square (lag_price hn hs ht h 0) a
  have h₁ := apply_shade_square (lag_price hn hs ht h k) a
  simp only [symbol_nil,Complex.ofReal_zero,mul_zero,add_zero] at h₀
  have hh : 0 < H := by linarith only [hn.2.1]
  have he : ‖z‖ ≤ σ*(1/(H)^98) := by
    unfold z
    rw [norm_mul,norm_mul,norm_sub_rev,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs,
      Complex.norm_real,Real.norm_eq_abs]
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_left ((ha.delta hn t k).2 L hl) hs)
  have h₂ : ‖z‖ ≤ σ*lag N r t := he.trans (mul_le_mul_of_nonneg_left
    ((cheaper hn (by decide : 27 ≤ 98)).trans
      (le_add_of_nonneg_right (by positivity))) hs)
  rw [show edge μ V a t σ L k =
    2*((coeff a t 0 * Feed.B μ V 0)+q+z) by unfold edge bee blade q z;ring]
  rw [norm_mul,Complex.norm_ofNat]
  exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add h₀ h₁)) h₂)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      (by ring)

end Tilt
end Critical.Tangent.Cubic.Feed.Scalar

