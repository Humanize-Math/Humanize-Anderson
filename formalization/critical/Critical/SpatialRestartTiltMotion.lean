import Critical.SpatialRestartTiltField
import Critical.SpatialRestartTiltBudget
import Critical.SpatialRestartTiltBands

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

theorem blade_small (hs : 0 ≤ σ) (hu : 0 < s) (hl : ‖L‖ ≤ 1) (k : I) :
    ‖blade s σ L k‖ ≤ 16*σ*(s*frequency k) := by
  have hp := massiveFrequency_pos zero_lt_one k
  have hf : 0 ≤ frequency k := squareSum_nonneg _
  have hx : |metricSymbol L k| ≤ 4*frequency k := by
    refine (LinearFlow.Meter.symbol_cost L k).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hl hf]
  have hw : 0 < main s k := mul_pos (by positivity) (Real.exp_pos _)
  have he : main s k ≤ 2*s := mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.le) hp.le))
  simp only [blade,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs,
    Complex.norm_ofNat,abs_of_pos hw]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (by norm_num : (0:ℝ) ≤ 2)) hs) hx (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem edge_move (hn : Wide N) (hs : 0 ≤ σ) (hl : ‖L‖ ≤ 1)
    (ha : NearHeat a (4*(H)/N)) (ht : u-t ≤ H) (hr : r ≤ t)
    (h : MeanSlice μ V N σ r u t L) (hg : Smooth μ V (radiusTime t) N σ) (k : I) :
    ‖edge μ V a t σ L k - edge μ V a t σ L 0‖ ≤
      120*((H)^15*σ)*(radiusTime t*frequency k) := by
  let s := radiusTime t
  have hh : 1 ≤ H := by linarith only [hn.2.1]
  have he := pow_le_pow_right₀ hh (by decide : 14 ≤ 15)
  have hf : 0 ≤ frequency k := squareSum_nonneg _
  have hp : 0 < s := pos _
  have hx := (lag_le hn hr).trans (mul_le_mul_of_nonneg_left he (by norm_num))
  have h₀ := lag_price hn hs ht h 0
  simp only [symbol_nil,Complex.ofReal_zero,mul_zero,add_zero,shade_nil,one_pow,one_mul] at h₀
  by_cases hk : s*frequency k ≤ 1
  · have hb := hg.mean k hk
    have hu := mul_le_mul_of_nonneg_right (coeff_change a t k) (norm_nonneg (Feed.B μ V 0))
    have hw := mul_le_mul_of_nonneg_right (heat_linear a t k)
      (norm_nonneg (Feed.B μ V k - Feed.B μ V 0))
    have hy := mul_le_mul_of_nonneg_right (h₀.trans
      (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2*σ)))
      (mul_nonneg hp.le hf)
    let T := coeff a t k*(Feed.B μ V k-Feed.B μ V 0)
    let Z := (coeff a t k-coeff a t 0)*Feed.B μ V 0
    rw [show edge μ V a t σ L k - edge μ V a t σ L 0 = 2*(T+Z)+blade s σ L k by
      unfold edge bee T Z s;rw [blade_nil];ring]
    refine (norm_add_le _ _).trans (le_trans (add_le_add le_rfl (blade_small hs hp hl k)) ?_)
    rw [norm_mul,Complex.norm_ofNat]
    refine (add_le_add (mul_le_mul_of_nonneg_left (norm_add_le T Z) zero_le_two) le_rfl).trans ?_
    unfold T Z s
    rw [norm_mul,norm_mul]
    unfold s at hy
    linarith only [hu,hw,hy,hb,mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=15) hh)
      (mul_nonneg hs (mul_nonneg (pos t).le hf))]
  have hb (j : I) := (beam_price hn hs hl ha ht h j).2
  refine (norm_sub_le _ _).trans ((add_le_add (hb _) (hb _)).trans ?_)
  refine le_trans ?_ (le_mul_of_one_le_right
    (by have := zero_le_one.trans hh;positivity) (le_of_not_ge hk))
  linarith only [mul_le_mul_of_nonneg_left hx hs,
    mul_nonneg (pow_nonneg (zero_le_one.trans hh) 15) hs]

end Tilt
end Critical.Tangent.Cubic.Feed.Scalar

