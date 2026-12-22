import Critical.SpatialRestartTiltMassCorner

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

variable {p l : ℕ}

theorem lower (hn : Wide N) (r t : ℝ) (p : ℕ) :
    1/(H)^(p+100) ≤ cornerCost N r t p := by
  have hh : 0 < H := by linarith only [hn.2.1]
  rw [cornerCost,pow_add,Origin.hundred (zero_lt_one.trans_le hn.1),← one_div_mul_one_div]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.exp_pos _).le) (by positivity)

theorem attenuate (hn : Wide N) (hs : radiusTime t ≤ 1/N)
    (hb : |b| ≤ 3*(1/(H)^p)) (hp : l+1 ≤ p)
    (h : |radiusTime t*v+b| ≤ 4*cornerCost N r t l)
    (a : RealAxis.HeatSymbol) :
    |freeHeatSymbol (radiusTime t) (a.ω 0)*(radiusTime t*v)+b| ≤
      5*cornerCost N r t l := by
  let d := freeHeatSymbol (radiusTime t) (a.ω 0)
  have he : |d| ≤ 1 := by
    rw [abs_of_pos (show 0 < d from Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (pos t).le) (a.pos _).le)
  have h₀ : |1-d| ≤ 300*radiusTime t := (abs_sub_comm _ _).trans_le (Low.zero.decay a t)
  have h₁ : |(1-d)*b| ≤ cornerCost N r t l := by
    rw [abs_mul]
    refine (mul_le_mul h₀ hb (abs_nonneg _) (mul_nonneg (by norm_num) (pos t).le)).trans ?_
    have hh : 0 < H := by linarith only [hn.2.1]
    have hw := multiply hn (weighted_time hn hs) (le_refl (1/(H)^p)) (by positivity)
      (by omega : (l+100)+1 ≤ 100+p)
    refine le_trans (b:=(H)*(radiusTime t*(1/(H)^p))) ?_ ?_
    · linarith only [mul_le_mul_of_nonneg_right
        (by linarith only [hn.2.1] : 900 ≤ H) (by have := pos t;positivity : 0 ≤ radiusTime t*(1/(H)^p))]
    refine (mul_le_mul_of_nonneg_left hw hh.le).trans (le_trans (le_of_eq ?_) (lower hn r t l))
    rw [pow_succ]
    field_simp
    ring
  change |d * (radiusTime t*v) + b| ≤ _
  rw [show d*(radiusTime t*v)+b = d*(radiusTime t*v+b)+(1-d)*b by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) he).trans h) h₁).trans_eq (by ring)

theorem absorb (hn : Wide N) (hb : |b| ≤ 1/(H)^p)
    (hv : |v| ≤ 5*cornerCost N r t l) (hp : 105 ≤ p+l) :
    |8*b*v| ≤ residual N r t/16 := by
  have hh : 0 < H := by linarith only [hn.2.1]
  have hn' := zero_lt_one.trans_le hn.1
  let z := 1/N+Real.exp (r-t)
  have hz : 0 ≤ z := by unfold z;positivity
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<8)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hb (by norm_num)) hv (abs_nonneg _)
    (by positivity)).trans ?_
  have hw : (H)^104 = N*(H)^4 := by
    rw [show (104:ℕ) = 100+4 from rfl,pow_add,Origin.hundred hn']
  calc
    _ = 40*(1/(H)^(p+l))*z := by rw [cornerCost,pow_add,← one_div_mul_one_div];unfold z;ring
    _ ≤ ((H)/16)*(1/(H)^(104+1))*z :=
      mul_le_mul_of_nonneg_right (mul_le_mul (by linarith only [hn.2.1])
        (cheaper hn hp) (by positivity) (by positivity)) hz
    _ = residual N r t/16 := by
      rw [pow_succ,hw]
      unfold residual z
      field_simp
      ring

end Drift

end Critical.Tangent.Cubic.Feed.Scalar

