import Critical.SpatialRestartTiltMassTest
import Critical.TransitArcScalarProducts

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

def massModel (b : ℝ) := continuum*b

def massTilt (b v : ℝ) (L : Coordinates.Kinetic) :=
  continuum*v - 3/8*trMark L*continuum*b

theorem continuum_price : |continuum| ≤ 1 := by
  unfold continuum
  rw [abs_of_pos (by positivity),div_le_iff₀ (by positivity)]
  nlinarith only [Real.two_le_pi]

theorem mass_model_price (b : ℝ) : |massModel b| ≤ |b| := by
  rw [massModel,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) continuum_price

theorem mass_tilt_price (hl : ‖L‖ ≤ 1) (b v : ℝ) : |massTilt b v L| ≤ |v| + 2*|b| := by
  refine (abs_sub _ _).trans (add_le_add (mass_model_price v) ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have ht := (trMark_le L).trans (show 4*‖L‖ ≤ 4 by linarith only [hl])
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3/8)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num)) continuum_price
    (abs_nonneg _) (by norm_num)).trans (by norm_num)


theorem price_limit : ∀ᶠ N in atTop, Wide N → price ≤ Origin.root N := by
  filter_upwards [eventually_ge_atTop (price^100)] with N h hN
  have hh : 0 ≤ Origin.root N := by linarith only [hN.2.1]
  by_contra! h'
  have he := pow_lt_pow_left₀ h' hh (by decide : 100 ≠ 0)
  rw [Origin.hundred (zero_lt_one.trans_le hN.1)] at he
  exact not_lt_of_ge h he

theorem corner {p q l : ℕ} (hn : Wide N) (hc : price ≤ H)
    (hp : l+100+1 ≤ p) (hq : l+1 ≤ q) :
    price*(1/(H)^p+1/(H)^q*Real.exp (r-t)) ≤ cornerCost N r t l := by
  have hh : 0 < H := by linarith only [hn.2.1]
  have hw : (H)^100 = N := Origin.hundred (zero_lt_one.trans_le hn.1)
  have he {a b : ℕ} (h : b+1 ≤ a) : price*(1/(H)^a) ≤ 1/(H)^b := by
    refine (mul_le_mul hc (cheaper hn h) (by positivity) hh.le).trans_eq ?_
    rw [pow_succ]
    field_simp
    ring
  rw [cornerCost,mul_add,mul_add,← mul_assoc price (1/(H)^q)]
  refine add_le_add ((he hp).trans_eq ?_) (mul_le_mul_of_nonneg_right (he hq) (Real.exp_pos _).le)
  rw [one_div_mul_one_div,pow_add,hw]

theorem Test.rates (h : Test μ a V N σ r t L) (hn : Wide N) (hc : price ≤ H) :
    let b := base μ V
    let v := mark μ V σ
    |radiusTime t * (center μ a t V + P μ a t V 0 * Z μ V 0).re -
        2*massModel b| ≤ cornerCost N r t 76 ∧
    |radiusTime t * (Cubic.force μ a t V 0 / σ) - 2*massTilt b v L| ≤
        cornerCost N r t 15 := by
  intro b v
  constructor
  · rw [massModel,← mul_assoc]
    exact h.1.trans (corner hn hc (by decide : 76+100+1 ≤ 177) (by decide : 76+1 ≤ 86))
  rw [← mul_div_assoc,show 2*massTilt b v L = direction b v L by unfold massTilt direction;ring]
  exact h.2.trans (corner hn hc (by decide : 15+100+1 ≤ 118) (by decide : 15+1 ≤ 64))

end Drift

end Critical.Tangent.Cubic.Feed.Scalar

