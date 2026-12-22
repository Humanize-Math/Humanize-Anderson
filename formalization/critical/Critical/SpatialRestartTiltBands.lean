import Critical.SpatialRestartTiltPhase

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
open Warm
open TwoLoop.Return.Difference.Fourth (character)
local notation "χ" => compactTorusCharacter 1
local notation "ν" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
local notation "π₄" => Measure.prod (ν) (ν)
variable {m w : I} {A C : ℝ} {U : Tap → Slot Ω}
open scoped ENNReal NNReal
set_option synthInstance.maxSize 1024

theorem warm_port (h : Shape k i j l m) (μ : Measure Ω) (s : ℝ) (V : Channels Ω) :
    port μ (slots s V) i j l m = (shade s k:ℂ) • port μ V i j l m := by
  apply Prod.ext
  · simp only [port,secondColumn,slots,Warm.scale,two,Prod.smul_fst,
      smul_eq_mul,← Complex.ofReal_mul,h.legs]
  simp only [port,secondColumn,slots,marked_two,Prod.smul_snd,
    smul_eq_mul,← Complex.ofReal_mul,h.legs]

theorem warm_elbow (h : Shape k i j l m) (μ : Measure Ω) (s : ℝ) (V : Channels Ω)
    (w : I) : elbow μ (slots s V) i j l m w =
      (shade s w:ℂ) • (shade s k:ℂ) • elbow μ V i j l m w := by
  have he : (((leg s i:ℂ)*leg s j)*((leg s l:ℂ)*leg s w)*((leg s w:ℂ)*leg s m)) =
      (shade s w:ℂ)*shade s k := by
    rw [← h.legs,shade]
    push_cast
    ring
  apply Prod.ext
  · simp only [elbow,thirdColumn,slots,Warm.scale,three,Prod.smul_fst,smul_eq_mul]
    rw [he,mul_assoc]
  simp only [elbow,thirdColumn,slots,marked_three,Prod.smul_snd,smul_eq_mul]
  rw [he,mul_assoc]

theorem shade_nil (s : ℝ) : shade s 0 = 1 := by rw [shade,Warm.zero,one_pow]

theorem shade_formula (s : ℝ) (k : I) : shade s k = Real.exp (-(s*frequency k)/16) := by
  rw [shade,pow_two,leg,← Real.exp_add]
  congr 1
  ring

theorem shade_short (hs : 0 ≤ s) (k : I) : ‖1-(shade s k:ℂ)‖ ≤ s*frequency k := by
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg
    (sub_nonneg.mpr (shade_le hs k)),shade_formula]
  linarith only [Real.add_one_le_exp (-(s*frequency k)/16),
    mul_nonneg hs (show 0 ≤ frequency k from squareSum_nonneg _)]

theorem unshade (hs : 0 ≤ s) {d C : ℝ} (hd : 0 ≤ d) {x y z : ℂ}
    (h₀ : d*‖z‖ ≤ C) (h : ‖(d:ℂ)*((shade s k:ℂ)*x) +
      (d:ℂ)*((shade s k:ℂ)*y) - 2*((d:ℂ)*z)‖ ≤ 144*(s*frequency k)*C) :
    d*(shade s k*‖x+y-2*z‖) ≤ 146*(s*frequency k)*C := by
  have hs' := shade_short hs k
  have hc := (mul_le_mul hs' h₀ (mul_nonneg hd (norm_nonneg _))
    (mul_nonneg hs (show 0 ≤ frequency k from squareSum_nonneg _)))
  have he : ‖2*(1-(shade s k:ℂ))*((d:ℂ)*z)‖ ≤ 2*(s*frequency k)*C := by
    rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hd,Complex.norm_ofNat,
      mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left hc (by norm_num)
  refine le_trans (le_of_eq ?_) ((norm_add_le _ _).trans ((add_le_add h he).trans_eq (by ring)))
  rw [show (d:ℂ)*((shade s k:ℂ)*x)+(d:ℂ)*((shade s k:ℂ)*y)-2*((d:ℂ)*z)+
      2*(1-(shade s k:ℂ))*((d:ℂ)*z) = (d:ℂ)*((shade s k:ℂ)*(x+y-2*z)) by ring,
    norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hd,
    Real.norm_of_nonneg (shade_pos _ _).le]

end Tilt
end Critical.Tangent.Cubic.Feed.Scalar

