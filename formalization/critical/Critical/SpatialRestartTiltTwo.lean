import Critical.SpatialRestartTiltMoment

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

local instance restartTiltTwoVol : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

theorem pair_move {F : Tap → Tap → ℂ} (ht : Two s r A F) (hc : Warm.CellBudget s r C)
    (hf : SpatialPair F) (h : Shape k i j l m) :
    ‖F (tap i j) (tap l m) + F (tap (-i) (-j)) (tap (-l) (-m)) -
       2 * F (tap 0 0) (tap 0 0)‖ ≤ 144 * (s*frequency k) * (overhead C r*A) := by
  have hs := hc.positive
  have he := (ht 0 0).nonneg
  have hA : 0 ≤ A := by simpa [hs.ne'] using mul_nonneg he (pow_nonneg hs.le 6)
  have hz (x : Ends) : Warm.phase 0 0 x = 1 := by simp [Warm.phase,torusOperatorModeFn]
  have hw := SpatialPair.weighted hf.1
  have hh : 0 ≤ frequency k := squareSum_nonneg _
  rw [hf.2 i j l m,hf.2 (-i) (-j) (-l) (-m),hf.2 0 0 0 0,
    ← integral_add (hw i j l m) (hw (-i) (-j) (-l) (-m)),← integral_const_mul]
  erw [← integral_sub ((hw i j l m).add (hw (-i) (-j) (-l) (-m))) ((hw 0 0 0 0).const_mul (2:ℂ))]
  refine (norm_integral_le_integral_norm _).trans ((hc.sum_double
    (A:=144*frequency k*(Real.exp 2*(A/s^6)*(1024*s*r^4)))
    (by positivity) (fun _ => norm_nonneg _) ?_).trans ?_)
  · intro p
    simp only [Pi.add_apply]
    rw [hz,hz,one_mul,one_mul,← mul_assoc (Warm.phase i j _),← mul_assoc (Warm.phase (-i) (-j) _),
      ← add_mul,← sub_mul]
    exact phased hc h (ht p.1 p.2) le_rfl (by decide : 3 ≤ 7)
  have he' : C^3 ≤ C^7 := pow_le_pow_right₀ hc.cost (by decide)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he'
      (by positivity : 0 ≤ 1024*r^4*Real.exp 2)) hA) (by positivity))
  field_simp
  ring

end Tilt
end Critical.Tangent.Cubic.Feed.Scalar

