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

theorem span_weight (hc : Warm.CellBudget s r C) {p q : Ends}
    {u : ℂ} (h : Near s r d A u) (hd : span₂ p q ≤ d) {n : ℕ} (hn : n ≤ 7) :
    span₂ p q^2 * ‖u‖ ≤ 9 * (Real.exp 2*A*(1024*s*r^4)*cellProfile s r d n) := by
  let L := Real.exp 2*A*(1024*s*r^4)*cellProfile s r d n
  have he (x y : UnitTorus) (hxy : dist x y ≤ span₂ p q) : dist x y^2 * ‖u‖ ≤ L := by
    have hu := h.weighted hc (x-y)
      (by rw [dist_zero_right,← dist_eq_norm];exact hxy.trans hd) hn
    have hv := (char_weight hc.positive (x-y)).2.1
    rw [dist_zero_right,← dist_eq_norm] at hv
    exact (mul_le_mul_of_nonneg_right hv (norm_nonneg _)).trans hu
  have ha := he p.1 p.2 (by unfold span₂ legs;exact le_add_of_nonneg_right (by positivity))
  have hb := he p.1 q.1
    ((le_add_of_nonneg_right dist_nonneg).trans (le_add_of_nonneg_left dist_nonneg))
  have hd' := he p.1 q.2
    ((le_add_of_nonneg_left dist_nonneg).trans (le_add_of_nonneg_left dist_nonneg))
  have hw (a b c : ℝ) : (a+(b+c))^2 ≤ 3*(a^2+b^2+c^2) := by
    nlinarith only [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c)]
  refine (mul_le_mul_of_nonneg_right (hw (dist p.1 p.2) (dist p.1 q.1) (dist p.1 q.2)) (norm_nonneg _)).trans ?_
  change _ ≤ 9*L
  linarith only [ha,hb,hd']

theorem phased (hc : Warm.CellBudget s r C) {p q : Ends} (hk : Shape k i j l m)
    {u : ℂ} (h : Near s r d A u) (hd : span₂ p q ≤ d) {n : ℕ} (hn : n ≤ 7) :
    ‖(turn p q i j l m + turn p q (-i) (-j) (-l) (-m) - 2) * u‖ ≤
      (144*frequency k*(Real.exp 2*A*(1024*s*r^4))) * cellProfile s r d n := by
  have hf : 0 ≤ frequency k := squareSum_nonneg _
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_right (turn_second p q hk) (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (span_weight hc h hd hn)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) hf)).trans_eq (by ring)

end Tilt
end Critical.Tangent.Cubic.Feed.Scalar

