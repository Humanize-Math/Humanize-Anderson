import Critical.SpatialRestartTiltTap
import Critical.SpatialRestartTiltMoment
import Critical.TransitArcLoopMoment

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

local instance restartTiltThreeVol : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

private theorem product (p q z : Ends) (i j l m w : I) (c : ℂ) :
    ∑ a, factors a * Warm.phase (modes i a) (modes j a) p *
      Warm.phase (modes l a) w q * Warm.phase w (modes m a) z * c =
    (turn p (q.1,z.2) i j l m + turn p (q.1,z.2) (-i) (-j) (-l) (-m) - 2) *
      (Warm.phase w w (z.1,q.2) * c) := by
  have he (v b d n : I) :
      Warm.phase v b p * Warm.phase d w q * Warm.phase w n z * c =
        turn p (q.1,z.2) v b d n * (Warm.phase w w (z.1,q.2) * c) := by
    simp only [turn,Warm.phase]
    ring
  have hz : turn p (q.1,z.2) 0 0 0 0 = 1 := by simp [turn,Warm.phase,torusOperatorModeFn]
  simp [Fin.sum_univ_succ,factors,modes]
  linear_combination he i j l m + he (-i) (-j) (-l) (-m) - 2 * he 0 0 0 0 -
    2 * Warm.phase w w (z.1,q.2) * c * hz

theorem triple_move {F : Tap → Tap → Tap → ℂ} (ht : Three s r A F) (hc : Warm.CellBudget s r C)
    (hf : Spanned F) (h : Shape k i j l m) (w : I) :
    ‖F (tap i j) (tap l w) (tap w m) + F (tap (-i) (-j)) (tap (-l) w) (tap w (-m)) -
       2 * F (tap 0 0) (tap 0 w) (tap w 0)‖ ≤ 144 * (s*frequency k) * (overhead C r*A*s) := by
  have hs := hc.positive
  have he := (ht 0 0 0).nonneg
  have hA : 0 ≤ A := by simpa [hs.ne'] using mul_nonneg he (pow_nonneg hs.le 9)
  have hh : 0 ≤ frequency k := squareSum_nonneg _
  let D := 144*frequency k*(Real.exp 2*(A/s^9)*(1024*s*r^4))
  have hd : 0 ≤ D := by unfold D;positivity
  have heq : F (tap i j) (tap l w) (tap w m) + F (tap (-i) (-j)) (tap (-l) w) (tap w (-m)) -
       2 * F (tap 0 0) (tap 0 w) (tap w 0) = ∑ a, factors a * F (tap (modes i a) (modes j a))
       (tap (modes l a) w) (tap w (modes m a)) := by
    simp [Fin.sum_univ_succ,factors,modes]; ring
  rw [heq]
  have hC := hc.cost
  have hr := hc.large
  refine read_bound (by unfold overhead;positivity)
    ((hf.sum i j l m w).trans ?_)
  refine le_trans (hc.sum_cell (A:=D*(C*s^2)^2*(C*s^2)^2) (by positivity) ?_)
    (ENNReal.ofReal_le_ofReal ?_)
  · intro p
    refine hc.sum_fan (A:=D*(C*s^2)^2) (by positivity) (dist p.1 p.2) 1 p.1 ?_
    intro q
    refine hc.sum_fan (A:=D) hd (span₂ p q) 3 p.1 ?_
    intro z
    rw [← ofReal_norm_eq_enorm,product,norm_mul,norm_mul,phase_norm,one_mul,← norm_mul]
    refine ENNReal.ofReal_le_ofReal (phased hc h (ht p q z) ?_ (by decide : 5 ≤ 7))
    simp only [span₃,span₂,legs]
    linarith only [dist_nonneg (x:=p.1) (y:=q.2),dist_nonneg (x:=p.1) (y:=z.1)]
  have he' : C^5 ≤ C^7 := pow_le_pow_right₀ hc.cost (by decide)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he'
      (by positivity : 0 ≤ 1024*r^4*Real.exp 2)) hA) hs.le) (by positivity))
  unfold D
  field_simp
  ring

end Tilt
end Critical.Tangent.Cubic.Feed.Scalar

