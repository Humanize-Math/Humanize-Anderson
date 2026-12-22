import Critical.TransitArcLoopUndo
import Critical.TransitArcLoopSpatial
import Critical.TransitArcLoopReserve
noncomputable section
namespace Critical.Tangent.Cubic.Feed
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)




open Warm (shade shade_pos shade_weight veil veil_pos anySlot slots all_routes)
variable {D g H : ℝ}
local notation "s" => radiusTime t

open Warm (ThirdMoment angular angular_interpolate)
variable {U : Warm.Tap → Slot Ω} {N σ r : ℝ} {k : I}
local notation "R" => Origin.root N

def FastThird (μ : Measure Ω) (V : Channels Ω) (N σ r t : ℝ) :=
  ∀ k l j, veil (radiusTime t) k l j * ‖variation μ V k l j‖ ≤ thirdCost N σ r t * radiusTime t

theorem reflected_variation [IsFiniteMeasure μ] (hn : Wide N) (hs : 0 < σ) (ht : s ≤ 1/N)
    (hu : Warm.Line μ U) (hv : Warm.bands U = slots (s) V)
    (hm : ThirdMoment μ U (s) (σ/(R)^89))
    (hf : FastThird μ V N σ r t) (hk : Low k) (l j : I) :
    damping (s) j * (damping (s) l * ‖angular (fun i => variation μ V i l j) k‖) ≤
      angularCost N σ r t * (s)^2 := by
  have hh : 0 < R := by linarith only [hn.2.1]
  have hp := pos t
  have h₀ (i) : ‖variation μ (slots (s) V) i l j‖ ≤ thirdCost N σ r t*s := by
    rw [Warm.variation_scale]
    exact hf _ _ _
  have hq := hn.reach_one hp ht
  have he := angular_interpolate h₀ (by positivity : 0 ≤ 256*(σ/(R)^89)*(s)^3)
    (hm.doubled hu (by positivity) hp hv l j) hq.1 k
  refine (Warm.undo_angle hp.le hq.2 hk (h₀ 0) he).trans ?_
  have h₁ : frequency k^2 ≤ 128^2 := pow_le_pow_left₀ (squareSum_nonneg _) hk 2
  have h₂ : 0 ≤ reach N (s) := zero_le_one.trans hq.1
  refine le_trans ?_ (hn.angular_pay hs.le hp r t)
  gcongr

theorem rotated_variation (μ : Measure Ω) (V : Channels Ω) (k l j : I) :
    variation μ V l k j = variation μ V k j l := by
  rw [variation,variation,d3_roll,d3_roll (V l j)]

def turnGap (μ : Measure Ω) (V : Channels Ω) (k l j : I) :=
  wheel (variation μ V) k l j + wheel (variation μ V) (-k) l j - 2*wheel (variation μ V) 0 l j

theorem turn_gap (μ : Measure Ω) (V : Channels Ω) (k l j : I) :
    turnGap μ V k l j = angular (fun i => variation μ V i l j) k +
      angular (fun i => variation μ V i j l) k := by
  unfold turnGap wheel angular
  rw [rotated_variation μ V k l j,rotated_variation μ V (-k) l j,rotated_variation μ V 0 l j]
  ring

end Critical.Tangent.Cubic.Feed
