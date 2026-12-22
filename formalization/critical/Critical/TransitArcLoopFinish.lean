import Critical.TransitArcLoopRing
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



variable {Y : ℝ → Channels Ω} {d : ℂ}

theorem reflected_cubic [IsFiniteMeasure μ] (h : Loops μ a t Y)
    (hn : Wide N) (hs : 0 < σ) (ht : s ≤ 1/N)
    (hu : Warm.Line μ U) (hv : Warm.bands U = slots (s) (Y t))
    (hc : Warm.Costs μ U (s) (allowanceScale N) (1/Real.sqrt N) (duoScale N σ))
    (hm : ThirdMoment μ U (s) (σ/(R)^89))
    (hf : FastThird μ (Y t) N σ r t) (hk : Low k) (hd : ‖d‖ ≤ (R)^14 * σ) (l : I) :
    ‖cubicGap μ a t (Y t) d k l + cubicGap μ a t (Y t) d (-k) l‖ ≤
      limitAt N (packet N σ) r t l/16 := by
  have he : cubicGap μ a t (Y t) d k l + cubicGap μ a t (Y t) d (-k) l =
      turn μ a t (Y t) k l + cubicTilt μ a t (Y t) d l := by
    unfold cubicGap turn cubicTilt
    ring
  have hv₀ := reflected_variation hn hs ht hu hv hm hf hk
  have hg (j) : damping (s) j * (damping (s) l * ‖turnGap μ (Y t) k l j‖) ≤
      2 * angularCost N σ r t * (s)^2 := by
    rw [turn_gap]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (norm_add_le _ _) (damping_pos _ _).le) (damping_pos _ _).le).trans ?_
    rw [mul_add,mul_add,mul_left_comm (damping (s) j) (damping (s) l)
      ‖angular (fun i => variation μ (Y t) i j l) k‖]
    exact (add_le_add (hv₀ l j) (hv₀ j l)).trans_eq (by ring)
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add (turn_bound h hn hs hg)
    (cubic_tilt hn hs.le hd hu hv hc l (a:=a) (r:=r))).trans_eq (by ring))

end Critical.Tangent.Cubic.Feed
