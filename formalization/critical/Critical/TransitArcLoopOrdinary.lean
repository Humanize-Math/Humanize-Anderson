import Critical.TransitArcLoopReflection
import Critical.TransitArcLoopPaid
import Critical.TransitArcLoopLines
noncomputable section
namespace Critical.Tangent.Cubic.Feed
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)



variable {k l : I} {N σ r : ℝ}

theorem tilt_factor (he : B μ V (-k) = B μ V k)
    (hc : coeff a t (-k) = coeff a t k) (l : I) :
    plainForce μ a t V k l =
      2 * (tilt μ a t V k + tilt μ a t V l) * reflectedPlain μ V k l := by
  have hh : tilt μ a t V (-k) = tilt μ a t V k := by rw [tilt,tilt,he,hc]
  unfold plainForce crossTerm reflectedPlain
  rw [hh]
  ring

theorem plain_force [IsFiniteMeasure μ]
    (he : B μ V (-k) = B μ V k) (hc : coeff a t (-k) = coeff a t k)
    (hn : Wide N) (hs : 0 ≤ σ)
    (ha : damping (radiusTime t) l * ‖reflectedPlain μ V k l‖ ≤
      plainCost N r t * weight (radiusTime t) l)
    {Y : Warm.Tap → Slot Ω} (hy : Warm.Line μ Y) (hv : Warm.bands Y = Warm.slots (radiusTime t) V)
    (hd : Warm.Costs μ Y (radiusTime t) (allowanceScale N) (1/Real.sqrt N) (duoScale N σ)) :
    ‖plainForce μ a t V k l‖ ≤ limitAt N (packet N σ) r t l/16 := by
  have hp := zero_lt_one.trans_le hn.1
  have hx : 0 ≤ allowanceScale N := by unfold allowanceScale;positivity
  have hu : 0 ≤ duoScale N σ := mul_nonneg (by positivity) hs
  have hl (m) := (hd.diagonal hy hv hx (by positivity) hu a m).2
  have hw := (weight_pos (pos t) l).le
  have hz : 0 ≤ plainCost N r t := by unfold plainCost Origin.root;positivity
  rw [tilt_factor he hc,limitAt,div_right_comm,le_div_iff₀ (damping_pos _ _),
    norm_mul,norm_mul,Complex.norm_ofNat,mul_assoc,mul_comm ‖reflectedPlain _ _ _ _‖]
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add (hl k) (hl l))) zero_le_two) ha
    (mul_nonneg (damping_pos _ _).le (norm_nonneg _)) (by positivity)) ?_
  rw [← mul_assoc,mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (plain_fee hn hs r t) hw

end Critical.Tangent.Cubic.Feed
