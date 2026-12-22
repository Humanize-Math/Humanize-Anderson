import Critical.LoopFlux
import Critical.LoopCovariance

/-! The boundary term after summing the four curvatures is
the mollified heat kernel. The coefficient is exactly one
before division by the Fourier normalization. -/
noncomputable section
namespace Critical.TwoLoop.Return.Difference
open Filter Set
open scoped Topology
set_option maxHeartbeats 160000
variable {a b A B t u η x y z r R M : ℝ}
open PAM4D FixedMass Modes MeasureTheory
local notation "X" => Coordinates 4
local notation "I" => Grid 4
variable {Q : KineticMatrix} {k d : I} {τ L T ε ℓ : ℝ}
variable (m : UnitTorusMollifier) {C N δ : ℝ}

theorem flux_series (hL : 0 < L) (ht : 0 < T) :
    HasSum (fun k : I => flux k (L⁻¹^2*T) * covariance m L⁻¹ k)
      (T*torusWeight (pair m) L T) := by
  let a := Real.exp (-T/L^2)*((4*Real.pi)^2*T)
  have he : torusWeight (pair m) L T =
      a * ∫ x, (pair m).φ x * periodHeat4Real L T x := by
    rw [torusWeight,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    unfold massive period a
    ring
  rw [he,← mul_assoc]
  refine ((covariance_series m hL ht).mul_left (T*a)).congr_fun fun k => ?_
  unfold flux freeHeatSymbol multiplier a unit
  rw [show -(L⁻¹^2*T)*massiveFrequency 1 k = -(level L k)*T by rw [level_scale];ring,
    level,show -(1/L^2+squareSum (periodicFrequency L k))*T =
      -T/L^2 + -T*squareSum (periodicFrequency L k) by ring,Real.exp_add]
  ring

theorem flux_limit (hL : 0 < L) (hx : 4*m.radius ≤ L) (ht : 0 < T) (hu : T ≤ L^2) :
    |T*torusWeight (pair m) L T - 1| ≤
      (imageCost+1)*(T/L^2)+4*m.radius^2*(1/T) := by
  have hh : (pair m).radius ≤ L/2 := by change 2*m.radius ≤ _;linarith only [hx]
  have hs := (abs_sub_le _ (weight (pair m) T) _).trans
    (add_le_add (torus_error (pair m) hL hh ht hu) (fall_weight (pair m) ht))
  have he : T*torusWeight (pair m) L T - 1 = T*(torusWeight (pair m) L T - T⁻¹) := by
    rw [mul_sub,mul_inv_cancel₀ ht.ne']
  rw [he,abs_mul,abs_of_pos ht]
  refine (mul_le_mul_of_nonneg_left hs ht.le).trans_eq ?_
  rw [show (pair m).radius = 2*m.radius by rfl]
  field_simp
  ring

end Critical.TwoLoop.Return.Difference
