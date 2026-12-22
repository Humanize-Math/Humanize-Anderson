import Critical.LoopTorus
import Critical.LoopTest
import Critical.LoopResponse
import Critical.LoopTonelli

/-! Spectral expansion of the return profile with the original
normalization 2(C²+C), including the reference mass. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set
open scoped Topology
set_option maxHeartbeats 410000
variable {T U K D : ℝ} {f g : ℝ → ℝ}
open PAM4D FixedMass
local notation "X" => Coordinates 4
variable (m : UnitTorusMollifier) {t : ℝ}
variable {L ℓ : ℝ} {k : Grid 4}

def factor (m : UnitTorusMollifier) (L : ℝ) (k : Grid 4) :=
  let c := spectrum m (periodicFrequency L k)
  2 * (c^2+c)

def level (L : ℝ) (k : Grid 4) := 1/L^2 + squareSum (periodicFrequency L k)

def term (m : UnitTorusMollifier) (L : ℝ) (k : Grid 4) (t : ℝ) :=
  (4*Real.pi^2 * (factor m L k * L⁻¹^4)) * (t * Real.exp (-level L k * t))

theorem factor_nonneg (L : ℝ) (k : Grid 4) : 0 ≤ factor m L k := by
  have hh := (spectrum_range m (periodicFrequency L k)).1
  unfold factor
  dsimp only
  positivity

theorem level_pos (hL : 0 < L) (k : Grid 4) : 0 < level L k :=
  add_pos_of_pos_of_nonneg (by positivity) (squareSum_nonneg _)

theorem term_nonneg (L : ℝ) (ht : 0 < t) (k : Grid 4) : 0 ≤ term m L k t := by
  have hh := factor_nonneg m L k
  unfold term
  positivity

theorem term_sum (hL : 0 < L) (ht : 0 < t) :
    HasSum (fun k => term m L k t) (torusWeight (blend m) L t) := by
  let a := Real.exp (-t/L^2)*((4*Real.pi)^2*t)
  have he : torusWeight (blend m) L t =
      a * ∫ x, (blend m).φ x * periodHeat4Real L t x := by
    rw [torusWeight,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    unfold massive period a
    ring
  rw [he]
  refine ((two_test m hL ht).mul_left a).congr_fun fun k => ?_
  unfold term factor level multiplier a
  rw [show -(1/L^2+squareSum (periodicFrequency L k))*t =
    -t/L^2 + -t*squareSum (periodicFrequency L k) by ring,Real.exp_add]
  ring

def summand (m : UnitTorusMollifier) (L T : ℝ) (k : Grid 4) :=
  factor m L k * (L⁻¹^2 * response (level L k) T)^2

theorem finite_series (hL : 0 < L) (hx : 8*m.radius ≤ L)
    (ht : 0 < ℓ) (hu : 2*ℓ^2 ≤ L^2) :
    HasSum (summand m L (ℓ^2)) (isotropic m L ℓ) := by
  have hp := sq_pos_of_pos ht
  have hi := torus_int (blend m) hL (by change 4*m.radius ≤ _;linarith only [hx])
    (by positivity) hu
  have hj (k : Grid 4) : IntervalIntegrable (term m L k) volume 0 (2*ℓ^2) :=
    Continuous.intervalIntegrable (by unfold term;fun_prop) _ _
  have hs := triangle_series hp hi hj (fun _ hz => term_nonneg m L hz.1)
    (fun _ hz => term_sum m hL hz.1)
  refine (hs.div_const (4*Real.pi^2)).congr_fun fun k => ?_
  unfold summand term
  rw [triangle_scale,heat_triangle (level_pos hL _) hp]
  field_simp [Real.pi_ne_zero]
  ring

end Critical.TwoLoop.Return
