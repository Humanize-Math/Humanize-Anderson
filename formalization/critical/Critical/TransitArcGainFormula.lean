import Critical.TransitArcGainProject
import Critical.TransitArcGainEdge

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

open LinearFlow.Meter TwoLoop.Return.Difference.Fourth

open TwoLoop TwoLoop.Return.Difference
open Tangent.Match (indices)
variable {J : Coordinates.Kinetic}
local notation "dir" => TwoLoop.Return.Difference.direction

variable {k : I} {d : ℂ} {Q G D : ℝ}

def leftOver (μ : Measure Ω) (a : RealAxis.HeatSymbol) (t : ℝ) (V : Channels Ω)
    (d : ℂ) (k : I) := change μ a t V d k - 2*P μ a t V k*increment μ V d k

theorem Series.residual_pair (h : Series μ a t V) (ht : radiusTime t ≤ 1) (hd : 0 ≤ D)
    (hm : Diagonal μ t V Q G) (hc : Covariances μ a t V J D) (hk : Low k) :
    ‖leftOver μ a t V (metricSymbol J k) k + leftOver μ a t V (metricSymbol J k) (-k)‖ ≤
      128*Stay.traceMass*D + 2*edgePrice (radiusTime t) Q G ‖J‖ := by
  let d : ℂ := metricSymbol J k
  have he (l : I) : leftOver μ a t V d l =
      (change μ a t V d l - edge μ a t V d l) + residualEdge μ a t V d l := by
    unfold leftOver edge residualEdge increment remain
    ring
  have hh := (h.split d k).add (h.split d (-k))
  simp only [← mul_add] at hh
  have hp := trace_bound hd hh (hc k hk)
  have he' := hm.residual ht hk.neg a J
  rw [symbol_even] at he'
  rw [he,he,add_add_add_comm,two_mul]
  exact (norm_add_le _ _).trans (add_le_add hp
    ((norm_add_le _ _).trans (add_le_add (hm.residual ht hk a J) he')))

def Reflected (μ : Measure Ω) (a : RealAxis.HeatSymbol) (t : ℝ) (V : Channels Ω) :=
  ∀ k, P μ a t V (-k) = P μ a t V k ∧ (P μ a t V k).im = 0

theorem Reflected.response (h : Reflected μ a t V) (d : ℂ) (k : I) :
    (change μ a t V d k + change μ a t V d (-k)).re =
      (leftOver μ a t V d k + leftOver μ a t V d (-k)).re +
      2*(P μ a t V k).re*(increment μ V d k + increment μ V d (-k)).re := by
  simp only [leftOver,(h k).1,Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.mul_im,
    Complex.re_ofNat,Complex.im_ofNat,(h k).2]
  ring

theorem Series.amplification {H : ℝ} (h : Series μ a t V)
    (ht : radiusTime t ≤ 1) (hd : 0 ≤ D) (hm : Diagonal μ t V Q G)
    (hc : Covariances μ a t V J D) (hr : Reflected μ a t V)
    (hp : ∀ k, Low k → ‖P μ a t V k‖ ≤ H) :
    ‖Match.project (force μ a t V) - (speedAt μ a t V).re • J‖ ≤
      (128*Stay.traceMass*D + 2*edgePrice (radiusTime t) Q G ‖J‖) +
        1024*H*‖Match.project (paired μ V) - J‖ := by
  apply finite_change
  intro i j
  let k := dir i j
  have hk : Low k := direction_bound i j
  have hb := (Complex.abs_re_le_norm _).trans (hp k hk)
  dsimp only
  rw [hr.response]
  refine (abs_add_le _ _).trans (add_le_add ((Complex.abs_re_le_norm _).trans
    (h.residual_pair ht hd hm hc hk)) ?_)
  rw [abs_mul,abs_mul,abs_of_pos zero_lt_two]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hb zero_le_two) (paired_bound μ V J i j)
    (abs_nonneg _) (mul_nonneg zero_le_two ((abs_nonneg _).trans hb))).trans_eq (by ring)

end Critical.Tangent.Cubic.Feed
