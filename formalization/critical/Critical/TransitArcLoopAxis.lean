import Critical.TransitArcGainFormula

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


def contrast (μ : Measure Ω) (a : RealAxis.HeatSymbol) (t : ℝ) (V : Channels Ω)
    (d : ℂ) (k l : I) := gap μ a t V d k l + gap μ a t V d (-k) l

def Directions (μ : Measure Ω) (a : RealAxis.HeatSymbol) (t : ℝ) (V : Channels Ω)
    (J : Coordinates.Kinetic) (D : ℝ) : Prop :=
  ∀ i j : Fin 4, let k := dir i j;
    ∀ l, damping (radiusTime t) l * ‖contrast μ a t V (metricSymbol J k) k l‖ ≤
      D * weight (radiusTime t) l

theorem Series.residual_mode (h : Series μ a t V) (ht : radiusTime t ≤ 1) (hd : 0 ≤ D)
    (hm : Diagonal μ t V Q G) (hk : Low k)
    (hc : ∀ l, damping (radiusTime t) l * ‖contrast μ a t V (metricSymbol J k) k l‖ ≤
      D * weight (radiusTime t) l) :
    ‖leftOver μ a t V (metricSymbol J k) k + leftOver μ a t V (metricSymbol J k) (-k)‖ ≤
      128*Stay.traceMass*D + 2*edgePrice (radiusTime t) Q G ‖J‖ := by
  let d : ℂ := metricSymbol J k
  have he (l : I) : leftOver μ a t V d l =
      (change μ a t V d l - edge μ a t V d l) + residualEdge μ a t V d l := by
    unfold leftOver edge residualEdge increment remain
    ring
  have hh := (h.split d k).add (h.split d (-k))
  simp only [← mul_add] at hh
  have hp := trace_bound hd hh hc
  have he' := hm.residual ht hk.neg a J
  rw [symbol_even] at he'
  rw [he,he,add_add_add_comm,two_mul]
  exact (norm_add_le _ _).trans (add_le_add hp
    ((norm_add_le _ _).trans (add_le_add (hm.residual ht hk a J) he')))


/-- Reading the kinetic symbol at the current projected mean makes the
signed increment vanish in every direction used by the projection. -/
theorem Series.current (h : Series μ a t V)
    (ht : radiusTime t ≤ 1) (hd : 0 ≤ D) (hm : Diagonal μ t V Q G)
    (hc : Directions μ a t V (Match.project (paired μ V)) D) (hr : Reflected μ a t V) :
    let L := Match.project (paired μ V)
    ‖Match.project (force μ a t V) - (speedAt μ a t V).re • L‖ ≤
      128*Stay.traceMass*D + 2*edgePrice (radiusTime t) Q G ‖L‖ := by
  intro L
  apply finite_change
  intro i j
  have he := paired_bound μ V L i j
  simp only [L,sub_self,norm_zero,mul_zero,abs_nonpos_iff] at he
  dsimp only
  rw [hr.response,he,mul_zero,add_zero]
  exact (Complex.abs_re_le_norm _).trans
    (h.residual_mode ht hd hm (direction_bound i j) (hc i j))

end Critical.Tangent.Cubic.Feed
