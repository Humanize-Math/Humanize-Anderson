import PaperAlignment.ShapeSolvePaid

/-! The point estimate, cubic price and mean multiplier close at the same face. -/
noncomputable section
namespace Critical.Tangent.Match.ShapeSolve
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open Radii TwoLoop.Return.Difference
open Lifts (MatrixData)
open scoped ENNReal FixedMass
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {N A C θ g H a b : ℝ} {j : ℕ}
local notation "Bloc" => Velocity MatrixData
local notation "PT" => UnitTorus × UnitTorus
local notation "rad" => Tangent.Radii.radius N A θ
local notation "last" => Tangent.Radii.count N A θ

namespace Sensor
variable (d : Sensor μ N A θ) {v : Bloc}

open Trajectory.FirstContact RealAxis
open Shield.Method.Vary.Gauge.Shot (sandwich)
open Shield.Method.Vary.Gauge.Board (PointRoom)
local notation "Op" => UnitTorusOperator

variable {d} [IsProbabilityMeasure μ]

theorem Pair.Paid.contract {p : d.Pair v j} (h : p.Paid g H) (hj : j < last)
    (hr : Regime C N θ) (hg : 0 < g) (hq : g^2*N ≤ 64) (hh : 0 ≤ H)
    (hu : PointRoom N) (hc : Reading.charge ≤ C) (hm : d.Mean v j g H) :
    let b := (hr.geometry d.fit hg hq).budget hr.ready
    let T := d.rows
    d.depth (j+1) v ≠ ⊤ ∧ T.D (j+1) v ≤ b.R*(b.b*T.D j v + |T.b j v|/b.g) +
      b.C*(|T.m (j+1) v|+‖T.z (j+1) v‖+b.d j*T.F j v) + b.a*b.ζ*H := by
  intro b T
  have hn := zero_lt_one.trans_le hr.ready.large
  have hD : 0 ≤ T.D j v := (d.nonnegative v j hj.le).1
  have hF : 0 ≤ T.F j v := (d.nonnegative v j hj.le).2.2
  have he := (hm.propagate hj hr hg hq).2.2
  have ht := h.bound hj hr hg hq hh hu hm
  refine ⟨ne_of_lt (lt_of_le_of_lt ht ENNReal.ofReal_lt_top),?_⟩
  have hz : 0 ≤ d.transport v j g := by
    unfold transport
    unfold T at hD
    positivity
  have hB := mul_nonneg Reading.charge_nn (d.bill_nn (j+1) hj v)
  have he' : d.meanBill (j+1) v ≤
      |T.m (j+1) v|+‖T.z (j+1) v‖+b.d j*T.F j v + b.a*b.g*H :=
    (add_le_add le_rfl he).trans_eq (add_assoc _ _ _).symm
  have hx : Reading.charge * b.g ≤ b.ζ / 2 := hu.small hr hg hq
  have hu' : Reading.charge * d.meanBill (j+1) v ≤
      b.C*(|T.m (j+1) v|+‖T.z (j+1) v‖+b.d j*T.F j v) + b.a*b.ζ*H/2 := by
    refine (mul_le_mul_of_nonneg_left he' Reading.charge_nn).trans ?_
    rw [mul_add]
    refine add_le_add (mul_le_mul_of_nonneg_right hc
      (add_nonneg (by positivity) (mul_nonneg (b.scale j hj).1 hF))) ?_
    exact (le_of_eq (by ring : Reading.charge * (b.a*b.g*H) = Reading.charge*b.g*(b.a*H))).trans
      ((mul_le_mul_of_nonneg_right hx (mul_nonneg b.factor hh)).trans_eq (by ring))
  refine (ENNReal.toReal_le_of_le_ofReal (add_nonneg (add_nonneg hz (by positivity)) hB) ht).trans
    ((add_le_add le_rfl hu').trans_eq ?_)
  change b.R*(b.b*T.D j v + |T.b j v|/b.g) + b.a*b.ζ*H/2 + _ = _
  ring

theorem step (hj : j < last) (hr : Regime C N θ)
    (hg : 0 < g) (hq : g^2*N ≤ 64) (hh : 0 ≤ H)
    (hu : PointRoom N) (hc : 1 ≤ C) (hd : Reading.charge ≤ C)
    (hm : d.Mean v j g H) (ht : d.Third v j g H)
    (hp : ∃ p : d.Pair v j, p.Paid g H) (hv : d.ValidThird v j) :
    let b := (hr.geometry d.fit hg hq).budget hr.ready
    d.ValidThird v (j+1) ∧ d.depth (j+1) v ≠ ⊤ ∧ d.rows.Step b v H j := by
  intro b
  obtain ⟨hma,hme,hf⟩ := hm.propagate hj hr hg hq
  obtain ⟨h₁,h₂,h₃⟩ := ht.propagate hj hr hg hq hh hv
  obtain ⟨p,hp⟩ := hp
  obtain ⟨h₄,h₅⟩ := hp.contract hj hr hg hq hh hu hd hm
  have hx := (le_mul_of_one_le_left (b.scale j hj).1 hc)
  have hy := d.nonnegative v j hj.le
  exact ⟨h₁,h₄,hma,hme,hf.trans (add_le_add (mul_le_mul_of_nonneg_right hx hy.2.2) le_rfl),
    h₂.trans (add_le_add (mul_le_mul_of_nonneg_right hx hy.2.1) le_rfl),h₃,h₅⟩

end Sensor
end Critical.Tangent.Match.ShapeSolve
