import PaperAlignment.ShapeSolvePair

/-! The projected change is paid from the fourth-order reserve at the larger radius. -/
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

variable {d}
namespace Pair
variable (p : d.Pair v j)

theorem change_price (hj : j < last) (hr : Regime C N θ)
    (hg : 0 < g) (hq : g^2*N ≤ 64) (hh : 0 ≤ H)
    (hu : PointRoom N) (hm : d.Mean v j g H) (x : PT) :
    ‖p.change x‖ ≤ N^(1/5000:ℝ)*N^(-1/8:ℝ)*H/8 := by
  let δ := N^(1/5000:ℝ)*g*H
  let B₀ := N^θ
  have hn := zero_lt_one.trans_le hr.ready.large
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hb : 1 ≤ B₀ := hr.ready.ratio
  have hβ : 0 ≤ B₀ := zero_le_one.trans hb
  have hs : p.top.S ≤ 1 := p.upper.le.trans (d.short (j+1) hj)
  have hmv : Fourth.Thermal.Estimate p.top.S (d.symbol (j+1) v - d.symbol j v)
      (rad (j+1)^2 * (N^(1/5000:ℝ)*g*H)) := by rw [p.upper]; exact hm.fourth
  have e₀ : d.symbol j v = Reading.released d.G p.low.S (d.expected j v) := by
    rw [p.lower,d.release j hj.le v]
  have e₁ : d.symbol (j+1) v = Reading.released d.G p.top.S (d.expected (j+1) v) := by
    rw [p.upper,d.release (j+1) hj v]
  have hcost := Reading.change_thermal p.top p.low p.same d.cube p.matrix hs e₀ e₁ hmv x
  have h₁ : Fourth.Thermal.limit p.top.S p.top.S (d.difference v j) ≤ δ := by
    rw [p.upper,Fourth.Thermal.limit,div_le_iff₀ (sq_pos_of_pos (d.fit.pos hj))]
    exact hm.fourth.upper.trans_eq (mul_comm _ _)
  have h₂ : ‖project (d.difference v j)‖ ≤ δ := hm.projected
  have h₃ : |p.top.S*(d.difference v j 0)| ≤ B₀^4*δ := by
    have h₄ : (rad (j+1)/rad j)^2 ≤ B₀^4 :=
      (pow_le_pow_left₀ (div_pos (d.fit.pos hj) (d.fit.pos hj.le)).le
        (hr.bounds d.fit hj).2.2 2).trans_eq (by ring)
    rw [abs_mul,abs_of_pos p.top.positive,p.upper]
    have h₅ := d.fit.pos hj.le
    refine le_trans (b := (rad (j+1)/rad j)^2 * (rad j^2 * |d.difference v j 0|)) ?_
      (mul_le_mul h₄ hm.scalar (by positivity) (by positivity))
    exact le_of_eq (by field_simp; ring)
  have h₄ := le_mul_of_one_le_left hδ (one_le_pow₀ (n:=4) hb)
  refine hcost.trans ?_
  refine le_trans (b := Reading.charge * (B₀^4*δ + (δ+δ))) ?_ ?_
  · rw [←add_assoc]
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₃ h₂) h₁) Reading.charge_nn
  refine le_trans (b := Reading.charge * (3*(B₀^4*δ))) (mul_le_mul_of_nonneg_left
    (by linarith only [h₄]) Reading.charge_nn) ?_
  have hd := mul_le_mul_of_nonneg_right (hu.discount hr hg hq)
    (by positivity : 0 ≤ N^(1/5000:ℝ)*H)
  unfold B₀ δ
  linarith only [hd]
end Pair

end Sensor
end Critical.Tangent.Match.ShapeSolve
