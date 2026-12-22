import PaperAlignment.ShapeSolveSensor

/-! The fourth-order multiplier is transported without undoing any heat factor. -/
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


def difference (v : Bloc) (j : ℕ) := d.symbol (j+1) v - d.symbol j v

structure Mean (v : Bloc) (j : ℕ) (g H : ℝ) : Prop where
  scalar : rad j ^ 2 * |d.difference v j 0| ≤ N^(1/5000:ℝ)*g*H
  projected : ‖project (d.difference v j)‖ ≤ N^(1/5000:ℝ)*g*H
  fourth : Fourth.Thermal.Estimate (rad (j+1)^2) (d.difference v j)
    (rad (j+1)^2 * (N^(1/5000:ℝ)*g*H))

variable {d}

theorem Mean.propagate (h : d.Mean v j g H) (hj : j < last)
    (hr : Regime C N θ) (hg : 0 < g) (hq : g^2*N ≤ 64) :
    let p := (hr.geometry d.fit hg hq).budget hr.ready
    |d.rows.m j v - p.d j*d.rows.m (j+1) v| ≤ p.a*p.g*H ∧
    ‖d.rows.z j v - d.rows.z (j+1) v‖ ≤ p.a*p.g*H ∧
    d.rows.F (j+1) v ≤ p.d j*d.rows.F j v + p.a*p.g*H := by
  intro p
  have ht := d.fit.pos hj
  have hs := d.fit.pos hj.le
  refine ⟨?_,?_,?_⟩
  · change |rad j ^ 2 * d.symbol j v 0 - ((rad (j+1) / rad j)^2)⁻¹ *
      (rad (j+1) ^ 2 * d.symbol (j+1) v 0)| ≤ N^(1/5000:ℝ)*g*H
    have hu := h.scalar
    rw [difference,Pi.sub_apply,abs_sub_comm,← abs_of_nonneg (sq_nonneg (rad j)),
      ← abs_mul,mul_sub] at hu
    rw [show ((rad (j+1) / rad j)^2)⁻¹ * (rad (j+1) ^ 2 * d.symbol (j+1) v 0) =
      rad j ^ 2 * d.symbol (j+1) v 0 by field_simp;ring]
    exact hu
  · change ‖project (d.symbol j v) - project (d.symbol (j+1) v)‖ ≤ _
    rw [norm_sub_rev,← map_sub]
    exact h.projected
  have hl := (le_div_iff₀ hs).mp (hr.bounds d.fit hj).1
  have hc : Fourth.Thermal.cut j (rad j ^ 2) ≤ rad (j+1) ^ 2 :=
    (Fourth.Thermal.cut_bounds j (sq_nonneg _)).2.trans
      (pow_le_pow_left₀ hs.le (by linarith only [hs,hl]) 2)
  have he := (d.valid j hj.le v).transport (sq_pos_of_pos hs) (sq_pos_of_pos ht) hc
    (show Fourth.Thermal.Estimate (rad (j+1)^2) (d.symbol (j+1) v - d.symbol j v)
      (rad (j+1)^2 * (N^(1/5000:ℝ)*g*H)) from h.fourth)
  rw [← div_pow,← inv_div,inv_pow] at he
  simp only [rows,Fourth.Thermal.cut_succ]
  exact he

end Sensor
end Critical.Tangent.Match.ShapeSolve
