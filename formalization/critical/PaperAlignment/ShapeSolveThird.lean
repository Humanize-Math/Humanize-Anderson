import PaperAlignment.ShapeSolveMean

/-! Covariance transport uses a single route of physical measured channels. -/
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


open Shield.Alarm.Mass (radiusTime)

def Third (v : Bloc) (j : ℕ) (g H : ℝ) :=
  ∃ D L : ℝ, 0 ≤ D ∧ 0 ≤ L ∧ Cubic.billFactor D L ≤ N^(1/5000:ℝ) ∧
    Cubic.Route μ D g H (d.meanBill j v) (Real.log (rad j)) (d.slots j v)
      (Real.log (rad (j+1))) (d.slots (j+1) v) L

def ValidThird (v : Bloc) (j : ℕ) :=
  Cubic.Price (rad j ^ 2) (d.rows.U j v) (Cubic.third μ (d.slots j v))

include d in
theorem slot_time (i : ℕ) (hi : i ≤ last) :
    radiusTime (Real.log (rad i)) = rad i ^ 2 := by
  rw [radiusTime,Real.exp_log (d.fit.pos hi)]

variable {d}

theorem Third.propagate (h : d.Third v j g H) (hj : j < last)
    (hr : Regime C N θ) (hg : 0 < g) (hq : g^2*N ≤ 64) (hh : 0 ≤ H) (hp : d.ValidThird v j) :
    let p := (hr.geometry d.fit hg hq).budget hr.ready
    d.ValidThird v (j+1) ∧
    d.rows.U (j+1) v ≤ p.d j*d.rows.U j v + p.a*p.g^3*H ∧
    |d.rows.b j v - d.rows.b (j+1) v| ≤ p.a*(d.rows.U j v + p.g^3*H +
      p.g^2*(|d.rows.m j v|+‖d.rows.z j v‖+d.rows.F j v)) := by
  intro p
  obtain ⟨D,L,hd,hl,hc,hr'⟩ := h
  have hs : Cubic.Price (radiusTime (Real.log (rad j))) (d.rows.U j v)
      (Cubic.third μ (d.slots j v)) := by
    rw [d.slot_time j hj.le]
    exact hp
  have he := hr'.duhamel hd hg.le hh (d.bill_nn j hj.le v) hl hs hc
  rw [d.slot_time j hj.le,d.slot_time (j+1) hj] at he
  have ha := (hr.geometry d.fit hg hq).step_large j hj
  have hu : rad j ^ 2 ≤ rad (j+1) ^ 2 :=
    pow_le_pow_left₀ (d.fit.pos hj.le).le ((one_le_div (d.fit.pos hj.le)).mp ha) _
  unfold ValidThird at hp
  have hv := (hp.free hu).add he.1
  rw [add_sub_cancel] at hv
  have ht := hp.advance hu he.1
  rw [← div_pow,← inv_div,inv_pow] at ht
  refine ⟨hv.sharp,ht,?_⟩
  change |d.noise j v - d.noise (j+1) v| ≤ _
  rw [d.variance,d.variance]
  exact he.2

end Sensor
end Critical.Tangent.Match.ShapeSolve
