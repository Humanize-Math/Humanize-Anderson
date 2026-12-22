import PaperAlignment.CommonPhiThermal

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open TwoLoop.Return.Difference
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {N A C θ g H J a b : ℝ} {j : ℕ}
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "rad" => Tangent.Radii.radius N A θ

open Alarm.Mass
namespace PhiTable
variable (d : PhiTable μ N A θ) {X : Bloc}
local notation "load₀" => d.physicalReadings

theorem table_step {M : ℝ} (h : Regime C N θ) (hg : 0 < g) (hq : g^2*N ≤ 64)
    (hc : 1 ≤ C) (X : Bloc) (H : ℝ) (hj : j < endIndex)
    (h₀ : Cubic.Price (rad j ^ 2) M ((d.table j).readings μ X))
    (h₁ : Cubic.Price (rad (j+1) ^ 2) (N^(1/5000:ℝ)*g^3*H)
      ((d.table (j+1)).readings μ X - (d.table j).readings μ X)) :
    let b := (h.geometry d.fit hg hq).budget h.ready
    let T := d.physicalReadings
    T.U (j+1) X ≤ b.C*b.d j*T.U j X + b.a*b.g^3*H := by
  have ha := (h.geometry d.fit hg hq).step_large j hj
  have hs : rad j ^ 2 ≤ rad (j+1) ^ 2 :=
    pow_le_pow_left₀ (d.fit.pos hj.le).le ((one_le_div (d.fit.pos hj.le)).mp ha) _
  have hn := h₀.sharp.nonnegative
  have ht := h₀.advance hs h₁
  rw [← div_pow,← inv_div,inv_pow] at ht
  exact ht.trans (add_le_add (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (inv_nonneg.mpr (sq_nonneg _)) hc) hn) le_rfl)

/-- The path is not a family of freely chosen prices. Its endpoints are
the actual projected slots at the two upper faces of this annulus. -/
def ThirdPass (X : Bloc) (j : ℕ) (g H : ℝ) : Prop :=
  ∃ D L : ℝ, 0 ≤ D ∧ 0 ≤ L ∧ Cubic.billFactor D L ≤ N^(1/5000:ℝ) ∧
    Cubic.Route μ D g H (d.meanBill X j) (Real.log (rad j)) (d.slots X j)
      (Real.log (rad (j+1))) (d.slots X (j+1)) L

include d in
theorem slot_valid (i : ℕ) (hi : i ≤ endIndex) :
    radiusTime (Real.log (rad i)) = rad i ^ 2 := by
  rw [radiusTime,Real.exp_log (d.fit.pos hi)]

variable {d}

theorem ThirdPass.pay (h : d.ThirdPass X j g H) (hj : j < endIndex)
    (hg : 0 < g) (hh : 0 ≤ H) (hp : d.validThird X j) :
    Cubic.Price (rad (j+1)^2) (N^(1/5000:ℝ)*g^3*H)
      (Cubic.third μ (d.slots X (j+1)) - Cubic.third μ (d.slots X j)) ∧
    |d.physicalReadings.b j X - d.physicalReadings.b (j+1) X| ≤ N^(1/5000:ℝ) *
      (d.physicalReadings.U j X + g^3*H + g^2*d.meanBill X j) := by
  obtain ⟨D,L,hd,hl,hc,hr⟩ := h
  have hm := (d.reading_nonnegative X j hj.le).2.2
  have hn : 0 ≤ d.meanBill X j := add_nonneg
    (add_nonneg (abs_nonneg _) (norm_nonneg _)) hm
  have hs : Cubic.Price (radiusTime (Real.log (rad j))) (d.physicalReadings.U j X)
      (Cubic.third μ (d.slots X j)) := by
    rw [d.slot_valid j hj.le]
    exact hp
  have he := hr.duhamel hd hg.le hh hn hl hs hc
  rw [d.slot_valid j hj.le,d.slot_valid (j+1) hj] at he
  rw [d.measure_b,d.measure_b,d.reading_cumulant]
  exact he

theorem ThirdPass.propagate (h : d.ThirdPass X j g H) (hj : j < endIndex)
    (hr : Regime C N θ) (hg : 0 < g) (hq : g^2*N ≤ 64)
    (hc : 1 ≤ C) (hh : 0 ≤ H) (hp : d.validThird X j) :
    let b := (hr.geometry d.fit hg hq).budget hr.ready
    let T := d.physicalReadings
    d.validThird X (j+1) ∧
    T.U (j+1) X ≤ b.C*b.d j*T.U j X + b.a*b.g^3*H ∧
    |T.b j X - T.b (j+1) X| ≤ b.a*(T.U j X + b.g^3*H +
      b.g^2*(|T.m j X|+‖T.z j X‖+T.F j X)) := by
  obtain ⟨h₁,h₂⟩ := h.pay hj hg hh hp
  have ha := (hr.geometry d.fit hg hq).step_large j hj
  have hs : rad j ^ 2 ≤ rad (j+1) ^ 2 :=
    pow_le_pow_left₀ (d.fit.pos hj.le).le ((one_le_div (d.fit.pos hj.le)).mp ha) _
  unfold validThird at hp
  have he := (hp.free hs).add h₁
  rw [add_sub_cancel] at he
  exact ⟨he.sharp,d.table_step hr hg hq hc X H hj hp h₁,h₂⟩

end PhiTable
end Critical.Shield.Prescribed
