import Critical.ResidualLink
import Critical.BornHistory
import Critical.AlarmAmplitude

/-! A logarithmic bound for the potential, valid even on an
arbitrary spliced tape. It uses no global good-event restriction. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance rsReplayFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance rsReplayTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm


open Alarm.Mass

variable (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
  (hd : β ≤ 10*q.δ)

open Outer TwoLoop.Return
variable (u : SectionAt r)
local notation "π₀" => (Seed.product P : Measure (ℕ → Ω))

open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2

open Outer.Residual RealAxis.HeatSymbol


def replayCost (L B : ℝ) :=
  |q.setup.potential*(8*(L+1+B+1)*Real.exp 2)|

theorem replay_bound (hn : 1 ≤ N) (hx : (time u.s)^2/p.i.ε^4 ≤ N^(1/8:ℝ))
    (z : Tape u.k) :
    let y := m.tapeContact W φ q p r h ht hp hd u u.k
    y.S*‖y.b.V z‖ ≤ replayCost q L B*N := by
  intro y
  let a := Readout.reference p
  let b := base p.i B p.c p.kinetic u.k
  let f := (m.replay r a u.k ⌊p.i.length⌋₊).flow r h.good.2.1.1 b
  have hc := base_clipped p.i B p.c p.kinetic u.k h.hl h.hb (point_mass p.size.length p.mass) z
  have hg := m.replay_geometry p.i r B p.c p.kinetic h.good.2.1.1 u.k
    (matrixCube_of_upper p.symm p.cube) ht rfl z
  have hb : ‖y.b.V z‖ ≤ q.setup.potential/micro (L+1) B p.i :=
    Alarm.amplitude (f.run b z hp hc h.good hg) u.k u.stop
  have hu : N^(1/8:ℝ) ≤ N := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (1/8:ℝ) ≤ 1)
  have he : y.S/p.i.ε^2 ≤ N := by
    have hh : (y.S/p.i.ε^2)^2 ≤ N := by
      rw [div_pow,← pow_mul]
      exact hx.trans hu
    nlinarith only [hh,hn]
  have hs := y.positive
  have hm := mul_le_mul_of_nonneg_left (Charge.micro_compare h.hl h.hb p.i) q.setup.bound
  rw [← mul_div_assoc,mul_one] at hm
  let U := q.setup.potential*(8*(L+1+B+1)*Real.exp 2)
  calc
    _ ≤ y.S*(q.setup.potential*((1/p.i.ε^2)*(8*(L+1+B+1)*Real.exp 2))) :=
      mul_le_mul_of_nonneg_left (hb.trans hm) hs.le
    _ = U*(y.S/p.i.ε^2) := by unfold U;ring
    _ ≤ |U| * N := mul_le_mul (le_abs_self U) he (by positivity) (abs_nonneg _)


end Critical.Shield.Method
