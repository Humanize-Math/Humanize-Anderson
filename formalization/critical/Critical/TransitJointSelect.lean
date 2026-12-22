import Critical.TransitChord
import Critical.TransitGateChosen
import Critical.TransitSeedCharge
import Critical.JointReset

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitJointSelectInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)

open Alarm Alarm.Selection
variable {J A : ℝ}



def jointRate := min q.massRate (d.s.β/1000)

theorem jointRate_pos (h : 0 < q.massRate) (hb : 0 < d.s.β) :
    0 < q.jointRate d := lt_min h (by positivity)

/-- Stop the transport at the lifted mass. The allowed error is measured at
the upper scale, so one choice works on both incident dyadic intervals. -/
def JointChoice (J A : ℝ) (j : ℕ) (w y : Record.Box) (x : ℝ) : Prop :=
  let n := j+1
  let V := Seed.copy W 0
  let b := q.point n w
  let r := q.point n y
  let F (l : ℕ) := q.physicalMean φ W d B s m (q.radialChoice d B s) l
  let E := Real.exp (-(8*(2*q.massRate))*scale n)
  ∃ hx : |x| ≤ q.L*Real.exp (2*scale n),
    let a : Record.Point (scale n) q.L := { r with c := x, mass := hx }
    RealAxis.Resets φ V (b.law φ V) (a.law φ V) (scale n) (Seed.View.D s.half) (q.jointRate d) ∧
    q.SafeMasses φ W d B s m J A r n (uIoo x r.c) ∧
    q.SafeMasses φ W d B s m J A r j (uIoo x r.c) ∧
    |q.alongMean φ W d B s m n y x - q.localMean φ W d B s m n w| ≤ E ∧
    |F j b.i b.G b.c - F j r.i r.G x| ≤ E

open Classical in
def dualAlign (J A : ℝ) (n : ℕ) (w y : Record.Box) : ℝ :=
  if h : ∃ x, q.JointChoice φ W d B s m J A (n-1) w y x then h.choose
  else q.align φ W d B s m n w y

variable {q φ W d B s m} {w y : Record.Box} {j : ℕ}

theorem dualAlign_spec (h : ∃ x, q.JointChoice φ W d B s m J A j w y x) :
    q.JointChoice φ W d B s m J A j w y (q.dualAlign φ W d B s m J A (j+1) w y) := by
  rw [dualAlign,Nat.add_sub_cancel,dif_pos h]
  exact h.choose_spec

end Critical.Trajectory.Chart
