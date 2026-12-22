import Critical.StripThrough
import Critical.AlarmAmplitude

/-! Extend the geometric prefix across a strip of cutoff lengths. The
microscopic time and the integer mask parameter are held at their
values at the short end of the strip, even at its other endpoint. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}

def rollingPoint (M : ℝ) (x : State) : Record.Point (max N M) 2 :=
  record (s.pos.trans_le (le_max_left _ _)) x

include s in
theorem rolling_good : q.setup.Good N ⌊N⌋₊ := by
  have h := (s.start 0).good
  rwa [record_length] at h

def rolling (M : ℝ) (x : State) : Course (Space Ω) m :=
  let p := s.rollingPoint M x
  let d := Seed.sample φ (Seed.copy W 0) B p.i p.c p.kinetic
  let a := Readout.reference p
  let f := m.rule W s.grid a ⌊N⌋₊
  ⟨p.i,p.i.y*Real.sqrt p.G.det/p.i.length-1,N,_,s.grid,a,
    fun j => (((f.flow s.grid s.rolling_good.2.1.1 d).layer d j).start)⟩

abbrev startTime := micro (2+1) B (record s.pos 0).i

theorem startTime_pos : 0 < s.startTime := (s.grid.pos 0).trans_eq s.grid.start

def baseAt (M : ℝ) (x : State) :=
  let p := s.rollingPoint M x
  Seed.sample φ (Seed.copy W 0) B p.i p.c p.kinetic

theorem clippedAt (hu : M ≤ (⌊N⌋₊:ℝ)+1) (x : State) (z : Space Ω) :
    s.startTime*‖(s.baseAt M x).V z‖ ≤ 1/8 := by
  let p := s.rollingPoint M x
  have hb := (s.start 0).hb
  have hk : p.i.length ≤ (⌊N⌋₊:ℝ)+1 := by
    rw [p.size.length]
    exact max_le (Nat.lt_floor_add_one N).le hu
  have hv := (Seed.size φ (Seed.copy W 0) hb p.i p.c p.kinetic z).trans
    (add_le_add (point_mass p.size.length p.mass) le_rfl)
  refine (mul_le_mul_of_nonneg_left hv s.startTime_pos.le).trans ?_
  rw [← add_div,show (2+1+B)/p.i.ε^2 = (2+1+B)*(1/p.i.ε^2) by ring,Seed.inv_sq,startTime,micro,record_length]
  have h₀ : Real.exp (-2*((⌊N⌋₊:ℝ)+1)) * Real.exp (2*p.i.length) ≤ 1 := by
    rw [← Real.exp_add,Real.exp_le_one_iff]
    linarith
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ (2+1+B)*8)]

theorem basic (h : Trajectory.Body.Safe β J M x) (hl : N ≤ M) :
    Principal (s.rollingPoint M x).kinetic := by
  apply Trajectory.Body.principal _ _ (β := β) (J := J)
  · rwa [max_eq_right hl]
  · exact s.large.trans (le_max_left _ _)

theorem rolling_bound (h : Trajectory.Body.Safe β J M x) (hl : N ≤ M)
    (hu : M ≤ (⌊N⌋₊:ℝ)+1) (hj : j ≤ s.grid.k) (z : Space Ω) :
    ‖((s.rolling M x).pre j).V z‖ ≤ q.setup.potential/s.startTime := by
  let p := s.rollingPoint M x
  let d := s.baseAt M x
  let hn := s.rolling_good.2.1.1
  let f := (m.rule W s.grid (Readout.reference p) ⌊N⌋₊).flow s.grid hn d
  let run := f.run d z (s.basic h hl) (s.clippedAt hu x z) s.rolling_good
    (m.geometry W s.grid (matrixCube_of_upper p.symm p.cube) hn d s.width rfl
      (seed_commutes φ (Seed.copy W 0) B p.i p.c _) z)
  exact Alarm.amplitude run j hj

theorem rolling_lower (h : Trajectory.Body.Safe β J M x) (hl : N ≤ M)
    (hu : M ≤ (⌊N⌋₊:ℝ)+1) (hj : j ≤ s.grid.k) (z : Space Ω) (t : ℝ)
    (ht : s.grid.t j ≤ t) (ht' : t ≤ (1+10*q.setup.δ/2)*s.grid.t j) :
    Screen.Lower (s.rolling M x).a (Screen.form (((s.rolling M x).pre j).A z))
      t (10*q.setup.δ) := by
  let p := s.rollingPoint M x
  exact m.gap W s.grid (matrixCube_of_upper p.symm p.cube) s.rolling_good.2.1.1
    (s.baseAt M x) s.width s.rolling_good rfl (s.basic h hl)
    (seed_commutes φ (Seed.copy W 0) B p.i p.c _) z (s.clippedAt hu x z)
    j hj t ht ht'

end Gauge
end Critical.Shield.Method.Vary
