import Critical.RollingFlow
import Critical.TransitLockedContact

/-! Spectral lower bounds hold on the entire extension, including the
endpoint where the actual program may have changed its integer window. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenBoundUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem locked_bound (h : Trajectory.Body.Safe β J M x) (hl : N ≤ M)
    (hu : M ≤ (⌊N⌋₊:ℝ)+1) (hj : j ≤ s.grid.k) (z : Space Ω) :
    ‖((s.lockedRolling M x).pre j).V z‖ ≤ q.setup.potential/s.startTime := by
  let p := s.rollingPoint M x
  let d := s.baseAt M x
  let hn := s.rolling_good.2.1.1
  let f := (Locked.rule W m s.grid (Readout.reference p) ⌊N⌋₊).flow s.grid hn d
  let run := f.run d z (s.basic h hl) (s.clippedAt hu x z) s.rolling_good
    (Locked.geometry W m s.grid (matrixCube_of_upper p.symm p.cube) hn d s.width rfl
      (seed_commutes φ (Seed.copy W 0) B p.i p.c _) z)
  exact Alarm.amplitude run j hj

theorem locked_lower (h : Trajectory.Body.Safe β J M x) (hl : N ≤ M)
    (hu : M ≤ (⌊N⌋₊:ℝ)+1) (hj : j ≤ s.grid.k) (z : Space Ω) (t : ℝ)
    (ht : s.grid.t j ≤ t) (ht' : t ≤ (1+10*q.setup.δ/2)*s.grid.t j) :
    Screen.Lower (s.lockedRolling M x).a (Screen.form (((s.lockedRolling M x).pre j).A z))
      t (10*q.setup.δ) := by
  let p := s.rollingPoint M x
  exact Locked.gap W m s.grid (matrixCube_of_upper p.symm p.cube) s.rolling_good.2.1.1
    (s.baseAt M x) s.width s.rolling_good rfl (s.basic h hl)
    (seed_commutes φ (Seed.copy W 0) B p.i p.c _) z (s.clippedAt hu x z)
    j hj t ht ht'

end Gauge
end Critical.Shield.Method.Vary
