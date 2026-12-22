import Critical.TransitBandCap
import Critical.AlarmHalfRepeat
import Critical.AlarmAlignChart

/-! At the same horizon the strict bound on the gauge applies to
the open prefix of every mesh, including different final faces. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitBandMeshInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 390000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}



variable {R A : ℝ} {s}

theorem sample_before (h : Trajectory.Chart.RunsIn W φ (BeforeCap (m:=m) P A)
    (2+1) B N (record s.pos x).i (record s.pos x).c
    ((record s.pos x).i.y*Real.sqrt (record s.pos x).G.det/N-1)
    (matrixCube_of_upper (record s.pos x).symm (record s.pos x).cube)) :
    BeforeCap P A (s.sample x) := by
  let p := record s.pos x
  have he : p.i.y*Real.sqrt p.G.det / N - 1 =
    p.i.y*Real.sqrt p.G.det / p.i.length - 1 := by rw [p.size.length]
  have hh := h (s.start x).good.2.1.1 (s.mesh x)
  rw [he] at hh
  exact hh

theorem sample_runs (hi : Interior (s.sample x) P R u) (ha : 5*R ≤ A) :
    let p := record s.pos x
    Trajectory.Chart.RunsIn W φ (BeforeCap (m:=m) P A)
      (2+1) B N p.i p.c (p.i.y*Real.sqrt p.G.det/N-1)
      (matrixCube_of_upper p.symm p.cube) := by
  intro p hn r
  have he : p.i.y*Real.sqrt p.G.det / N - 1 =
    p.i.y*Real.sqrt p.G.det / p.i.length - 1 := by rw [p.size.length]
  rw [he]
  apply Half.all_before (r₁ := s.mesh x)
  intro i hj t ht
  exact (hi.bound i hj t ht).trans_le (mul_le_mul_of_nonneg_right ha (s.sample x).i.variance_pos.le)

end Gauge
end Critical.Shield.Method.Vary
