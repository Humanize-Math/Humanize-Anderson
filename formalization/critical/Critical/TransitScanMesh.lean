import Critical.TransitScanBound
import Critical.TransitReturnChord
import Critical.AlarmHalfRepeat

/-! The shorter scan is a prefix of the longer physical measurement,
even when the two meshes end at different positions in their last step. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitScanMeshInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

variable {β N M R A H L B J : ℝ} {q : Plan β} {m : Method q.setup}
open MeanPath

open Trajectory.Chart

theorem scan_mesh {i : Cutoff} {G : KineticMatrix} {hG : matrixCube G (1/8)} {c x : ℝ}
    {hn : 0 < (⌊i.length⌋₊:ℝ)}
    (r : Mesh q.setup N (micro L B i)) (v : Mesh q.half.half.setup M (micro L B i))
    (hM : M ≤ 2*(2*N))
    (h : withinCap (physical W φ m.half.half L B M i c x hG hn v) P H (v.k+1)) :
    withinCap (physical W φ m L B N i c x hG hn r) P H r.k := by
  intro j hj t ht
  change j < r.k at hj
  rw [Half.same_height (m:=m) (W:=W) (φ:=φ) (hG:=hG) (hn:=hn) (r₁:=r) (x:=x) (c:=c) j t]
  rw [Half.height (s₁:=v) (m:=m.half) (W:=W) (φ:=φ) (hG:=hG) (hn:=hn)
    (r₁:=Half.twice r) (x:=x) (c:=c) hM hj t]
  exact h j (Nat.lt_succ_of_le (Half.common (Half.twice r) v hM hj).1) t
    (Half.included (Half.twice r) v hM hj ht)

theorem Gauge.active_prefix (s : Gauge W φ m B N) {z : State} {rates : Contact.Rates}
    (h : ActivePoint φ W q.half.half m.half.half B J rates (record s.pos z)) :
    withinCap (s.sample z) P (rates.height φ (β/2/2) J * (s.sample z).i.variance)
      (s.sample z).r.k := by
  obtain ⟨v,hn,h,_⟩ := h
  exact scan_mesh (m:=m) (s.mesh z) v (by linarith only [s.pos]) h

end Critical.Shield.Method.Vary
