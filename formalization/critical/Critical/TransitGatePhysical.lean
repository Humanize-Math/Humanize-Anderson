import Critical.TransitGateFollow
import Critical.TransitFaceRaw

/-! Translate a transported reading into a bound for the physical
experiment at the longer cutoff, including its last insertion. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGatePhysicalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath Shooting
open Trajectory (Rules)
namespace Descent

namespace HeldAt
variable {L R ρ ζ : ℝ} {x : State}
    (h : HeldAt W φ m B J R N L x ζ ρ) (g : Gauge W φ m.half B L)
    (hu : L ≤ 2*N)
    {hn : 0 < (⌊(record g.pos x).i.length⌋₊:ℝ)}
    {r : Mesh q.setup N (micro (2+1) B (record g.pos x).i)}
include hu

theorem mate :
    let p := record g.pos x
    GateMate (physical W φ m (2+1) B N p.i p.c (p.i.y*Real.sqrt p.G.det/L-1)
      (matrixCube_of_upper p.symm p.cube) hn r) (g.sample x) := by
  intro p
  have he : p.i.y*Real.sqrt p.G.det / L - 1 =
    p.i.y*Real.sqrt p.G.det / p.i.length - 1 := by rw [p.size.length]
  rw [he]
  exact gate_mate W φ m _ _ _ hn r (g.mesh x) hu

include h in
theorem runs (hr : 0 < R) :
    let p := record g.pos x
    Trajectory.Chart.RunsIn W φ (BeforeCap (m:=m) P (4*(2*R)))
      (2+1) B N p.i p.c (p.i.y*Real.sqrt p.G.det/L-1)
      (matrixCube_of_upper p.symm p.cube) := by
  intro p hn r j hj _ t ht
  have hm := mate (m:=m) g hu (hn:=hn) (r:=r)
  exact (hm.bounds (final_radius _).le (h.1.small g) _ hj t ht).trans_lt
    (mul_lt_mul_of_pos_right (by linarith only [hr]) p.i.variance_pos)

include h in
theorem price (hb : ρ < β/120) (hN : 0 < N) (hl : N ≤ L)
    (hk : GateLinks W φ m B L) :
    let p := record g.pos x
    let a := physical W φ m (2+1) B N p.i p.c (p.i.y*Real.sqrt p.G.det/L-1)
      (matrixCube_of_upper p.symm p.cube) hn r
    a.Origin W φ (2+1) B → priorSafe a P a.r.k →
      |ζ - m.terminalRead P a| ≤ Real.exp (-ρ*N)/4 := by
  intro p a ho hs
  exact h.1.link_decay hb hN hl hk g (h.2 g)
    (mate (m:=m) g hu) ho (final_radius _) hs

end HeldAt
end Descent
end Critical.Shield.Method.Vary
