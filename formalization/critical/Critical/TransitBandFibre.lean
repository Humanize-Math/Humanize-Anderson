import Critical.TransitBandMesh
import Critical.TransitBandLine
import Critical.TransitEndSegment

/-! Identification of the mass slice of a recorded point with
the gauge tested by the scalar shooting argument. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitBandFibreInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



variable {R A L t : ℝ} {s} {z : Record.Box}

private theorem change_point (a : Record.Point N 2) (p : Record.Point N L)
    (hl : L = 2) (hi : a.i = p.i) (hc : a.c = t) (hg : a.G = p.G) :
    Trajectory.Chart.RunsIn W φ (BeforeCap (m:=m) P A)
      (2+1) B N a.i a.c (a.i.y*Real.sqrt a.G.det/N-1)
      (matrixCube_of_upper a.symm a.cube) ↔
    Trajectory.Chart.RunsIn W φ (BeforeCap (m:=m) P A)
      (L+1) B N p.i t (p.i.y*Real.sqrt p.G.det/N-1)
      (matrixCube_of_upper p.symm p.cube) := by
  subst L t
  rcases a with ⟨i,c,G,_,_,_,_⟩
  rcases p with ⟨k,d,H,_,_,_,_⟩
  change i = k at hi
  change G = H at hg
  subst k H
  rfl

variable (w : Gauge W φ m B (scale j)) (hL : 0 ≤ L)
theorem fibre_before (hl : L = 2) (ht : |t| ≤ L*Real.exp (2*scale j)) :
    let p := z.point j L hL
    Trajectory.Chart.RunsIn W φ (BeforeCap (m:=m) P A)
      (L+1) B (scale j) p.i t (p.i.y*Real.sqrt p.G.det/scale j-1)
      (matrixCube_of_upper p.symm p.cube) →
      BeforeCap P A (w.sample (massFibre j z t)) := by
  intro p h
  obtain ⟨_,hi,hc,hg,_⟩ := massFibre_data z hL hl t ht
  exact sample_before ((change_point _ p hl hi hc hg).mpr h)

theorem fibre_runs (hl : L = 2) (ht : |t| ≤ L*Real.exp (2*scale j)) (ha : 5*R ≤ A)
    (h : Interior (w.sample (massFibre j z t)) P R u) :
    let p := z.point j L hL
    Trajectory.Chart.RunsIn W φ (BeforeCap (m:=m) P A)
      (L+1) B (scale j) p.i t (p.i.y*Real.sqrt p.G.det/scale j-1)
      (matrixCube_of_upper p.symm p.cube) := by
  intro p
  obtain ⟨_,hi,hc,hg,_⟩ := massFibre_data z hL hl t ht
  exact (change_point _ p hl hi hc hg).mp (sample_runs h ha)

theorem fibre_mark (v : Trajectory.Chart) (d : Readout.LocalPlan (v.rate/2))
    {q : Plan d.s.β} {m : Method q.setup}
    (w : Gauge W φ m B (scale j)) (hL : v.L = 2)
    (ha : w.Agrees (v.radialChoice d B q))
    (hn : 1/Real.sqrt (scale j) ≤ d.s.β/256)
    (ht : |t| ≤ v.L*Real.exp (2*scale j))
    (hs : Trajectory.Body.Safe d.s.β J (scale j) (massFibre j z t)) :
    let p := v.point j z
    w.mark (massFibre j z t) = v.physicalMean φ W d B q m (v.radialChoice d B q) j p.i p.G t := by
  intro p
  obtain ⟨_,hi,hc,hg,_⟩ := massFibre_data z v.hL hL t ht
  rw [mark_physical v d (v.radialChoice d B q) w hL hn hs (ha _),hi,hg,hc]
  rfl

end Gauge
end Critical.Shield.Method.Vary
