import Critical.AlarmAlignMeasure

/-! A chart readout on the same physical time mesh as the gauge
uses exactly the zero mode tested on the restored sample. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance alarmAlignChartInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}



private theorem raw_congr {τ τ' : ℝ} (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (i : Cutoff)
    (r : Mesh q.setup N τ) (r' : Mesh q.setup N τ')
    (c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) {n : ℝ} (hn : 0 < n)
    {c₀ : ℝ} (e : Readout.Schedule c₀) (j : ℕ) (B : ℝ)
    (hk : r.k = r'.k) (ht : r.t = r'.t) :
    m.rawMean W φ i r B c d a hn e j = m.rawMean W φ i r' B c d a hn e j := by
  have he : τ = τ' := r.start.symm.trans ((congrFun ht 0).trans r'.start)
  subst τ'
  have hh : r = r' := by
    rcases r with ⟨k,t,h⟩
    rcases r' with ⟨l,u,g⟩
    change k = l at hk
    change t = u at ht
    subst l u
    rfl
  rw [hh]

theorem mark_physical (v : Trajectory.Chart) (d : Readout.LocalPlan (v.rate/2))
    {q : Plan d.s.β} {m : Method q.setup} (mesh : v.RadialChoice d B q)
    (s : Gauge W φ m B (scale j)) (hl : v.L = 2)
    (hn : 1/Real.sqrt (scale j) ≤ d.s.β/256)
    (hx : Trajectory.Body.Safe d.s.β J (scale j) x)
    (he : ∀ h, (mesh j (record s.pos x).i h).k = s.grid.k ∧
      (mesh j (record s.pos x).i h).t = s.grid.t) :
    let p := record s.pos x
    s.mark x = v.physicalMean φ W d B q m mesh j p.i p.G p.c := by
  intro p
  have h₀ : Nonempty (Mesh q.setup (scale j) (micro (v.L+1) B p.i)) := by
    rw [hl]
    exact ⟨s.mesh x⟩
  have hc : |p.c-1| ≤ (v.L+1)/p.i.ε^2 := by
    rw [hl]
    exact point_mass p.size.length p.mass
  let hG := matrixCube_of_upper p.symm p.cube
  have hk := he h₀
  rw [s.mark_raw (j := j) d.s hn hx rfl,Trajectory.Chart.physicalMean,
    dif_pos ⟨h₀,(s.start x).good.2.1.1,hG⟩,v.massExtension_eq hc]
  have hr := raw_congr W φ m p.i (s.mesh x) (mesh j p.i h₀) p.c p.kinetic
    (Readout.reference p) (s.start x).good.2.1.1 d.s j B
    ((s.mesh_eq x).1.trans hk.1.symm) ((s.mesh_eq x).2.trans hk.2.symm)
  exact congrArg (fun y => ((d.s.data j).K⁻¹)^2*(y - (d.s.data j).K)) hr

end Gauge
end Critical.Shield.Method.Vary
