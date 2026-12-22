import Critical.NodeIdentification
import Critical.SamplingResult

/-! The two grids and both stopping indices are derived here. The
readout condition refers only to the actual terminal inverse, and
the alarm inequalities are reused for the prefix and all readout nodes. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology Readout
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u : ℝ)

namespace Trajectory.Chart
open FirstContact

structure Observations (q : Chart) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u ρ : ℝ) where
  d : LocalPlan (q.rate/2)
  power : 63 ≤ d.power
  continuation : q.Continuation φ (Seed.copy W 0) u
  contact : q.RawContacts φ (Seed.copy W 0) u
    (fun f R g K δ => Nonempty (KernelEvidence φ (Seed.copy W 0) f R g K δ)) (Outer.threshold φ)
  speed : ρ ≤ q.rate
  alarms : ∃ᶠ B in atTop, ∃ s : Seed.Plan d.s.β, ∃ m : Shield.Method s.setup,
    q.Alarms φ W u B s m ∧ q.Identifies φ W u d B s m
  comparison : q.TwoPaths φ (Seed.copy W 0) u
  short : q.ExpansionTests φ (Seed.copy W 0) u

def ObservationFamily : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∃ᶠ β in 𝓝[>] (0:ℝ),
    ∃ (q : Chart) (h : q.Observations φ W u ρ), h.d.s.β = β

variable {φ W u} {q : Chart} {ρ : ℝ}

theorem Observations.measurements (h : q.Observations φ W u ρ) :
    q.LocalMeasurements φ (Seed.copy W 0) u := by
  obtain ⟨B,⟨s,m,t,e⟩,hb⟩ := (h.alarms.and_eventually
    (Shield.Method.available W φ h.d q.hL h.power)).exists
  exact q.identified φ W u h.d s m h.comparison.single (q.genuine φ W u h.continuation)
    t e (hb s m t.basis)

theorem ObservationFamily.alarms (h : ObservationFamily φ W u) : AlarmFamily φ W u := by
  obtain ⟨ρ,hρ,hh⟩ := h
  refine ⟨ρ,hρ,hh.mono ?_⟩
  rintro β ⟨p,hp,rfl⟩
  refine ⟨p,⟨⟨hp.continuation,hp.contact,hp.speed,?_,hp.comparison,hp.short,hp.measurements⟩⟩⟩
  refine hp.alarms.mono ?_
  rintro B ⟨s,m,t,_⟩
  exact ⟨s,m,t⟩

end Trajectory.Chart
variable {φ W u}

theorem theorem_1_1_observations (h : Trajectory.Chart.ObservationFamily φ W u) :
    Theorem11 φ W u :=
  theorem_1_1_alarms h.alarms

theorem critical_window_observations (h : Trajectory.Chart.ObservationFamily φ W u) :
    ∃! ν : ℝ → Law, KernelFamily φ W u ν :=
  (theorem_1_1_observations h).family

end Critical
