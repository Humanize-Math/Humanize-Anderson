import Critical.AlarmAlignBase

/-! Synchronize the schedule used for a descent and for the
comparison. A mesh from the length-only selection is independent
of both the bare mass and the coupling strength. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance alarmAlignGridInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 750000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)
namespace Gauge
variable {r : Rules} {k : ℕ} {b : MassBox φ}



def canonical (s : Gauge W φ m B N) : Gauge W φ m B N :=
  {s with grid := Classical.choice (s.start 0).grid_exists}

def Standard (s : Gauge W φ m B N) : Prop :=
  s.grid = Classical.choice (s.start 0).grid_exists

theorem standard_canonical (s : Gauge W φ m B N) : s.canonical.Standard := rfl

variable {v : Chart} {d : Readout.LocalPlan (v.rate/2)} {j : ℕ}

def Agrees {q : Plan d.s.β} {m : Method q.setup}
    (s : Gauge W φ m B (scale j)) (mesh : v.RadialChoice d B q) : Prop :=
  ∀ (x : State) h, (mesh j (record s.pos x).i h).k = s.grid.k ∧
    (mesh j (record s.pos x).i h).t = s.grid.t

private theorem matching {t t' : ℝ} (ht : t = t')
    (h : Nonempty (Mesh q.setup N t)) (h' : Nonempty (Mesh q.setup N t')) :
    (Classical.choice h).k = (Classical.choice h').k ∧
    (Classical.choice h).t = (Classical.choice h').t := by
  subst t'
  exact ⟨rfl,rfl⟩

theorem Standard.agrees {q : Plan d.s.β} {m : Method q.setup}
    {s : Gauge W φ m B (scale j)} (h : s.Standard) (hl : v.L = 2) :
    s.Agrees (v.radialChoice d B q) := by
  intro x hr
  have hh : micro (v.L+1) B (record s.pos x).i = micro (2+1) B (record s.pos 0).i := by
    rw [hl,micro,micro,record_length,record_length]
  have hae := matching (q := q) hh hr (s.start 0).grid_exists
  rw [← show s.grid = _ from h] at hae
  exact hae

end Gauge
namespace Batch
variable {r : Rules} {k : ℕ}

def canonical (p : Batch W φ m B r k) : Batch W φ m B r k where
  run i h h' := {p.run i h h' with gauge := fun n hn =>
    ((p.run i h h').gauge n hn).canonical}
  follows := p.follows

def Standard (p : Batch W φ m B r k) : Prop :=
  ∀ i h h' j hj hj', (p.centerGauge i h h' j hj hj').Standard

theorem canonical_standard (p : Batch W φ m B r k) : p.canonical.Standard := by
  have h {N M : ℝ} (s : Gauge W φ m B N) (he : N = M) :
      (reindex s.canonical he).Standard := by
    subst M
    exact s.standard_canonical
  intro i hi hv j hj hj'
  exact h ((p.run i hi hv).gauge (i.last-j) (by omega)) (dyadic_index hj')

end Batch
end Critical.Shield.Method.Vary

