import Critical.StripAlong
import Critical.RollingPull
import Critical.RollingMeter
import Critical.ResetContact

/-! The two readings in an integer switch can be evaluated on the
same noise space and with the same physical time. Only the face
numbers and the mask schedules differ. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 32000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath

variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}

variable {x : State} {j : ℕ} {d : Contact (Space Ω) β}
open Reset (Solution)

theorem Gauge.rolling_mean (g : Gauge W φ m B A)
    (h : Solution (g.rolling M x) j t d) :
    phaseAt W (g.rolling M x) j t = d.physicalMean (supply P) := by
  let p := g.rollingPoint M x
  rw [phaseAt,← h.symbol,← h.phase,← h.time]
  exact phase_live W d φ m p.i g.grid B p.c p.kinetic (Readout.reference p)
    g.rolling_good.2.1.1 (j := j) h.phase

theorem Gauge.actual_mean (v : Gauge W φ m B M)
    (h : Solution (v.sample x) j t d) :
    phaseAt W (v.sample x) j t = d.physicalMean (supply P) := by
  let p := record v.pos x
  rw [phaseAt,← h.symbol,← h.phase,← h.time]
  exact phase_live W d φ m p.i (v.mesh x) B p.c p.kinetic (Readout.reference p)
    (v.start x).good.2.1.1 (j := j) h.phase

theorem Gauge.rolling_fixed (g : Gauge W φ m B A) (hx : Trajectory.Body.Safe β J M x)
    (hl : A ≤ M) (hu : M ≤ (⌊A⌋₊:ℝ)+1)
    (h₀ : g.grid.logPoint 0 ≤ t) (h₁ : t ≤ g.grid.logPoint g.grid.k) :
    ∃ (i : ℕ) (y : Contact (Space Ω) β), Face (g.rolling M x) t i ∧
      Solution (g.rolling M x) i t y ∧ g.meter M x t = y.physicalMean (supply P) := by
  obtain ⟨hi,ht⟩ := g.grid.first_spec h₀ h₁
  obtain ⟨y,hy⟩ := Reset.rolling_solution g hx hl hu hi ht
  refine ⟨_,y,⟨hi,ht⟩,hy,?_⟩
  rw [meter,dif_pos (g.pos.trans_le hl),g.fixed_rolling hl]
  exact g.rolling_mean hy

private theorem same_arc {τ τ' : ℝ} (u : Mesh q.setup M τ) (v : Mesh q.setup M τ')
    (he : u.k = v.k ∧ u.t = v.t) (hj : j ≤ u.k) (ht : t ∈ u.arc j) :
    j ≤ v.k ∧ t ∈ v.arc j := by
  have hh (i : ℕ) : u.logPoint i = v.logPoint i := by
    rw [Mesh.logPoint,Mesh.logPoint,he.1,he.2]
  refine ⟨hj.trans_eq he.1,?_⟩
  rwa [Mesh.arc,← hh,← hh]

private theorem Gauge.read_solution (v : Gauge W φ m B M) (hx : Trajectory.Body.Safe β J M x)
    (hf : Face (v.sample x) t j) :
    ∃ d : Contact (Space Ω) β, Solution (v.sample x) j t d ∧
      v.read x j t = d.physicalMean (supply P) := by
  have hb : j ≤ (v.mesh x).k := hf.bound
  have ht : t ∈ (v.mesh x).arc j := hf.inside
  obtain ⟨hk,ht'⟩ := same_arc (q := q) (v.mesh x) v.grid (v.mesh_eq x) hb ht
  obtain ⟨y,hy⟩ := Reset.actual_solution v hx hk ht'
  exact ⟨y,hy,(v.read_phase hf (principal v.pos x hx v.large)).trans (v.actual_mean hy)⟩

private theorem Gauge.first_mean (v : Gauge W φ m B M) (hx : Trajectory.Body.Safe β J M x)
    (hf : Face (v.sample x) t j) :
    ∃ i, Face (v.sample x) t i ∧ v.meter M x t = v.read x i t :=
  ⟨_, v.meter_read v hx hf le_rfl rfl⟩

theorem Gauge.actual_fixed (v : Gauge W φ m B M) (hx : Trajectory.Body.Safe β J M x)
    (hf : Face (v.sample x) t j) :
    ∃ (i : ℕ) (y : Contact (Space Ω) β), Face (v.sample x) t i ∧
      Solution (v.sample x) i t y ∧ v.meter M x t = y.physicalMean (supply P) := by
  obtain ⟨i,hi,he⟩ := v.first_mean hx hf
  obtain ⟨y,hy,hh⟩ := v.read_solution hx hi
  exact ⟨i,y,hi,hy,he.trans hh⟩

end Critical.Shield.Method.Vary
