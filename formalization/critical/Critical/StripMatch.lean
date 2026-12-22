import Critical.StripEntry
import Critical.StripTrace

/-! Synchronize a launch with a gauge on exactly its own mesh.
No comparison of different microscopic prescriptions is needed. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 72000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath Shooting
variable {i : Cutoff} {b : MassBox φ} {t : Launch W i b} {A c : ℝ}

private theorem sampled_eq (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (m : Method q.setup) (B : ℝ)
    (p p' : Record.Point N 2)
    (r : Mesh q.setup N (micro (2+1) B p.i))
    (r' : Mesh q.setup N (micro (2+1) B p'.i))
    (h : Start φ (Seed.copy W 0) q.setup (2+1) B N p.i)
    (h' : Start φ (Seed.copy W 0) q.setup (2+1) B N p'.i)
    (hi : p.i = p'.i) (hg : p.G = p'.G) (hk : r.k = r'.k) (ht : r.t = r'.t) (c : ℝ) :
    course W φ q m p r h c = course W φ q m p' r' h' c := by
  cases p
  cases p'
  cases hi
  cases hg
  cases r
  cases r'
  cases hk
  cases ht
  rfl

private theorem new_grid {τ τ' : ℝ} (r : Mesh q.setup N τ) (he : r.t 0 = τ') :
    let r' : Mesh q.setup N τ' := {r with start := he}
    r'.k = r.k ∧ r'.t = r.t :=
  ⟨rfl,rfl⟩

private theorem update_grid (s : Gauge W φ m B N)
    (r : Mesh q.setup N (micro (2+1) B (record s.pos 0).i)) :
    ∃ v : Gauge W φ m B N, ∀ x : State, (v.mesh x).k = r.k ∧ (v.mesh x).t = r.t :=
  ⟨{s with grid := r},({s with grid := r} : Gauge W φ m B N).mesh_eq⟩

theorem Gauge.adjust (s : Gauge W φ m B N) (p : Record.Point N 2)
    (r : Mesh q.setup N (micro (2+1) B p.i)) :
    ∃ v : Gauge W φ m B N, ∀ x : State, (v.mesh x).k = r.k ∧ (v.mesh x).t = r.t := by
  have he : r.t 0 = micro (2+1) B (record s.pos 0).i := by
    rw [r.start,micro,micro,record_length,p.size.length]
  have hh := new_grid (q := q) r he
  obtain ⟨v,hv⟩ := update_grid s {r with start := he}
  exact ⟨v,fun x => ⟨(hv x).1.trans hh.1,(hv x).2.trans hh.2⟩⟩

theorem Gauge.match_entry (s : Gauge W φ m B i.length) (p : Record.Point i.length 2)
    (r : Mesh q.setup i.length (micro (2+1) B p.i))
    (h : Start φ (Seed.copy W 0) q.setup (2+1) B i.length p.i)
    (hi : p.i = i) (hg : p.G = 1) :
    ∃ v : Gauge W φ m B i.length, ∀ c, Trajectory.Body.Inside i.length (Trajectory.Body.entry i c) →
      v.sample (Trajectory.Body.entry i c) = course W φ q m p r h c := by
  obtain ⟨v,hv⟩ := s.adjust p r
  refine ⟨v,?_⟩
  intro c hc
  obtain ⟨hz,_,hG⟩ := values v.pos _ hc
  rw [Gauge.sample,hz]
  exact sampled_eq W φ q m B (record v.pos (Trajectory.Body.entry i c)) p (v.mesh (Trajectory.Body.entry i c)) r (v.start (Trajectory.Body.entry i c)) h
    ((entry_cut v.pos hc).trans hi.symm)
    (hG.trans ((Trajectory.Body.initial i c).trans hg.symm)) (hv (Trajectory.Body.entry i c)).1 (hv (Trajectory.Body.entry i c)).2 c

end Critical.Shield.Method.Vary
