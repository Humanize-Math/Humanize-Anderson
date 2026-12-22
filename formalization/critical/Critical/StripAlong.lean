import Critical.StripGauge

/-! Regularity of a whole family of measurements is obtained from
continuity of the physical path in the initial mass. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 65000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

theorem along_from_at {L : ℝ} (i : Cutoff) (r : Mesh q.setup N (micro (L+1) B i))
    (p : ℝ → Record.Point N L) (u : ℝ → Course (Space Ω) m)
    (hc : ContinuousOn (fun z => (p z).c) D) (hg : ContinuousOn (fun z => (p z).g) D)
    (hG : ∀ i j, ContinuousOn (fun z => (p z).G i j) D)
    (he : ∀ z ∈ D, Along.At W φ m r (p z) (u z)) : Along W φ q m L B u D :=
  ⟨N,i,r,p,hc,hg,hG,he⟩

theorem at_from_inputs {L : ℝ} (i : Cutoff) (r : Mesh q.setup N (micro (L+1) B i))
    (p : Record.Point N L) (r' : Mesh q.setup N (micro (L+1) B p.i))
    (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
    (hi : p.i.ε = i.ε) (hk : r'.k = r.k) (ht : r'.t = r.t)
    (hw : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic) (hd : β ≤ 10*q.δ) :
    Along.At W φ m r p (course W φ q m p r' h p.c) :=
  ⟨hi,r',h,hk,ht,hw,hp,hd,rfl⟩

private theorem same_grid {τ τ' : ℝ} (r : Mesh q.setup N τ) (he : r.t 0 = τ') :
    let r' : Mesh q.setup N τ' := {r with start := he}
    r'.k = r.k ∧ r'.t = r.t :=
  ⟨rfl,rfl⟩

namespace Gauge
variable (s : Gauge W φ m B N) {x : State}

theorem valid (h : Trajectory.Body.Safe β J N x) : AdmissibleRecord W φ q m 2 B J (s.sample x) := by
  obtain ⟨hc,hg,hG⟩ := values s.pos x h.toInside
  refine ⟨N,record s.pos x,s.mesh x,s.start x,s.fits_at x,principal s.pos x h s.large,
    s.step,?_,?_,?_,?_⟩
  · rw [hc,hg,record_scale]
    exact h.bound
  · rw [record_length,hG,clock_eq s.pos x h.toInside]
    exact h.clock
  · rw [record_length,hG]
    exact cube x h.small
  · rfl

theorem mesh_eq (x : State) :
    (s.mesh x).k = s.grid.k ∧ (s.mesh x).t = s.grid.t :=
  same_grid (q := q) s.grid (show s.grid.t 0 = micro (2+1) B (record s.pos x).i from
    (s.mesh x).start)

theorem at_body (h : Trajectory.Body.Safe β J N x) :
    Along.At W φ m s.grid (record s.pos x) (s.sample x) :=
  at_from_inputs (m := m) (record s.pos 0).i s.grid (record s.pos x) (s.mesh x) (s.start x)
    ((record_scale s.pos x).trans (record_scale s.pos 0).symm) (s.mesh_eq x).1 (s.mesh_eq x).2
    (s.fits_at x) (principal s.pos x h s.large) s.step

theorem along {f : ℝ → State} (hc : ContinuousOn f D) (hs : ∀ z ∈ D, Trajectory.Body.Safe β J N (f z)) :
    Along W φ q m 2 B (s.sample ∘ f) D := by
  obtain ⟨h₁,h₂,h₃⟩ := moving s.pos hc (fun z hz => (hs z hz).toInside)
  exact along_from_at (record s.pos 0).i s.grid (fun z => record s.pos (f z))
    (s.sample ∘ f) h₁ h₂ h₃ (fun z hz => s.at_body (hs z hz))

theorem series {f : ℝ → State} (hc : ContinuousOn f D) (hs : ∀ z ∈ D, Trajectory.Body.Safe β J N (f z)) :
    ∃ r : MeanPath.Series m P D, ∀ z ∈ D, r.course z = s.sample (f z) :=
  (s.along hc hs).regular

end Gauge
end Critical.Shield.Method.Vary
