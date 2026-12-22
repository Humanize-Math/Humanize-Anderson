import Critical.StripMatch
import Critical.StripPassages

/-! A surviving initial value is a departure at the physical cutoff. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath Shooting
variable {i : Cutoff} {b : MassBox φ} {t : Launch W i b} {A c R u : ℝ}

theorem Gauge.depart (s : Gauge W φ m B N) {x : State}
    (hs : Trajectory.Body.Safe β J N x)
    (hi : Interior (s.sample x) P R u) (hu : |u| ≤ R) :
    Depart s x J R (-β*N) u (s.sample x).r.k := by
  refine ⟨⟨hs,fun i he t ht _ => (hi.bound i he t ht).le,⟨le_rfl,?_⟩⟩,hu,?_⟩
  · rw [(s.sample x).r.last_arc,mem_singleton_iff,s.terminal]
  simpa only [terminalValue,s.terminal] using hi.actual

def Begins (t : Launch W i b) (m : Method q.setup) (B J : ℝ) : Prop :=
  ∃ s : Gauge W φ m B i.length, ∀ c ∈ points (b.ends i), |t.F c| ≤ b.B →
    Depart s (Trajectory.Body.entry i c) J b.B (-β*i.length) (t.F c) (s.sample (Trajectory.Body.entry i c)).r.k

theorem Launch.Measured.begins (h : t.Measured m 2 B J A)
    (hs : Nonempty (Gauge W φ m B i.length))
    (hv : ∀ c ∈ points (b.ends i), Trajectory.Body.Safe β J i.length (Trajectory.Body.entry i c)) :
    Begins t m B J := by
  obtain ⟨N,p,r,h',hi,hg,he⟩ := h
  have hn := p.size.length
  rw [hi] at hn
  subst N
  obtain ⟨s,hv'⟩ := hs.some.match_entry p r h' hi hg
  refine ⟨s,?_⟩
  intro c hc hu
  have h₀ := hv c hc
  refine s.depart h₀ ?_ hu
  rw [hv' c h₀.toInside]
  exact (he c hc).2.2 hu

theorem Arrived.earlier {d : ℕ → ℝ → Course (Space Ω) m} {n l : ℕ}
    (h : Arrived t d A n D) (hl : l ≤ n) : Arrived t d A l D :=
  ⟨h.domain,h.first,h.stop,h.actual,h.margin,
    fun j hj => h.values j (hj.trans_le hl),fun j hj => h.past j (hj.trans_le hl)⟩

end Critical.Shield.Method.Vary
