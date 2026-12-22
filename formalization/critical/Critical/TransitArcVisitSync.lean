import Critical.TransitArcVisitMeasured
import Critical.TransitSparseAlign
import Critical.TransitArcRooms
import Critical.MeterMatch

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcVisitSyncInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 610000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {i j : ℕ}
open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}


namespace Gauge
variable {w u v : Input} {θ : ℕ → ℝ} {a b : ℕ → Input}
  {s : Gauge W φ m B A}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Tangent

open Lens.FixedTrack



namespace VisitProbe
variable {g : Gauge W φ m B N} {t' : Gauge W φ m.half B N}
  (d : s.VisitProbe) (p : t'.Shot d.y)

theorem half_sample (g : Gauge W φ m B N) (he : ⌊A⌋₊ = ⌊N⌋₊)
    (hl : -N ≤ d.y) (hu : d.y < -β*N) (h : s.Room w) (h' : t'.Room w)
    (k : Grid 4) : d.p.harmonic k w = p.harmonic k w := by
  have hp := g.strip_shot hl hu.le
  have ht : s.startTime = g.startTime := by
    rw [startTime,startTime,micro,micro,record_length,record_length,he]
  obtain ⟨hl',hu'⟩ := s.grid.first_match g.grid ht
    ((s.grid.logPoint_mono (Nat.zero_le _)).trans d.p.arc.1)
    (d.p.arc.2.trans (s.grid.log_terminal _)) (hp.arc.2.trans (g.grid.log_terminal _))
  have hh := Prefix.half g t'
  have he' : h.stage (s.grid.firstFace d.y) = h'.stage (t'.grid.firstFace d.y) := by
    rw [← (hh.shot hp hu).2]
    have h₀ : h.stage (s.grid.firstFace d.y) =
        (g.fixedCourse h.pos w.2.1).pre (g.grid.firstFace d.y) := by
      rw [← hl']
      exact (s.fixed_sync g he h.pos w.2.1).phase _ hu'
    exact h₀.trans (hh.pre _ (hp.early hu) h.pos w.2.1)
  have he'' : (h.contact d.p.bound d.p.arc).b = (h'.contact p.bound p.arc).b :=
    congrArg (restrictSample (restore_measurable W)) he'
  funext z
  have hb : Lens.triple (h.contact d.p.bound d.p.arc) z =
      Lens.triple (h'.contact p.bound p.arc) z := by
    unfold Lens.triple
    rw [he'']
    rfl
  rw [d.p.harmonic_eq k h,p.harmonic_eq k h',(Lens.terminal_spec _ z h.near q.short).2,
    (Lens.terminal_spec _ z h'.near q.half.short).2,hb]
  rfl

theorem half_test (g : Gauge W φ m B N) (he : ⌊A⌋₊ = ⌊N⌋₊)
    (hl : -N ≤ d.y) (hu : d.y < -β*N) (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hw' : ∀ᶠ u in 𝓝 w, t'.Room u) (v : Input) (k : Option (Grid 4)) :
    ∀ᶠ a in offsets w, d.test v k a = (VisitProbe.mk d.y p).test v k a := by
  filter_upwards [offsets_base.eventually (hw.and hw'),(offsets_move v).eventually (hw.and hw')]
    with a ha hb
  change s.Room a.1 ∧ t'.Room a.1 at ha
  change s.Room (a.1 + a.2 • v) ∧ t'.Room (a.1 + a.2 • v) at hb
  have h₁ := d.half_sample p g he hl hu ha.1 ha.2
  have h₂ := d.half_sample p g he hl hu hb.1 hb.2
  funext z
  cases k <;> simp only [test,mixed,slope,change,Shot.harmonicFluctuation,h₁,h₂]

end VisitProbe
end Gauge
end Critical.Shield.Method.Vary
