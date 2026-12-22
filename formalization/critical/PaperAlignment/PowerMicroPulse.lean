import PaperAlignment.PowerMicroMiddle

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
open MeanPath
variable {L R A M t ρ : ℝ} {w : Input} {s : Gauge W φ m B A} {j k : ℕ}
open Shot Alarm.OffBall Board.Micro


open Board Board.Green Tangent.Even Alarm.OffBall.Source
open private map_entries from Critical.TangentFlowPulsePrefix
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

theorem pulse_actual (h : s.Room w)
    (hj : j ≤ s.grid.k) (hy : t ∈ s.grid.arc j)
    {p : ℕ} {σ r D : ℝ} {hs : 0 < σ}
    (hu : Arc.Entries (supply P) p hs r (courseField (s.fixedCourse h.pos w.2.1) j t) D) :
    Arc.Entries ν₀ p hs r (h.contact hj hy).field D := by
  let a := h.readTape hj hy
  let Y := m.restoredTape W φ h.data.i s.grid j
  have hm' : Measurable Y := m.restoredTape_meas W φ h.data.i s.grid j
  have he : (ν₀).map Y = (supply P).map (h.deck j) :=
    m.restore_law W φ h.data.i s.grid j
  have hx : (h.contact hj hy).field = a.field ∘ Y :=
    funext (h.pulse_field hj hy)
  have hy' : courseField (s.fixedCourse h.pos w.2.1) j t = a.field ∘ h.deck j :=
    by
      exact funext (fun z => (h.pulse_deck hj hy z).symm)
  rw [hx]
  rw [hy'] at hu
  exact map_entries hm' (h.deck_measurable j) he a.field a.field_meas hu
theorem pulse_sample {x : State} (h : s.Room (-A,x,0)) :
    s.fixedCourse h.pos x = s.sample x := by
  have hg (M : ℝ) (hp : 0 < M) (he : M = A) :
      s.fixedCourse hp x = s.sample x := by subst M; exact s.fixed_at_base x
  exact hg _ h.pos (neg_neg A)
end Critical.Shield.Method.Vary.Gauge.Room
end
