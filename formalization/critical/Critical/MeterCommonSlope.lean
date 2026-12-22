import Critical.MeterBaseSlope
import Critical.MeterMatch

/-! No tape or exceptional event is used in the definition of the
base quotient. It agrees identically for any two grids in the strip. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance baseCommonFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {x z : State} {i j : ℕ}
  {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)


namespace Shot
open LinearFlow.Meter Tangent
variable (p : g.Shot y) (h : g.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (g.grid.firstFace y)
local notation "j₀" => g.grid.firstFace y
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)



variable {s : Gauge W φ m B M} (p' : s.Shot y) (h' : s.Room w)
    (he : ⌊A⌋₊ = ⌊M⌋₊)

include p p' he in
theorem same_stage :
    h.stage (g.grid.firstFace y) = h'.stage (s.grid.firstFace y) := by
  have ht : g.startTime = s.startTime := by
    rw [startTime,startTime,micro,micro,record_length,record_length,he]
  obtain ⟨hl,hu⟩ := g.grid.first_match s.grid ht
    ((g.grid.logPoint_mono (Nat.zero_le _)).trans p.arc.1)
    (p.arc.2.trans (g.grid.log_terminal _)) (p'.arc.2.trans (s.grid.log_terminal _))
  rw [← hl]
  exact (g.fixed_sync s he h.pos w.2.1).phase _ hu

include p p' h h' he in
theorem same_potential :
    g.potentialAt (g.grid.firstFace y) w = s.potentialAt (s.grid.firstFace y) w := by
  funext z
  rw [h.potential,h'.potential,p.same_stage h p' h' he]

private theorem contact_ext {c d : Contact (ℕ → Ω) β}
    (ht : c.s = d.s) (hb : c.b = d.b) (ha : c.a = d.a) : c = d := by
  cases c
  cases d
  simp_all only [Contact.mk.injEq,and_self]

include he in
theorem same_contact : h.contact p.bound p.arc = h'.contact p'.bound p'.arc := by
  refine contact_ext rfl ?_ rfl
  exact congrArg (restrictSample (restore_measurable W)) (p.same_stage h p' h' he)

include h h' he in
theorem same_centered : p.centeredProbe w = p'.centeredProbe w := by
  have hh : p.observedMode 0 w = p'.observedMode 0 w := by
    funext z
    rw [p.mode_eq 0 h,p'.mode_eq 0 h',p.same_contact h p' h' he]
  unfold centeredProbe
  rw [hh]

include he in
theorem same_baseSlope (v : Input) (k : Grid 4) (hw : ∀ᶠ u in 𝓝 w, g.Room u)
    (hw' : ∀ᶠ u in 𝓝 w, s.Room u) :
    ∀ᶠ a in offsets w, p.baseSlope v k a = p'.baseSlope v k a := by
  filter_upwards [offsets_base.eventually (hw.and hw'),(offsets_move v).eventually (hw.and hw')]
    with a ha hb
  have hd : potentialSlope g y v a = potentialSlope s y v a := by
    funext z
    change g.Room a.1 ∧ s.Room a.1 at ha
    change g.Room (a.1 + a.2 • v) ∧ s.Room (a.1 + a.2 • v) at hb
    rw [potentialSlope,potentialSlope,p.same_potential hb.1 p' hb.2 he,
      p.same_potential ha.1 p' ha.2 he]
  funext z
  have hf : p.modeState ha.1 k z = p'.modeState ha.2 k z := by
    apply Subtype.ext
    change (ha.1.contact p.bound p.arc).G z _ = (ha.2.contact p'.bound p'.arc).G z _
    rw [p.same_contact ha.1 p' ha.2 he]
  rw [baseSlope,baseSlope,dif_pos ha.1,dif_pos ha.2,speedMode,speedMode,hd,hf]

end Shot
end Gauge
end Critical.Shield.Method.Vary
