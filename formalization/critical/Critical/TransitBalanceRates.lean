import Critical.TransitBalancePrefix

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance transitBalanceRatesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β N K B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}
  {a : Course (Space Ω) m} {H M : ℝ}
open Alarm.Mass Alarm.Mass.Force Set OffBall.Source.Scan


variable {ρ : ℝ}

/-- The whole prefix, before its last fractional shell, has a deterministic
weight in the vanishing estimate.  No further hypothesis on the selected
retained cutoff or the length of the last shell is needed. -/
theorem SurveyRange.late_cost (h : SurveyRange W φ m L B J scope rates e)
    (hb : 0 < B) (d : Family m) (hr : ρ < 1/512) : Half.LateCost P scope ρ := by
  intro v hl ha _ _ step
  obtain ⟨p,hp,ht⟩ := h.points
  have ho n := h.origin _ (v n).allowed
  have he n := h.record _ (v n).allowed
  obtain ⟨r⟩ := WideRecord.reference hl he
  have hc := (h.retained_bare hb d.profiles d.moving hl ha step).priced
    d.profiles d.moving hl r (by linarith only [hr] : ρ < 1/8)
  have hd := Mark.priced_third (step := step) hr d.profiles d.moving p.strength p.top hp p.rate
    ho hl (ht v hl ha) hb (by positivity) (WideRecord.size hl he)
  have hs : ρ < 1/2 := by linarith only [hr]
  have hy := hd.smooth hs hc r ho hl d.profiles p.top hp p.rate p.strength (ht v hl ha)
  exact Mark.priced_prefix hc r ho hl he hs
    (hy.anchors (by linarith only [hr]) d.profiles d.moving hl r hc.plain ho)

namespace Half
variable {A : ℝ} {f : ℕ}

theorem Readings.of_fourth
    (bounds : SurveyBounds W φ m (L+1) B (Domain W φ m L B J A) H)
    (h : SurveyRange W φ m L B J (Domain W φ m L B J A) rates e)
    (hb : 0 < B) (hρ : ρ < 1/512)
    (hl : OnCourses W φ m L B J A (fun b => b.LocalFourth P f))
    (hg : OnCourses W φ m L B J A (fun b => b.PlainFourth P f)) :
    Readings W φ m L B J A ρ f := by
  obtain ⟨d⟩ := bounds.family
  exact Readings.of_cost bounds h hb (by linarith only [hρ]) (h.late_cost hb d hρ) hl hg

end Half
end Critical.Shield.Method
