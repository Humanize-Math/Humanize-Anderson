import Critical.TransitResetWalk
import Critical.TransitFreezeLaws
import Critical.TransitSeedLaws
import PaperAlignment.FieldMean

/-! Tests on all Fourier projections admitted by the rule, with an
actual expectation at each point, on one common field. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fieldLawFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 730000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C α Z η : ℝ} {r : Rules}


open Trajectory (StripPoint fromPaper)
open Trajectory.Rules (PaperField)
open RealAxis (Controlled)

theorem LawRays.paper (h : LawRays W φ m B J R N Z C α r)
    (hc : 0 ≤ C) (v : PaperField r N n η)
    (hl : (4/3)*N ≤ L) (hu : L ≤ 2*N) (hn : activeStrip N n) (hs : N < (n:ℝ)+1) :
    ∃ F : (Fourier → ℝ) → StripPoint → ℝ,
      (∀ w, Site W φ m B J R N L n w → ∃ h : RealAxis.Anchor φ (Seed.copy W 0),
        h.law = stateLaw W φ (-w.1) w.2.1 ∧ h.sized Z C α ∧
          ∀ f, Controlled Z f → h.average f = F f w) ∧
      ∀ f, Controlled Z f →
        v.Controls (PaperSite W φ m B J R N L η n) (F f) (C * Real.exp (-5*α*Z)) := by
  obtain ⟨F,hF⟩ := h L hl hu n hn hs
  refine ⟨F,fun _ hw => (hF _ hw).2.1,?_⟩
  intro f hf
  apply v.controls (by positivity)
  · exact fun _ hp => ⟨(hF _ hp.1).1,hp.2⟩
  · exact fun _ hp => ((hF _ hp.1).2.2 f hf).1
  exact fun _ hp => ((hF _ hp.1).2.2 f hf).2

theorem StillRays.paper (h : StillRays W φ m B J R N Z C α r)
    (hc : 0 ≤ C) (v : PaperField r N n η)
    (hl : (4/3)*N ≤ L) (hu : L ≤ 2*N) (hn : activeStrip N n) (hs : N < (n:ℝ)+1) :
    ∃ s : Gauge W φ m B (max N (n:ℝ)), ∀ f, Controlled Z f →
      v.Controls (PaperSite W φ m B J R N L η n) (s.still Z f) (C * Real.exp (-5*α*Z)) := by
  obtain ⟨s,hF⟩ := h L hl hu n hn hs
  refine ⟨s,?_⟩
  intro f hf
  apply v.controls (by positivity)
  · exact fun _ hp => ⟨(hF _ hp.1).1,hp.2⟩
  · exact fun _ hp => ((hF _ hp.1).2 f hf).1
  exact fun _ hp => ((hF _ hp.1).2 f hf).2

theorem FaceRays.paper (h : FaceRays W φ m B J R N Z C α r)
    (hc : 0 ≤ C) (v : PaperField r N n η)
    (hl : (4/3)*N ≤ L) (hu : L ≤ 2*N) (hn : activeStrip N n) (hs : N < (n:ℝ)+1) :
    ∃ s : Gauge W φ m B (max N (n:ℝ)), ∀ f, Controlled Z f →
      v.Controls (PaperSite W φ m B J R N L η n) (s.test Z f) (C * Real.exp (-5*α*Z)) := by
  obtain ⟨s,hF⟩ := h L hl hu n hn hs
  refine ⟨s,?_⟩
  intro f hf
  apply v.controls (by positivity)
  · exact fun _ hp => ⟨(hF _ hp.1).1,hp.2⟩
  · exact fun _ hp => ((hF _ hp.1).2 f hf).1
  exact fun _ hp => ((hF _ hp.1).2 f hf).2

end Critical.Shield.Method.Vary
