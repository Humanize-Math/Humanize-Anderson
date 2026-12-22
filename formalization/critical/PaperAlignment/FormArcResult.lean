import PaperAlignment.FormSourceResult
import PaperAlignment.FormArcSample

/-! Selection on the original product for pre-insertion observations
and for a moving time on the subsequent closed arc. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcResultSourceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3500

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J L T : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange} {a : Course (Space Ω) m}
  {k j : ℕ}
open Method.Vary OffBall.Source Mass.Force Scan Contact.HeatBudget MeanPath


theorem paper_arc_selection [StandardBorelSpace Ω] [Nonempty Ω] (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (H T : ℝ) (hH : 0 ≤ H)
    (hL : 0 ≤ L+1) (hβ : β ≤ 1/100000000)
    (hδ : q.δ ≤ β) (hh : 103 < m.H) (hh' : m.H ≤ 104) :
    ∀ᶠ B in atTop, ∃ (a : Method q.setup) (b : Bank) (rates : Contact.Rates), a.H = m.H ∧ a.width.B = m.width.B ∧
      a.C = m.C ∧ a.probes = b.tests ∧ Nonempty (Family a) ∧
      ThermalPrefixAt W φ a L B T rates ∧
      ∀ [PrefixWidth], ThermalFrames W φ a L B H rates ∧ SourceFrames W φ a L B H rates ∧
        ArcFrames W φ a L B H rates := by
  filter_upwards [paper_source_selection W φ m H T hH hL hβ hδ hh hh'] with B h
  obtain ⟨a,b,r,h₁,h₂,h₃,h₄,hd,hp,hs⟩ := h
  refine ⟨a,b,r,h₁,h₂,h₃,h₄,hd,hp,?_⟩
  intro ζ₀
  exact ⟨hs.1,hs.2,hs.2.arcs⟩

end Critical.Shield.Alarm.Selection

#print axioms Critical.Shield.Alarm.Selection.paper_arc_selection
