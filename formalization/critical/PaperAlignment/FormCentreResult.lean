import PaperAlignment.FormCentreChoice
import PaperAlignment.FormArcResult

/-! Simultaneous selection in observation units on the original probability space. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance centreChoiceResultFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open FinalRow OffBall
variable {H : ℝ}

def ObservationFrames [PrefixWidth] (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B H : ℝ)
    (rates : Contact.Rates) : Prop :=
  ∀ (J : ℝ) (f : ℕ → Frame Ω m) (x : ℕ → ℝ), ∀ hx : Along f x,
    Tendsto (fun n => (f n).a.i.length) atTop atTop →
    (∀ᶠ n in atTop, (f n).admitted W φ L B J rates) →
    (∀ᶠ n in atTop, AtCap φ rates P J (f n) (x n)) →
    Tendsto (fun n => (f n).a.i.ε/Real.exp (x n)) atTop (𝓝 0) →
    ∀ p : ℝ, 0 ≤ p → p < H → ∀ E, SourcePrice P f p E →
      SelectedArc W φ L B H f x hx p E false ∧
      ∀ (A : ℕ → Set (ℕ → Ω)) (κ γ : ℕ → ℝ),
        Tendsto κ atTop (𝓝 0) → Tendsto γ atTop (𝓝 0) →
        (∀ᶠ n in atTop, BallInput W (A n) (κ n * Real.exp (x n)) ∧ E n ⊆ A n ∧
          Real.exp (-γ n*(f n).a.i.length)*(Seed.product P : Measure (ℕ → Ω)).real (A n) ≤
            (Seed.product P : Measure (ℕ → Ω)).real (E n)) →
        SelectedArc W φ L B H f x hx p E true

theorem ArcFrames.observations [PrefixWidth] (hs : ArcFrames W φ m L B H rates)
    (hp : PaperPrefixAt W φ m L B T rates) (hm : m.Profiles) :
    ObservationFrames W φ m L B H rates := by
  intro J f x hx hl ha hu ht p h₀ hH E hE
  obtain ⟨h,h'⟩ := hs.estimates hp hm hx hl ha ht h₀ hH hE hu
  exact ⟨h.select hx,fun A κ γ hk hg hw => (h' A κ γ hk hg hw).select hx⟩

theorem paper_observation_selection [StandardBorelSpace Ω] [Nonempty Ω] (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (H T : ℝ) (hH : 0 ≤ H)
    (hL : 0 ≤ L+1) (hβ : β ≤ 1/100000000)
    (hδ : q.δ ≤ β) (hh : 103 < m.H) (hh' : m.H ≤ 104) :
    ∀ᶠ B in atTop, ∃ (a : Method q.setup) (b : Bank) (rates : Contact.Rates), a.H = m.H ∧ a.width.B = m.width.B ∧
      a.C = m.C ∧ a.probes = b.tests ∧ Nonempty (Family a) ∧
      ThermalPrefixAt W φ a L B T rates ∧
      ∀ [PrefixWidth], ThermalFrames W φ a L B H rates ∧ SourceFrames W φ a L B H rates ∧
        ArcFrames W φ a L B H rates ∧ ObservationFrames W φ a L B H rates := by
  filter_upwards [paper_arc_selection W φ m H T hH hL hβ hδ hh hh'] with B h
  obtain ⟨a,b,r,h₁,h₂,h₃,h₄,hd,hp,hs⟩ := h
  refine ⟨a,b,r,h₁,h₂,h₃,h₄,hd,hp,?_⟩
  intro ζ₀
  exact ⟨hs.1,hs.2.1,hs.2.2,hs.2.2.observations (ThermalPrefixAt.basic hp)
    (Classical.choice hd).profiles⟩

end Critical.Shield.Alarm.Selection

#print axioms Critical.Shield.Alarm.Selection.paper_observation_selection
