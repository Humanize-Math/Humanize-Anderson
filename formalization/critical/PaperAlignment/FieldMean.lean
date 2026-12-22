import Critical.MeterRules
import PaperAlignment.RulesVariation

/-! The terminal mean is the actual gauge observable on the chosen strip.
The radius and anchor may be chosen after the smooth field. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fieldRulesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def PaperSite (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N L η : ℝ)
    (n : ℕ) (p : StripPoint) : Prop :=
  Site W φ m B J R N L n (fromPaper p) ∧ η ≤ (fromPaper p).2.1.2.1 ∧ 0 < p.2.1.2.1

theorem ObservesMean.paper (h : ObservesMean W φ m B J R N r)
    (v : PaperField r N n η) (s : Gauge W φ m B A)
    (he : ⌊A⌋₊ = n) (ha : N ≤ A) (L : ℝ) :
    v.Controls (fun p => PaperSite W φ m B J R N L η n p ∧ A ≤ p.1)
      (s.view (-β*L)) (cost r N) := by
  obtain ⟨b,hb⟩ := h.instruments n
  have hc : 0 < r.K := lt_of_lt_of_le (by norm_num) r.size
  apply v.controls (by unfold cost; positivity)
  · rintro p ⟨⟨hs,hh,hp⟩,_⟩
    exact ⟨h.covers _ hs.range,hh,hp⟩
  · rintro p ⟨⟨hs,_⟩,hp⟩
    exact h.regular s he ha _ (by simpa [fromPaper] using hp) hs
  rintro p ⟨⟨hs,_⟩,hp⟩ d hd
  rw [hb] at hd
  exact (views_good.mp hd).2 s he ha (by simpa [fromPaper] using hp) hs

end Critical.Shield.Method.Vary
