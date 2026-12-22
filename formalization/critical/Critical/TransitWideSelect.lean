import Critical.TransitWidePick
import Critical.ScoreAligned

/-! The finite table also works when the last step has been shortened by an
arbitrary fraction of one mesh interval. The test is applied to the original
mesh, while the independent induction with half the horizon parameter is only
used for estimates along its smooth arcs. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitWideSelectInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
open Method.Vary OffBall.Source Mass.Force Scan Contact.HeatBudget
variable {L T α : ℝ} {rates : Contact.Rates} {e : TailRange}

variable {D₀ : ℝ} {hb : 0 ≤ D₀} {d : Direct.List} {i : ℕ}


variable {v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)}
   {r : Contact.Rates} {j : ℕ}



namespace Unbalanced

theorem finite_scores (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (T : ℝ)
    (hL : 0 ≤ L+1) (hB : 0 < B) (hT : TalentiSharpSobolev4)
    (hR : Trajectory.Chart.SeedRange φ (Seed.copy W 0) (β/2) L B)
    (hd : β ≤ 10*q.δ)
    (hK : 1 ≤ K) (hu : 1 < (β/6)^(1/4:ℝ)*K)
    (hδ : K*(8*(10*q.setup.δ)*(2*Shield.Frozen.margin m.H+1)) < 1)
    (hc : 0 ≤ m.width.B) (d : Direct.List) :
    ∀ᶠ n in atTop, Screens W φ (method hc d n m) L B T := by
  by_contra hh
  obtain ⟨g,r,hr,hm,hp,he⟩ := repeated hc d hh
  let a := route m g
  obtain ⟨l,e,hc'⟩ := (SelectionBounds.stable_control W φ a.half L hL hp hm hB hT).exists
  obtain ⟨e',hz,hp'⟩ := SurveyRange.uniform_points W φ a L B e
  have hn (i : ℕ) :
      ∃ b, Chosen W φ a L B K T e' i (bank hc d (r i)).tests b := by
    obtain ⟨_,_,hi⟩ := he i
    exact pick hR hd hc' hz hp' hB hp hm hu hi i
  choose v hv using hn
  exact exclude_chosen hL hB hp hm hK hδ hr hc d hv

end Unbalanced
end Critical.Shield.Alarm.Selection

namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance transitWideAlignedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B β b H : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary



open Alarm.Selection

theorem calibrated_wide (p : Alarm.Selection.Parameters α b β) (hT : TalentiSharpSobolev4) :
    ∀ᶠ H : ℝ in atTop, ∀ B : ℝ, 0 < B →
      SeedRange φ (Seed.copy W 0) (β/2) 2 B → ∀ l : Shield.Alarm.Direct.List, ∀ᶠ n in atTop,
      let m := p.candidate φ B l n
      Calibrated φ W p.readout (p.seed φ B) m B H ∧
        Unbalanced.Screens W φ m 2 B (|m.badRate|+13) := by
  filter_upwards [calibrated φ W p hT] with H hH B hB hr l
  obtain ⟨K,hK,hu,h⟩ := capacity p.positive p.tiny
  have hd : β ≤ 10*(p.seed φ B).δ := by
    change β ≤ 10*(β/2)
    linarith only [p.positive]
  have hf := Unbalanced.finite_scores W φ (p.scheme φ B) (|(p.scheme φ B).badRate|+13)
    (L := 2) (by norm_num) hB hT hr hd hK hu (reduced_margin h) (p.width φ B) l
  filter_upwards [hH B hB l,hf] with n hn he
  exact ⟨hn,he⟩

end Critical.Trajectory.Chart
