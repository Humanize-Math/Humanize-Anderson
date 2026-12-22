import PaperAlignment.FormCentreCoordinates
import PaperAlignment.FormLastEstimates

/-! The selected original sample lies in the prescribed event. Both the
sample and the operator bounds use the specified observation time. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance centreLevelFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3500

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J L T : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange} {a : Course (Space Ω) m}
  {k j : ℕ}
open Method.Vary OffBall.Source Mass.Force Scan Contact.HeatBudget MeanPath


open OffBall
variable {H p : ℝ}

variable [ζ₀ : PrefixWidth]



variable {v : ℕ → Visit (supply P) (CourseRange W φ m L B)} {X : ℕ → Set (Space Ω)}
  {f : ℕ → Frame Ω m} {E : ℕ → Set (ℕ → Ω)} {zero : Bool}


open Critical.Form.Units
variable {b : ThermalChoice W φ v H p X} {a : b.Spatial} {z : ℕ → ℕ → Ω}

open ArcRead
variable {ι : ℕ → ℕ} {s : Ratio}


open Removal

variable {x : ℕ → ℝ} {F : ℕ → ℕ → Set (ℕ → Ω)}


namespace ArcOutput
variable {ρ : ℕ → ℕ}
    {h : ∀ n, (x ∘ ρ) n ∈ (b.records (a.ξ n)).p.r.arc ((b.records (a.ξ n)).j+1)}
    (o : ArcOutput b a z ι s (x ∘ ρ) h)

include o in
theorem support_scale
    (hr : ∀ n, (b.records (a.ξ n)).p = (f (ρ n)).a ∧
      (b.records (a.ξ n)).j = (f (ρ n)).j ∧ (b.records (a.ξ n)).site.z = (f (ρ n)).center)
    (d : ℕ) :
    Tendsto (fun n => Centres.scale (f (ρ (ι n))) (x (ρ (ι n))) d) atTop (𝓝 (s.η b d)) := by
  refine (o.past.radius d).congr' (.of_forall fun n => ?_)
  let w := b.records (a.ξ (ι n))
  have hs : s.r n * w.radius = Real.exp (x (ρ (ι n))) := o.scaled n
  have h₁ : w.p = (f (ρ (ι n))).a := (hr (ι n)).1
  have h₂ : w.j = (f (ρ (ι n))).j := (hr (ι n)).2.1
  change w.relative d/s.r n = Centres.scale (f (ρ (ι n))) (x (ρ (ι n))) d
  unfold Centres.scale
  rw [← hs,← h₁,← h₂,Visit.relative,Real.sqrt_div (w.p.r.pos _).le,
    Visit.radius,div_div, mul_comm (s.r n)]
  
include o in
theorem support_small :
    Tendsto (fun n => Real.exp (x (ρ (ι n)))) atTop (𝓝 0) := by
  have ht := (a.mono.comp o.mono).tendsto_atTop
  have hh : Tendsto (fun n => (b.records (a.ξ (ι n))).radius) atTop (𝓝 0) :=
    b.selected.sparse.small.comp ht
  have he := s.limit.mul hh
  rw [mul_zero] at he
  exact he.congr' (.of_forall fun n => o.scaled n)

end ArcOutput
end Critical.Shield.Alarm.Selection
