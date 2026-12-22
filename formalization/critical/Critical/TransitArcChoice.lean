import Critical.TransitFlatLocal
import Critical.TransitArcSectionControl

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitArcChoiceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {k : ℕ} {b : MassBox φ}
  (p : Batch W φ m B r k) (f : ∀ i, Option (Launch W i b)) (A : ℝ)
  (z : Transit) {i : Cutoff} {j : ℕ} {x : ℝ}

open Trajectory.Chart MeanPath
variable {u : ℝ}
open Trajectory.Body.Link


open LinearFlow Gauge

variable {R T K δ κ L ξ D U : ℝ}

open Trajectory (StripChain)
variable {γ : ℝ} {q : Plan γ} {e : Method q.setup}
  {F : ℝ → State → Fast} {M N H V : ℝ}

def StripTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup)
    (B J V : ℝ) (r : Rules) : Prop :=
  ∃ κ > (0:ℝ), 8000000*(d.s.β/2) < 3*κ ∧
    CoordinateControl W φ m B J V r κ ∧ Gauge.SurveyTests W φ m B V κ

theorem transit_choice (v : Rules) (s : Plan γ) :
    ∃ z : Transit, 8*v.accumulated ≤ z.D ∧ z.η < 1/512 ∧
      8*(2*z.σ) < min (v.c/2) (γ/120) := by
  let D := max 1 (8*v.accumulated)
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  let a := min (v.c/2) (γ/120)
  have ha : 0 < a := lt_min (half_pos v.rate) (by have := s.beta; positivity)
  have hs : 0 < a/32 := by positivity
  refine ⟨⟨D,a/32,1/1024,hD,hs,by norm_num,by norm_num⟩,le_max_right _ _,by norm_num,?_⟩
  change 8*(2*(a/32)) < a
  linarith only [ha]

end Batch
end Critical.Shield.Method.Vary
