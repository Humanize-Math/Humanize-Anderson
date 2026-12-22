import Critical.MeterSharedMotion
import Critical.AnnulusCharts

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)


namespace Shot

variable {g : Gauge W φ m B A} {U : (ℕ → Ω) → Operator}


namespace MotionData
variable (d : MotionData g U)

/-- The annuli, the local Gaussian copies and one common second-moment
budget are shared across the terminal readings. -/
structure Annuli where
  charts : d.b.Charts ν₀ d.ρ
  K : ℝ
  price : K^2 * d.ρ.real univ *
    (∫ x, ‖d.b.raw x.2 x.1‖^2 ∂(ν₀).prod d.ρ) ≤ Real.exp (crudePrice m*A)

namespace Annuli
variable {d} (a : d.Annuli)

def Test (F : (ℕ → Ω) → ℝ) (D : (ℕ → Ω) → Operator →L[ℝ] ℝ) : Prop :=
  Functional ν₀ F (fun z => (D z).comp (d.L z)) a.K ∧
    a.charts.Differentiates F (fun z => (D z).comp (d.L z))

theorem read {F : (ℕ → Ω) → ℝ} {D : (ℕ → Ω) → Operator →L[ℝ] ℝ}
    (h : a.Test F D) : d.Read F D := by
  obtain ⟨hi,hb⟩ := a.charts.cost h.1
  refine ⟨a.charts.usable h.1 h.2,?_,?_⟩
  · rw [d.eq]
    exact hi
  rw [d.eq]
  exact hb.trans a.price

end Annuli
end MotionData
end Shot
end Gauge
end Critical.Shield.Method.Vary
