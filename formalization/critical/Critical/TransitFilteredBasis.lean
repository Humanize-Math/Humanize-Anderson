import Critical.TransitSparseUpgrade
import Critical.TransitSparseTariff

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFilteredBasisInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


namespace Sparse
open Room
variable (v : Input) (V : ℕ → (ℕ → Ω) → UnitTorusOperator)

/-- A cellwise majorant of the complete remainder. The increments may
be grouped in any order as long as their sum bounds the tested kernel
and each cell obeys its own localized moment budget. -/
def Assigned : Prop :=
  ∃ τ : ∀ l, Fin (s.grid.tiles l).n → (ℕ → Ω) → ℝ,
  (i₀ ≤ j₀ → ∀ z, h.Follows z v (fun k => V k z) (i₀) (j₀) →
    sizeKernel (a₀) (sandwich (a₀) z v.2.1 (V (j₀) z)) ≤
      sizeKernel (a₀) (pure (a₀) (b₀) z (sandwich (b₀) z v.2.1 (V (i₀) z))) +
        ∑ l ∈ Finset.Ico (i₀) (j₀), ∑ j, (h.alarmCell l j).indicator (τ l j) z) ∧
  ∀ l ∈ Finset.Ico (i₀) (j₀),
    ∃ (c : Fin (s.grid.tiles l).n → ℝ) (F : Fin (s.grid.tiles l).n → (ℕ → Ω) → ℝ),
      (∀ j, 0 ≤ c j) ∧ (∑ j, c j) ≤ source β A v / s.grid.t (l+1) ∧
      ∀ j, (∀ z, 0 ≤ F j z) ∧ AEStronglyMeasurable (F j) ν ∧
        eLpNorm (F j) 16 ν ≤ ENNReal.ofReal (c j) ∧
        ∀ᵐ z ∂ν, z ∈ h.alarmCell l j → τ l j z ≤ F j z

end Sparse


end Gauge.Shot
end Critical.Shield.Method.Vary
