import Critical.PivotEntry
import Critical.PivotTensor
import Critical.PivotForward

/-! Initial mass, covariance and all ten kinetic readings on the
same sample space. Undo the two outer Green factors separately
at each frequency before taking the kinetic differences. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pivotRowsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open TwoLoop.Physical
namespace Gauge.Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "k₀" => s.grid.firstFace y
variable (p : s.Shot y) (h : s.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (k₀)
variable (hw : ∀ᶠ u in 𝓝 w, s.Room u) (σ : ℝ)


include hw in
theorem finite_forward (x : Velocity MatrixData) :
    IntegrableOn (fun z => p.forwardMap h σ z x) (E₀) ν₀ :=
  p.finite_tangent h hw (forward σ w.2.1.2.1 x)

def factorAt (k : Grid 4) :=
  (c₀).base^2 / (cutoffGreenSymbol (c₀).S (matrixSymbol h.data.G k))^2

theorem factorAt_zero : p.factorAt h 0 = 1 := by
  have he : matrixSymbol h.data.G 0 = 1 := by
    simp [matrixSymbol,matrixForm,periodicFrequency,gridPoint]
  rw [factorAt,he]
  exact div_self (sq_pos_of_pos (c₀).base_pos).ne'

def spectrum : Velocity MatrixData →ₗ[ℝ] (Grid 4 → ℝ) :=
  LinearMap.pi fun k => p.factorAt h k •
    Tangent.Match.average (T := p.forwardMap h σ) (μ := (ν₀).restrict (E₀))
      (p.finite_forward h hw σ) k

def massRow : Row MatrixData :=
  (c₀).S • Tangent.Match.average (T := p.forwardMap h σ) (μ := (ν₀).restrict (E₀))
    (p.finite_forward h hw σ) 0

def kineticRow : Velocity MatrixData →ₗ[ℝ] MatrixData :=
  Tangent.Match.project.comp (p.spectrum h hw σ)

def varianceRow : Row MatrixData :=
  Tangent.Match.variance (T := p.forwardMap h σ) (μ := (ν₀).restrict (E₀)) (c₀) ν₀
    (div_nonneg q.setup.bound s.startTime_pos.le)
    (fun z => h.bounded p.bound (restore W z)) (p.finite_forward h hw σ)

theorem massRow_eq (x : Velocity MatrixData) :
    p.massRow h hw σ x = (c₀).S * p.spectrum h hw σ x 0 := by
  rw [spectrum,LinearMap.pi_apply,p.factorAt_zero,one_smul]
  rfl

theorem varianceRow_eq (x : Velocity MatrixData) :
    p.varianceRow h hw σ x =
      2 * ∫ z in (E₀), (Tangent.Match.constantMode (c₀) z - ∫ u, Tangent.Match.constantMode (c₀) u ∂ν₀) *
        obs 0 (p.forwardMap h σ z x) ∂ν₀ :=
  Tangent.Match.centered (T := p.forwardMap h σ) (μ := (ν₀).restrict (E₀)) (c₀) ν₀
    (div_nonneg q.setup.bound s.startTime_pos.le)
    (fun z => h.bounded p.bound (restore W z)) (p.finite_forward h hw σ) x

end Gauge.Shot
end Critical.Shield.Method.Vary
