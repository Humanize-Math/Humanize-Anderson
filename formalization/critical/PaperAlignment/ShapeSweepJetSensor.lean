import PaperAlignment.ShapeSweepJetReady
import PaperAlignment.ShapeSolveResult
import PaperAlignment.ShapeSolveLink
import PaperAlignment.ShapeChordSensor

/-! The terminal readout in the shape sensor has exactly the physical
scale and direction used in the signed difference quotient. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeSweepJetSensor : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 430000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent Gauge.Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
open RealAxis (Controlled)
variable {y X Z σ l : ℝ} {f : Fourier → ℝ}

open Lifts (MatrixData)
open Tangent.Radii
open scoped ENNReal
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "Op" => UnitTorusOperator
variable {τ C K L : ℝ} (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u)
    (d : Fit N A τ) (hu : β ≤ 1/100000000)
    {U : ℕ → Bloc → (ℕ → Ω) → Op}
local notation "endIndex" => Tangent.Radii.count N A τ
local notation "rad" => Tangent.Radii.radius N A τ
local notation "centre" => hw.self_of_nhds

theorem at_radius (p : (F.pinned r₀).Shot y)
    (hy : y = Real.log (rad (min j (endIndex)))) {X : Bloc} {D : ℝ}
    (hc : ∀ t, eLpNorm ((shapeSensor hw d hu U).sample j X t) 128
      ((shapeSensor hw d hu U).law j) ≤ ENNReal.ofReal D) :
    Tested p (centre) (directionAt (rad 0) w.2.1.2.1 X) X.1 (U j X) D := by
  subst y
  exact hc

theorem sensor_test {u : State} (p : (F.pinned r₀).Shot (-Critical.Budget.a*A))
    (hg : 0 < w.2.1.2.1)
    (hc : (shapeSensor hw d hu U).Controlled C K L w.2.1.2.1 u) :
    Tested p (centre) (0,u,0) 1
      (U (endIndex) (Match.ShapeSolve.vector (rad 0) w.2.1.2.1 u))
      (terminalPrice N A τ C w.2.1.2.1) := by
  let V := Match.ShapeSolve.vector (rad 0) w.2.1.2.1 u
  have he : -Critical.Budget.a*A = Real.log (rad (min (endIndex) (endIndex))) := by
    rw [min_self,radius,if_neg (lt_irrefl _),Real.log_exp]
    unfold Critical.Budget.a
    ring
  have hh := at_radius hw d hu p he (X := V) (U := U)
    (D := terminalPrice N A τ C w.2.1.2.1) (hc.2.2.2.2.2.2 _ le_rfl)
  rw [show directionAt (rad 0) w.2.1.2.1 V = (0,u,0) from
    velocity_vector (d.pos (Nat.zero_le _)) hg u] at hh
  exact hh

end ShapeGauges
end Critical.Shield.Method.Vary
end
