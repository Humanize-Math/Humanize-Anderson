import Critical.MeterSharedMotion
import Critical.MeterPhysicalRow
import Critical.MeterTerminalPoints

/-! Joint Gaussian motions for Fourier observations and the variance.
The derivative of the half square uses the original deterministic mean. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance thermalMotionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)



namespace Shot
variable (p : g.Shot y) (h : g.Room w)
  {v : Input} {U : (ℕ → Ω) → Operator} {D : ℝ}
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime y
local notation "E₀" => h.safe (g.grid.firstFace y)

open Tangent

def modeFunctional (k : Grid 4) (z : ℕ → Ω) : Operator →L[ℝ] ℝ :=
  let f : UnitTorusL2 := p.modeState h k z
  (-(Meter.refSum t₀ (kinetic w.2.1) k)^2) •
    (Complex.reCLM.comp (((innerSL ℂ f).comp
      (ContinuousLinearMap.apply ℂ UnitTorusL2 f)).restrictScalars ℝ))

def thermalMotion (U : (ℕ → Ω) → Operator) : Prop :=
  ∃ d : MotionData g U,
    (∀ k, lowProbe k → d.Read (p.observedMode k w) (p.modeFunctional h k)) ∧
    d.Read (fun z => p.centeredProbe w z ^ 2 / 2)
      (fun z => p.centeredProbe w z • p.modeFunctional h 0 z)

theorem thermal_add (v : Input) (U : (ℕ → Ω) → Operator) (k : Grid 4) (z : ℕ → Ω) :
    p.actualMode h v k z + p.modeFunctional h k z (U z) =
      p.speedMode h v (p.shiftedJet h v U) k z := by
  let f : UnitTorusL2 := p.modeState h k z
  have he : p.modeFunctional h k z (U z) =
      (-(Meter.refSum t₀ (kinetic w.2.1) k)^2) * (⟪U z f,f⟫_ℂ).re := by
    rw [← inner_conj_symm,Complex.conj_re]
    rfl
  rw [he,actualMode,speedMode,speedMode,shiftedJet,ContinuousLinearMap.add_apply,
    ← add_assoc,inner_add_left,inner_add_left,Complex.add_re,Complex.add_re]
  unfold f
  simp only [inner_add_left,Complex.add_re]
  ring

theorem physical_integrable (hw : ∀ᶠ u in 𝓝 w, g.Room u) (v : Input) (k : Grid 4) :
    IntegrableOn (p.actualMode h v k) (E₀) ν₀ ∧
      IntegrableOn (fun z => p.centeredProbe w z * p.actualMode h v 0 z) (E₀) ν₀ := by
  refine ⟨(p.modeRow_integrable h hw v k).congr (p.modeRow_eq h hw v k),
    (p.product_integrable h hw v).congr ?_⟩
  exact (p.modeRow_eq h hw v 0).mono fun z hz => congrArg (p.centeredProbe w z * ·) hz

end Shot
end Gauge
end Critical.Shield.Method.Vary
