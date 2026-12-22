import Critical.MeterAnnuli

/-! A common presentation for the annulus integration by parts.
The Gaussian motion can be used with several observables of one potential. -/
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

structure MotionData (g : Gauge W φ m B A) (U : (ℕ → Ω) → Operator) where
  H : Type
  Γ : Type
  I : Type
  [hn : NormedAddCommGroup H]
  [hs : NormedSpace ℝ H]
  [hc : CompleteSpace H]
  [meas : MeasurableSpace Γ]
  ρ : Measure Γ
  [finite : IsFiniteMeasure ρ]
  b : Tangent.Motion (ℕ → Ω) Γ I H
  L : (ℕ → Ω) → H →L[ℝ] Operator
  eq : U = (fun z => L z (b.average ρ z))

namespace MotionData
attribute [instance] hn hs hc meas finite
variable (d : MotionData g U)

structure Read (F : (ℕ → Ω) → ℝ) (D : (ℕ → Ω) → Operator →L[ℝ] ℝ) : Prop where
  usable : d.b.Usable ν₀ d.ρ F (fun z => (D z).comp (d.L z))
  integrable : Integrable (fun z => (D z (U z))^2) ν₀
  bound : (∫ z, (D z (U z))^2 ∂ν₀) ≤ Real.exp (crudePrice m*A)

theorem Read.cancel {F : (ℕ → Ω) → ℝ} {D : (ℕ → Ω) → Operator →L[ℝ] ℝ}
    {d : MotionData g U} (h : d.Read F D) :
    Integrable (fun z => D z (U z)) ν₀ ∧ (∫ z, D z (U z) ∂ν₀) = 0 := by
  rw [d.eq]
  exact d.b.admissible h.usable

end MotionData

def sampleFunctional (p : g.Shot y) (w : Input) :=
  p.gradient w (fun _ => ContinuousLinearMap.id ℝ Operator)

theorem annular_of_read {p : g.Shot y} (d : MotionData g U)
    (h : d.Read (p.sample w) (p.sampleFunctional w)) : p.Annular w U := by
  refine ⟨d.H,d.Γ,d.I,d.hn,d.hs,d.hc,d.meas,d.ρ,d.finite,d.b,d.L,d.eq,h.usable,?_,?_⟩
  · have hi := h.integrable
    rw [d.eq] at hi
    exact hi
  · have hb := h.bound
    rw [d.eq] at hb
    exact hb

end Shot
end Gauge
end Critical.Shield.Method.Vary
