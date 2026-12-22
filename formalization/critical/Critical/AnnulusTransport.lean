import Critical.AnnulusPrice

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularTransportInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Lens.Annular
open LinearFlow.Meter


def speed (m : Method q.setup) (A : ℝ) := Real.exp ((historyExponent m+16)*A)

/-- A common chart must transport the screened inverse. This does not
require norm differentiability of a clipped multiplication operator. -/
def MotionData.Transports (d : MotionData g U) (R : (ℕ → Ω) → Operator) : Prop :=
  ∃ a : (d.inverse R).Annuli, Real.exp (12*A)*speed m A ≤ a.K ∧ a.Evolves R (speed m A)

/-- Actual anisotropic screening for the thermal modes. -/
def Transport (U : (ℕ → Ω) → Operator) : Prop := ∃ d : MotionData g U, d.Transports (c₀).G

/-- Isotropic reference screening for the mass and the damped reading. -/
def FixedTransport (U : (ℕ → Ω) → Operator) : Prop :=
  ∃ d : MotionData g U, d.Transports (c₀).fixedG

variable {p : g.Shot y} {h : g.Room w}

theorem FixedTransport.annular (ht : p.FixedTransport h U) (hA : transportStart β ≤ A)
    (hy : -A ≤ y) : p.Annular w U := by
  obtain ⟨d,a,hk,he⟩ := ht
  exact p.sample_reduced h a he ((mul_le_mul_of_nonneg_right (p.sample_price hA hy)
    (Real.exp_pos _).le).trans hk)

theorem Transport.thermal (ht : p.Transport h U) (hA : transportStart β ≤ A)
    (hy : -A ≤ y) : p.thermalMotion h U := by
  obtain ⟨d,a,hk,he⟩ := ht
  exact p.mode_reduced h a he (Real.exp_pos _).le ((mul_le_mul_of_nonneg_right
    (mode_price hA hy) (Real.exp_pos _).le).trans hk)

theorem FixedTransport.fixed {Z : ℝ} (ht : p.FixedTransport h U)
    (hA : transportStart β ≤ A) (hy : -A ≤ y) (hZ : Z ≤ A) :
    ∃ d : MotionData g U, ∀ {f : Fourier → ℝ}, RealAxis.Controlled Z f →
      d.Read (p.stillObserved (Lens.dampRate Z) f w) (p.stillGradient h (Lens.dampRate Z) f) := by
  obtain ⟨d,a,hk,he⟩ := ht
  refine ⟨d,fun {_} hf => p.still_reduced h a he (Real.exp_pos _) hf ?_⟩
  rw [p.scan_time h]
  exact (mul_le_mul_of_nonneg_right (fixed_price hA hy hZ) (Real.exp_pos _).le).trans hk

end Shot
end Gauge
end Critical.Shield.Method.Vary
