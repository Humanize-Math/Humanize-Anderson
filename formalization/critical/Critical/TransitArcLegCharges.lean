import Critical.TransitArcLegSymmetric
import Critical.TransitArcLegCharge

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcLegChargesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {L R A M y : ℝ} {w : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)


namespace Shot

variable {g : Gauge W φ m B A} {U : (ℕ → Ω) → Operator}



open Lens.Annular LinearFlow.Meter Tangent.Cylindrical

namespace Source

variable {V R : (ℕ → Ω) → Operator} (c : Source g V)


variable {b : Modes.Sample (ℕ → Ω)} {x : Coordinates.Kinetic} {t u : ℝ}
variable {ξ σ : ℝ} {Y : (ℕ → Ω) → Operator}
variable {κ K₀ D₀ : ℝ} {p : Seed.Cover (Real.sqrt t)}

def corrected (b : Modes.Sample (ℕ → Ω)) (t : ℝ) (x : Coordinates.Kinetic)
    (Y : (ℕ → Ω) → Operator) :=
  Y + MotionData.charge (U:=c.response) (reaction b t x)

theorem charges (hv : StronglyMeasurable V) (he : V = b.V)
    (h : LinearFlow.Meter.Safe b t x K) (hu : u ∈ Icc (0:ℝ) 1)
    (ht : t ≤ 1) (hσ : 0 ≤ σ) (hn : 1 ≤ N)
    (hk : 0 < κ) (hw : FlatWindow κ ξ N)
    (hc : 0 ≤ K₀) (hd : 0 < D₀) (hK : K₀ ≤ legLimit ξ N) (hD : D₀ ≤ legLimit ξ N)
    (hr : 0 < t/512)
    (h₁ : CenteredKernel W p hr b (line x u) (-x) (Real.sqrt N) K₀ D₀ κ)
    (h₂ : KernelRowData W p hr (LinearFlow.Meter.moved b t x (c.corrected b t x Y) (line x u)) (K₀*(t^2*σ)) D₀ κ)
    (h₃ : KernelRowData W p hr (fun z =>
      stripJet flatLeg t (line x u) (-x)*((refSum t (line x u) 0:ℂ) •
        LinearFlow.Meter.moved b t x (c.corrected b t x Y) (line x u) z)) (K₀*(‖-x‖*σ)) D₀ κ) :
    Nonempty (PinMix ν₀ b t x Y u N ξ σ) := by
  obtain ⟨a,ha⟩ := c.screen_evolve hv he (h u hu)
  have hz : ∀ᵐ z ∂ν₀,
      Symmetric (MotionData.charge (U:=c.response) (reaction b t (line x u)) z) := by
    have hh : ∀ z, Symmetric (V z) := by
      rw [he]
      exact b.symm
    filter_upwards [c.response_symm hh] with z h'
    exact sandwich_symm h' ((h u hu).symmetric z)
  refine ⟨ha.kernels h hu ht hσ hn hz hk hw hc hd hK hD hr h₁ ?_ ?_⟩
  · rw [charge_pin h hu]
    exact h₂
  simp_rw [charge_pin h hu]
  exact h₃

end Source
end Shot
end Gauge
end Critical.Shield.Method.Vary
