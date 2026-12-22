import Critical.TransitArcLegCharges

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcLegTestsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {b : Modes.Sample (ℕ → Ω)} {x L₀ : Coordinates.Kinetic} {t u : ℝ}
variable {ξ σ : ℝ} {Y : (ℕ → Ω) → Operator}

structure KernelTests (g : Gauge W φ m B A) (b : Modes.Sample (ℕ → Ω)) (t : ℝ)
    (x L : Coordinates.Kinetic) (Y : (ℕ → Ω) → Operator) (N ξ σ : ℝ) where
  κ : ℝ
  decay : 0 < κ
  window : FlatWindow κ ξ N
  K : ℝ
  D : ℝ
  nonneg : 0 ≤ K
  width : 0 < D
  size : K ≤ legLimit ξ N
  range : D ≤ legLimit ξ N
  p : Seed.Cover (Real.sqrt t)
  ht : 0 < t/512
  c : Source g b.V
  initial : CenteredKernel W p ht b x L (Real.sqrt N) K D κ
  plain : ∀ u ∈ Ioo (0:ℝ) 1, CenteredKernel W p ht b (line x u) (-x) (Real.sqrt N) K D κ
  response : ∀ u ∈ Ioo (0:ℝ) 1, KernelRowData W p ht
    (LinearFlow.Meter.moved b t x (c.corrected b t x Y) (line x u)) (K*(t^2*σ)) D κ
  mixed : ∀ u ∈ Ioo (0:ℝ) 1, KernelRowData W p ht (fun z =>
    stripJet flatLeg t (line x u) (-x)*((refSum t (line x u) 0:ℂ) •
      LinearFlow.Meter.moved b t x (c.corrected b t x Y) (line x u) z))
      (K*(‖-x‖*σ)) D κ

variable (k : KernelTests g b t x L₀ Y N ξ σ)
include k

theorem KernelTests.charges (hv : StronglyMeasurable b.V)
    (h : LinearFlow.Meter.Safe b t x K) (hu : u ∈ Ioo (0:ℝ) 1)
    (ht : t ≤ 1) (hσ : 0 ≤ σ) (hn : 1 ≤ N) :
    Nonempty (PinMix ν₀ b t x Y u N ξ σ) :=
  k.c.charges hv rfl h (Ioo_subset_Icc_self hu) ht hσ hn k.decay k.window
    k.nonneg k.width k.size k.range k.ht (k.plain u hu) (k.response u hu) (k.mixed u hu)

theorem KernelTests.terminal (h : LinearFlow.Meter.Safe b t x K) (ht : t ≤ 1) (hn : 0 < N) :
    EndLegs (Seed.product P) b t x L₀ N (Real.sqrt (N^ξ)) :=
  k.initial.terminal h.origin.positive ht h.origin.small k.decay k.nonneg hn
    (k.window.1.price k.nonneg k.width k.size k.range)

end Shot
end Gauge
end Critical.Shield.Method.Vary
