import PaperAlignment.CommonSegmentKernelApply

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSegmentChargesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {b : Modes.Sample (ℕ → Ω)} {x m₀ : Coordinates.Kinetic} {t u : ℝ}
variable {ξ σ : ℝ} {Y : (ℕ → Ω) → Operator}
variable {κ K₀ D₀ : ℝ} {p : Seed.Cover (Real.sqrt t)}

theorem segment_charge_pin (h : LinearFlow.Meter.SegmentSafe b t x m₀ K) (hu : u ∈ Icc (0:ℝ) 1)
    (Y U : (ℕ → Ω) → Operator) :
    segmentPinChange b t x m₀ Y u (MotionData.charge (U:=U) (reaction b t (segmentAt x m₀ u))) =
      LinearFlow.Meter.moved b t x (Y+MotionData.charge (U:=U) (reaction b t x)) (segmentAt x m₀ u) := by
  rw [← charge_moved h.origin (h u hu) U]
  funext z
  simp only [segmentPinChange,LinearFlow.Meter.moved,LinearFlow.Meter.transport,Pi.add_apply,add_mul,mul_add]

theorem segment_charges (hv : StronglyMeasurable V) (he : V = b.V)
    (h : LinearFlow.Meter.SegmentSafe b t x m₀ K) (hu : u ∈ Icc (0:ℝ) 1)
    (ht : t ≤ 1) (hσ : 0 ≤ σ) (hn : 1 ≤ N)
    (hk : 0 < κ) (hw : FlatWindow κ ξ N)
    (hc : 0 ≤ K₀) (hd : 0 < D₀) (hK : K₀ ≤ legLimit ξ N) (hD : D₀ ≤ legLimit ξ N)
    (hr : 0 < t/512)
    (h₁ : CenteredKernel W p hr b (segmentAt x m₀ u) (-(x-m₀)) (Real.sqrt N) K₀ D₀ κ)
    (h₂ : KernelRowData W p hr (LinearFlow.Meter.moved b t x (c.corrected b t x Y) (segmentAt x m₀ u)) (K₀*(t^2*σ)) D₀ κ)
    (h₃ : KernelRowData W p hr (fun z =>
      stripJet flatLeg t (segmentAt x m₀ u) (-(x-m₀))*((refSum t (segmentAt x m₀ u) 0:ℂ) •
        LinearFlow.Meter.moved b t x (c.corrected b t x Y) (segmentAt x m₀ u) z)) (K₀*(‖-(x-m₀)‖*σ)) D₀ κ) :
    Nonempty (SegmentPinMix ν₀ b t x m₀ Y u N ξ σ) := by
  obtain ⟨a,ha⟩ := c.screen_evolve hv he (h u hu)
  have hz : ∀ᵐ z ∂ν₀,
      Symmetric (MotionData.charge (U:=c.response) (reaction b t (segmentAt x m₀ u)) z) := by
    have hh : ∀ z, Symmetric (V z) := by
      rw [he]
      exact b.symm
    filter_upwards [c.response_symm hh] with z h'
    exact sandwich_symm h' ((h u hu).symmetric z)
  refine ⟨ha.segment_kernels h hu ht hσ hn hz hk hw hc hd hK hD hr h₁ ?_ ?_⟩
  · rw [segment_charge_pin h hu]
    exact h₂
  simp_rw [segment_charge_pin h hu]
  exact h₃

end Source

variable {b : Modes.Sample (ℕ → Ω)} {x m₀ L₀ : Coordinates.Kinetic} {t u : ℝ}
variable {ξ σ : ℝ} {Y : (ℕ → Ω) → Operator}

structure SegmentKernelTests (g : Gauge W φ m B A) (b : Modes.Sample (ℕ → Ω)) (t : ℝ)
    (x m₀ L : Coordinates.Kinetic) (Y : (ℕ → Ω) → Operator) (N ξ σ : ℝ) where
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
  plain : ∀ u ∈ Ioo (0:ℝ) 1, CenteredKernel W p ht b (segmentAt x m₀ u) (-(x-m₀)) (Real.sqrt N) K D κ
  response : ∀ u ∈ Ioo (0:ℝ) 1, KernelRowData W p ht
    (LinearFlow.Meter.moved b t x (c.corrected b t x Y) (segmentAt x m₀ u)) (K*(t^2*σ)) D κ
  mixed : ∀ u ∈ Ioo (0:ℝ) 1, KernelRowData W p ht (fun z =>
    stripJet flatLeg t (segmentAt x m₀ u) (-(x-m₀))*((refSum t (segmentAt x m₀ u) 0:ℂ) •
      LinearFlow.Meter.moved b t x (c.corrected b t x Y) (segmentAt x m₀ u) z))
      (K*(‖-(x-m₀)‖*σ)) D κ

variable (k : SegmentKernelTests g b t x m₀ L₀ Y N ξ σ)
include k

theorem SegmentKernelTests.charges (hv : StronglyMeasurable b.V)
    (h : LinearFlow.Meter.SegmentSafe b t x m₀ K) (hu : u ∈ Ioo (0:ℝ) 1)
    (ht : t ≤ 1) (hσ : 0 ≤ σ) (hn : 1 ≤ N) :
    Nonempty (SegmentPinMix ν₀ b t x m₀ Y u N ξ σ) :=
  k.c.segment_charges hv rfl h (Ioo_subset_Icc_self hu) ht hσ hn k.decay k.window
    k.nonneg k.width k.size k.range k.ht (k.plain u hu) (k.response u hu) (k.mixed u hu)

theorem SegmentKernelTests.terminal (h : LinearFlow.Meter.SegmentSafe b t x m₀ K) (ht : t ≤ 1) (hn : 0 < N) :
    EndLegs (Seed.product P) b t x L₀ N (Real.sqrt (N^ξ)) :=
  k.initial.terminal h.origin.positive ht h.origin.small k.decay k.nonneg hn
    (k.window.1.price k.nonneg k.width k.size k.range)

#print axioms SegmentKernelTests.charges

end Shot
end Gauge
end Critical.Shield.Method.Vary
