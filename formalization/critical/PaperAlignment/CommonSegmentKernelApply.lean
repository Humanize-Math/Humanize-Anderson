import PaperAlignment.CommonSegmentKernel
import PaperAlignment.CommonSegmentFlow


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSegmentKernelApplyInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


namespace MotionData
variable (d : MotionData g U)

namespace Annuli
variable {d} {a : d.Annuli} {v : (ℕ → Ω) → Operator}


open LinearFlow.Meter
variable {b : Modes.Sample (ℕ → Ω)} {x m₀ : Coordinates.Kinetic} {t u : ℝ}



variable {ξ σ : ℝ} {Y : (ℕ → Ω) → Operator}

open RealAxis
variable {V₀ J₀ : Operator} {κ C Z : ℝ} {a₀ : HeatSymbol} {p : Seed.Cover (Real.sqrt t)}


variable {K₀ D₀ κ₀ : ℝ}



def Evolves.segment_kernels (e : a.Evolves (reaction b t (segmentAt x m₀ u)) M)
    (h : LinearFlow.Meter.SegmentSafe b t x m₀ K) (hu : u ∈ Icc (0:ℝ) 1)
    (ht : t ≤ 1) (hσ : 0 ≤ σ) (hn : 1 ≤ N) (hs : ∀ᵐ z ∂ν₀, Symmetric (U z))
    (hk : 0 < κ) (hw : FlatWindow κ ξ N)
    (hc : 0 ≤ K₀) (hd : 0 < D₀) (hK : K₀ ≤ legLimit ξ N) (hD : D₀ ≤ legLimit ξ N)
    (hr : 0 < t/512)
    (h₁ : CenteredKernel W p hr b (segmentAt x m₀ u) (-(x-m₀)) (Real.sqrt N) K₀ D₀ κ)
    (h₂ : KernelRowData W p hr (segmentPinChange b t x m₀ Y u U) (K₀*(t^2*σ)) D₀ κ)
    (h₃ : KernelRowData W p hr (fun z =>
      stripJet flatLeg t (segmentAt x m₀ u) (-(x-m₀))*((refSum t (segmentAt x m₀ u) 0:ℂ) • segmentPinChange b t x m₀ Y u U z))
      (K₀*(‖-(x-m₀)‖*σ)) D₀ κ) :
    SegmentPinMix ν₀ b t x m₀ Y u N ξ σ := by
  have hn' := zero_lt_one.trans_le hn
  have ht' := h.origin.positive
  have ha := segment_norm h.origin.small h.endPoint.small hu
  obtain ⟨hl,hm⟩ := h₁.fields ht' ht ha hk hd hc (Real.sqrt_pos.mpr hn')
  have hQ := motion_rows ht' ha hr hc hσ h₂ h₃
  obtain ⟨hp,hq⟩ := hQ.fields ht' ht hk hd hc hσ
  rw [norm_neg] at hm hq
  have hv := segment_noise_legs (a := x) (m := m₀) (s := u) ht' hd hl hm hp hq
  have hh := hv.moments (hw.1.price hc hd hK hD) ht' ht h.origin.small h.endPoint.small hu
    (Real.sqrt_nonneg _) (Real.one_le_sqrt.mpr hn) hσ
  rw [← Real.sqrt_div (by positivity)] at hh
  exact e.segment_compensate h hu hs (hh.variances (Real.sqrt_pos.mpr ht')
    (Real.sqrt_le_one.mpr ht) (Real.sqrt_nonneg _) hσ) (segment_kernel_pin ht' ht h.origin.small h.endPoint.small hu hr hk hσ hc hK hw h₂ h₃)

end Annuli
end MotionData
end Shot
end Gauge
end Critical.Shield.Method.Vary
