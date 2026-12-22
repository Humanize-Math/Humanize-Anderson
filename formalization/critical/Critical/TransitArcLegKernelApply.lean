import Critical.TransitArcLegApply
import Critical.TransitArcLegCentered
import Critical.TransitArcLegKernelPin

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcLegKernelApplyInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {b : Modes.Sample (ℕ → Ω)} {x : Coordinates.Kinetic} {t u : ℝ}



variable {ξ σ : ℝ} {Y : (ℕ → Ω) → Operator}

open RealAxis
variable {V₀ J₀ : Operator} {κ C Z : ℝ} {a₀ : HeatSymbol} {p : Seed.Cover (Real.sqrt t)}


variable {K₀ D₀ κ₀ : ℝ}



def Evolves.kernels (e : a.Evolves (reaction b t (line x u)) M)
    (h : LinearFlow.Meter.Safe b t x K) (hu : u ∈ Icc (0:ℝ) 1)
    (ht : t ≤ 1) (hσ : 0 ≤ σ) (hn : 1 ≤ N) (hs : ∀ᵐ z ∂ν₀, Symmetric (U z))
    (hk : 0 < κ) (hw : FlatWindow κ ξ N)
    (hc : 0 ≤ K₀) (hd : 0 < D₀) (hK : K₀ ≤ legLimit ξ N) (hD : D₀ ≤ legLimit ξ N)
    (hr : 0 < t/512)
    (h₁ : CenteredKernel W p hr b (line x u) (-x) (Real.sqrt N) K₀ D₀ κ)
    (h₂ : KernelRowData W p hr (pinChange b t x Y u U) (K₀*(t^2*σ)) D₀ κ)
    (h₃ : KernelRowData W p hr (fun z =>
      stripJet flatLeg t (line x u) (-x)*((refSum t (line x u) 0:ℂ) • pinChange b t x Y u U z))
      (K₀*(‖-x‖*σ)) D₀ κ) :
    PinMix ν₀ b t x Y u N ξ σ := by
  have hn' := zero_lt_one.trans_le hn
  have ht' := h.origin.positive
  have ha := line_norm h.origin.small hu
  obtain ⟨hl,hm⟩ := h₁.fields ht' ht ha hk hd hc (Real.sqrt_pos.mpr hn')
  have hQ := motion_rows ht' ha hr hc hσ h₂ h₃
  obtain ⟨hp,hq⟩ := hQ.fields ht' ht hk hd hc hσ
  rw [norm_neg] at hm hq
  have hv := noise_legs ht' hd hl hm hp hq
  have hh := hv.moments (hw.1.price hc hd hK hD) ht' ht h.origin.small hu
    (Real.sqrt_nonneg _) (Real.one_le_sqrt.mpr hn) hσ
  rw [← Real.sqrt_div (by positivity)] at hh
  exact e.compensate h hu hs (hh.variances (Real.sqrt_pos.mpr ht')
    (Real.sqrt_le_one.mpr ht) (Real.sqrt_nonneg _) hσ) (kernel_pin ht' ht h.origin.small hu hr hk hσ hc hK hw h₂ h₃)

end Annuli
end MotionData
end Shot
end Gauge
end Critical.Shield.Method.Vary
