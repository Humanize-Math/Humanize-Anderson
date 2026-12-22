import PaperAlignment.CommonSegmentPair

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSegmentFlowInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem Evolves.segment_pin (e : a.Evolves (reaction b t (segmentAt x m₀ u)) M)
    (h : LinearFlow.Meter.SegmentSafe b t x m₀ K) (hu : u ∈ Icc (0:ℝ) 1) (hs : ∀ᵐ z ∂ν₀, Symmetric (U z)) :
    SegmentPinNull ν₀ b t x m₀ u U := by
  have hh (z) := ((h u hu).solve z).2
  refine segment_pin_null h hu hs ?_ ?_
  · intro k
    exact e.linear hh (Lens.Annular.entry (torusOperatorMode 1 k))
  intro k
  exact e.pair (ℓ:=Lens.Annular.entry (torusOperatorMode 1 k)) (C:=segmentConnector t x m₀ u)
    hh (h u hu).amount.le

theorem Evolves.segment_pin_cov (e : a.Evolves (reaction b t (segmentAt x m₀ u)) M)
    (h : LinearFlow.Meter.SegmentSafe b t x m₀ K) (hu : u ∈ Icc (0:ℝ) 1)
    (hs : ∀ᵐ z ∂ν₀, Symmetric (U z)) :
    cov ν₀ (ordinary b t (segmentAt x m₀ u) 0) (fun z => segmentPinColumn b t x m₀ u U z 0) +
      cov ν₀ (LinearFlow.Meter.segmentEnergy b t x m₀ u 0) (segmentPinEntry t x m₀ u U 0) = 0 := by
  let p := refSum t (segmentAt x m₀ u) 0
  let ℓ := p^2 • Lens.Annular.entry e₀
  let C := segmentConnector t x m₀ u
  let R := reaction b t (segmentAt x m₀ u)
  have he : LinearFlow.Meter.segmentEnergy b t x m₀ u 0 = fun z => ℓ (R z*C*R z) :=
    funext fun z => segment_pin_energy_zero h hu z
  have hh : (fun z => segmentPinColumn b t x m₀ u U z 0) =ᵐ[ν₀]
      (fun z => ℓ (U z*C*R z + R z*C*U z)) :=
    hs.mono fun z hz => segment_pin_column_zero h hu hz
  rw [pin_cov_eq hh,he]
  exact e.packet_rule (fun z => ((h u hu).solve z).2) (h u hu).amount.le ℓ C p

variable {ξ σ : ℝ} {Y : (ℕ → Ω) → Operator}

def Evolves.segment_compensate (e : a.Evolves (reaction b t (segmentAt x m₀ u)) M)
    (h : LinearFlow.Meter.SegmentSafe b t x m₀ K) (hu : u ∈ Icc (0:ℝ) 1)
    (hs : ∀ᵐ z ∂ν₀, Symmetric (U z))
    (hv : SegmentPinVariances ν₀ b t x m₀ u (segmentPinChange b t x m₀ Y u U) (Real.sqrt (N^ξ/N)) σ)
    (hw : ∀ i j, ∃ f : (ℕ → Ω) → ℝ, Integrable f ν₀ ∧ (∫ z, f z ∂ν₀) ≤ N^ξ*σ ∧
      ∀ᵐ z ∂ν₀, SegmentPinMeasured t x m₀ u i j (segmentPinChange b t x m₀ Y u U z) (f z)) :
    SegmentPinMix ν₀ b t x m₀ Y u N ξ σ :=
  ⟨U,e.segment_pin h hu hs,e.segment_pin_cov h hu hs,hv,hw⟩

end Annuli
end MotionData
end Shot
end Gauge
end Critical.Shield.Method.Vary
