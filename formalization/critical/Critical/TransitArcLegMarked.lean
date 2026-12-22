import Critical.TransitArcLegCharged
import Critical.TransitArcLegMove

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcLegMarkedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Lens.Annular LinearFlow.Meter Shield.Alarm.OffBall


namespace Shot.Source
variable {V R : (ℕ → Ω) → Operator} (c : Shot.Source s V)


namespace Readouts

variable {c} (e : Readouts c)
variable {b : Modes.Sample (ℕ → Ω)} {x a : Coordinates.Kinetic} {t : ℝ}
  {Y : (ℕ → Ω) → Operator}

theorem actual_reader (e : Readouts c) (hm : StronglyMeasurable (c.b.average c.ρ))
    (r : KernelReader W R) (hc : ∀ z, IsCompactOperator (R z)) (hk : ∀ z, ‖R z‖ ≤ K) :
    Nonempty (KernelReader W (MotionData.charge (U:=c.response) R)) := by
  obtain ⟨q₁⟩ := e.correction_reader r hc hk
  have hh := noise_measured (L:=c.input.rate) c.input.measured_rate r.strong hc
  refine ⟨⟨q₁.T,q₁.read,?_,?_,q₁.integrable.congr (e.correction_eq R)⟩⟩
  · filter_upwards [q₁.law,e.correction_eq R] with z h₁ h₂
    exact h₁.trans h₂
  exact (continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable (hh.prodMk hm)

theorem marked_reader (e : Readouts c) (hm : StronglyMeasurable (c.b.average c.ρ))
    (q₀ : KernelReader W Y) (r₀ : KernelReader W (reaction b t x)) (h : Secure b t x K)
    (r₁ : KernelReader W (reaction b t a)) (ha : Secure b t a M) :
    Nonempty (KernelReader W (LinearFlow.Meter.moved b t x (c.corrected b t x Y) a)) := by
  obtain ⟨r⟩ := e.actual_reader hm r₀ h.compact (fun z => (h.solve z).2)
  exact ⟨(q₀.sum r).move r₁ ha x⟩

end Readouts
end Shot.Source
end Gauge
end Critical.Shield.Method.Vary
