import Critical.TransitArcLegModel
import Critical.AnnulusSource

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcLegSourceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem evolve (hv : StronglyMeasurable V) (e : Elliptic V R K) :
    ∃ a : (c.motion.inverse R).Annuli, a.Evolves R (K^2*((β/2)^2*speed m A)) := by
  have hr := inverse_strong e hv
  have hh : ∀ᵐ z ∂ν₀, ‖c.motion.L z‖ ≤ (β/2)^2 * speed m A :=
    .of_forall fun z => (c.input.rate_bound z).trans c.size
  refine ⟨⟨c.charts,_,c.motion.priced c.budget⟩,hr,
    (noise_measured (L:=c.input.rate) c.input.measured_rate hr e.compact).aestronglyMeasurable,
    c.motion.charge_bound R e.upper hh,?_⟩
  filter_upwards [c.rotations] with t ht
  intro b hb
  obtain ⟨k⟩ := ht b hb
  exact ⟨⟨k.slide c.input e⟩,k.cycle c.input e hr⟩

variable {b : Modes.Sample (ℕ → Ω)} {x : Coordinates.Kinetic} {t : ℝ}

theorem screen_evolve (hv : StronglyMeasurable V) (he : V = b.V) (h : Secure b t x K) :
    ∃ a : (c.motion.inverse (reaction b t x)).Annuli,
      a.Evolves (reaction b t x) (K^2*((β/2)^2*speed m A)) :=
  c.evolve hv (he.symm ▸ reaction_model h)

theorem sandwich_symm {T R : Operator} (hT : Symmetric T) (hR : Symmetric R) :
    Symmetric (MotionData.sandwich R T) := by
  intro u v
  change ⟪(-(R*T*R)) u,v⟫_ℂ = ⟪u,(-(R*T*R)) v⟫_ℂ
  simp only [ContinuousLinearMap.neg_apply,ContinuousLinearMap.mul_apply,
    inner_neg_left,inner_neg_right]
  rw [hR _ _,hT _ _,hR _ _]

end Source
end Shot
end Gauge
end Critical.Shield.Method.Vary
