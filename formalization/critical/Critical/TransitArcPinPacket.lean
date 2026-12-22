import Critical.TransitArcPinCovariance

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcPinPacketInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


namespace MotionData
variable (d : MotionData g U)

namespace Annuli
variable {d} {a : d.Annuli} {v : (ℕ → Ω) → Operator}


theorem Evolves.packet_rule (e : a.Evolves v M) (h : ∀ z, ‖v z‖ ≤ K) (hk : 0 ≤ K)
    (ℓ : Operator →L[ℝ] ℝ) (C : Operator) (r : ℝ) :
    cov ν₀ (fun z => ℓ (v z)-r) (fun z => ℓ (U z*C*v z + v z*C*U z)) +
    cov ν₀ (fun z => ℓ (v z*C*v z)) (fun z => ℓ (U z)) = 0 := by
  have x : Sensor v (fun z => ℓ (v z)-r) (fun _ => ℓ) := by
    refine ⟨fun Q => ℓ Q-r,fun _ => rfl,fun _ =>
      ℓ.contDiff.contDiffAt.sub contDiffAt_const,fun _ => ℓ.hasFDerivAt.sub_const r,?_,?_⟩
    · exact ⟨‖ℓ‖*K + ‖r‖,fun z => (norm_sub_le _ _).trans (add_le_add
        ((ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h z) (norm_nonneg _))) le_rfl)⟩
    refine ⟨‖ℓ‖₊,LipschitzOnWith.of_dist_le_mul ?_⟩
    intro X _ Y _
    rw [dist_eq_norm,sub_sub_sub_cancel_right,← map_sub,dist_eq_norm]
    exact ℓ.le_opNorm _
  simpa only [packet_differential,packet] using e.product_rule x (packet_sensor ℓ C h hk)
    (fun _ => le_rfl) (fun z => packet_bound ℓ C (h z))

end Annuli
end MotionData
end Shot
end Gauge
end Critical.Shield.Method.Vary
