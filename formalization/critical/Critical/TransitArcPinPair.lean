import Critical.TransitArcPinPoly

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcPinZeroInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable (ℓ : Operator →L[ℝ] ℝ) (C : Operator)

theorem packet_distance {X Y : Operator} (hx : ‖X‖ ≤ K) (hy : ‖Y‖ ≤ K) :
    ‖packet ℓ C X - packet ℓ C Y‖ ≤ ‖ℓ‖*(2*(K*‖C‖))*‖X-Y‖ := by
  have hk := (norm_nonneg _).trans hx
  have h₁ : ‖(X-Y)*C*X‖ ≤ ‖X-Y‖*‖C‖*K := (norm_mul_le _ _).trans
    (mul_le_mul (norm_mul_le _ _) hx (norm_nonneg _) (by positivity))
  have h₂ : ‖Y*C*(X-Y)‖ ≤ K*‖C‖*‖X-Y‖ := (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right hy (norm_nonneg _))) (norm_nonneg _))
  rw [packet,packet,← map_sub,show X*C*X-Y*C*Y=(X-Y)*C*X+Y*C*(X-Y) by
    rw [sub_mul,sub_mul,mul_sub];abel]
  refine (ℓ.le_opNorm _).trans ?_
  rw [mul_assoc ‖ℓ‖]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    ((add_le_add h₁ h₂).trans_eq (by ring))) (norm_nonneg _)

def packet_sensor (h : ∀ z, ‖v z‖ ≤ K) (hk : 0 ≤ K) :
    Sensor v (fun z => packet ℓ C (v z)) (fun z => fderiv ℝ (packet ℓ C) (v z)) := by
  let L := ‖ℓ‖*(2*(K*‖C‖))
  have hl : 0 ≤ L := by unfold L; positivity
  have hf := packet_smooth ℓ C
  refine ⟨packet ℓ C,fun _ => rfl,fun _ => hf.contDiffAt,
    fun z => (hf.differentiable le_rfl _).hasFDerivAt,?_,?_⟩
  · exact ⟨_, fun z => (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (packet_le C (h z) (h z)) (norm_nonneg _))⟩
  refine ⟨⟨L,hl⟩,LipschitzOnWith.of_dist_le_mul ?_⟩
  rintro _ ⟨z,rfl⟩ _ ⟨z',rfl⟩
  rw [dist_eq_norm,dist_eq_norm]
  exact packet_distance ℓ C (h z) (h z')

theorem packet_bound {X : Operator} (hx : ‖X‖ ≤ K) :
    ‖fderiv ℝ (packet ℓ C) X‖ ≤ ‖ℓ‖*(2*(K*‖C‖)) := by
  have hk := (norm_nonneg _).trans hx
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro Y
  rw [packet_differential]
  exact (ℓ.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (packet_sides C hx Y)
    (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)

theorem Evolves.pair (e : a.Evolves v M) (h : ∀ z, ‖v z‖ ≤ K) (hk : 0 ≤ K) :
    Integrable (fun z => ℓ (U z*C*v z + v z*C*U z)) ν₀ ∧
    (∫ z, ℓ (U z*C*v z + v z*C*U z) ∂ν₀) = 0 := by
  simpa only [packet_differential] using
    e.cancel (packet_sensor ℓ C h hk) (fun z => packet_bound ℓ C (h z))

end Annuli
end MotionData
end Shot
end Gauge
end Critical.Shield.Method.Vary
