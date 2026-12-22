import Critical.TransitArcPinCancel

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcPinPolyInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def packet (X : Operator) := ℓ (X*C*X)

theorem packet_smooth : ContDiff ℝ 1 (packet ℓ C) := by
  unfold packet
  exact ℓ.contDiff.comp ((contDiff_id.mul contDiff_const).mul contDiff_id)

theorem packet_differential (X Y : Operator) :
    fderiv ℝ (packet ℓ C) X Y = ℓ (Y*C*X+X*C*Y) := by
  let f := fun t : ℝ => X+t • Y
  have hf : HasDerivAt f Y 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const Y).const_add X)
  have he : f 0 = X := by simp [f]
  have hg := ((packet_smooth ℓ C).differentiable (by norm_num) (f 0)).hasFDerivAt
  have hh := hg.comp_hasDerivAt (0:ℝ) hf
  have hc := (hf.mul_const C).mul hf
  have hd := ℓ.hasFDerivAt.comp_hasDerivAt (0:ℝ) hc
  rw [← he]
  exact hh.unique hd

theorem packet_le {X Y : Operator} (hx : ‖X‖ ≤ K) (hy : ‖Y‖ ≤ K) :
    ‖Y*C*X‖ ≤ K*‖C‖*K := by
  have hk := (norm_nonneg _).trans hx
  exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right hy (norm_nonneg _))) hx (norm_nonneg _) (by positivity))

theorem packet_sides {X : Operator} (hx : ‖X‖ ≤ K) (Y : Operator) :
    ‖Y*C*X+X*C*Y‖ ≤ 2*(K*‖C‖)*‖Y‖ := by
  have hk := (norm_nonneg _).trans hx
  have h₁ : ‖Y*C*X‖ ≤ ‖Y‖*‖C‖*K := (norm_mul_le _ _).trans
    (mul_le_mul (norm_mul_le _ _) hx (norm_nonneg _) (by positivity))
  have h₂ : ‖X*C*Y‖ ≤ K*‖C‖*‖Y‖ := (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right hx (norm_nonneg _))) (norm_nonneg _))
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end Annuli
end MotionData
end Shot
end Gauge
end Critical.Shield.Method.Vary
