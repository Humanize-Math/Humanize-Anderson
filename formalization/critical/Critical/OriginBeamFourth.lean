import Critical.OriginBeamLift

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamFourthFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamFourthTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => Grid 4


variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual
open Born Shield.Alarm ProbabilityTheory

open Trajectory (centeredRead)
variable {F G Z : Ω → ℂ}

open Mass
variable {w M₀ E κ L : ℝ} {p₀ : Seed.Cover w}

open Shield.Method
variable {j : ℕ} {R V J : ℝ} {x x' : UnitTorus} {T₀ : Ω → Tape j}



variable {S₁ S₂ : Tape j → Op}


open Shield.Method.Vary.Gauge.Shot

theorem first_residual (γ : ℝ) (f : H) (z : Ω) :
    liftOp y z f-wave φ W i y γ f z =
      y.G z (defect (y.a.shortGreen y.s) (y.bare z) (freeNoise φ W i γ z) f) := by
  have hh := (frozen_steps y z).2
  rw [mul_sub,mul_one,← mul_assoc] at hh
  have he := DFunLike.congr_fun hh (freeNoise φ W i γ z f)
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply] at he
  rw [liftOp,ContinuousLinearMap.mul_apply,wave,Born.defect,Born.trial,map_sub,map_add,map_add]
  conv_lhs => rw [← he]
  abel

theorem residual_norm (γ : ℝ) (f : H) (z : Ω) :
    ‖liftOp y z f-wave φ W i y γ f z‖ ≤ δ⁻¹*‖gap φ W i y γ f z‖ := by
  rw [first_residual,gap,norm_smul,Complex.norm_real,Real.norm_of_nonneg y.positive.le]
  exact ((y.G z).le_of_opNorm_le (y.solve z).choose_spec.2 _).trans_eq (by ring)

variable {φ W i y}

theorem Controlled.rest (h : Controlled φ W i y γ c A V J) (f : H) :
    Fourth P (fun z => liftOp y z f-wave φ W i y γ f z)
      ((δ⁻¹)^2*(gapPrice V J*A^2*‖f‖^2)) :=
  (h.defect f).image ((lift_meas y f).sub (wave_meas φ W i y γ f))
    (inv_nonneg.mpr y.pos.le) (residual_norm φ W i y γ f)

def liftPrice (V J δ : ℝ) := 2*(V+(δ⁻¹)^2*gapPrice V J)

theorem Controlled.lift (h : Controlled φ W i y γ c A V J) (f : H) :
    Fourth P (fun z => liftOp y z f) (liftPrice V J δ*A*‖f‖^2) := by
  refine ((h.toFree.first f).combine (h.rest f) (lift_meas y f) (fun z => ?_)).price ?_
  · simpa only [add_sub_cancel] using norm_add_le (wave φ W i y γ f z)
      (liftOp y z f-wave φ W i y γ f z)
  have hv := h.cost
  have he := mul_le_mul_of_nonneg_left (pow_le_of_le_one h.pos h.small (by decide : (2:ℕ) ≠ 0))
    (by unfold gapPrice;positivity : 0 ≤ (δ⁻¹)^2*gapPrice V J*‖f‖^2)
  unfold liftPrice
  linarith only [he]

end Residual
end Critical.Trajectory.FirstContact.Outer

