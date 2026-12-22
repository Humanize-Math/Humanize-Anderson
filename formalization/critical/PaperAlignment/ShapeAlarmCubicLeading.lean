import Critical.TangentThirdCombo
import PaperAlignment.ShapeChordSlots

/-! Two ordinary switched observations share the background field and
white noise. Their signed difference gains two powers of the ratio of
the microscopic radius to the radius of the first observation. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Start
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance instShapeAlarmCubicLeadingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance instShapeAlarmCubicLeadingTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


variable (φ ψ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
  {v a b d t p c γ : ℝ}

open Ward Shield.RollingNoise.Six
open scoped NNReal ENNReal
local notation "ν" => (volume : Measure UnitTorus)


open Tangent.Cubic (avg)
local notation "e" => torusOperatorMode 1
variable {W} {Z U V : Ω → ℂ}

variable {s : ℝ} {a₁ a₂ : I → ℝ} {F G : Ω → Op} {j k : I}
local notation "τ₃" => Tangent.Cubic.triple

variable (W)

theorem shape_tones (hg : 0 < γ) (hs : 0 < s) :
    Tones W (shapeSource φ ψ W i γ) (fun k => shapeCost φ ψ * γ*(i.ε^2/s)*weight s k) := by
  intro j k
  have he : note (shapeSource φ ψ W i γ) j k = note (shapeSource φ ψ W i γ) 0 (k-j) := by
    funext z
    simp only [note,shapeSource,freeNoise,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply,inner_sub_right,inner_smul_right,ξ_entry,
      zero_sub,neg_sub]
  rw [he]
  have hw : weight s 0 = 1 := by simp [weight,frequency,periodicFrequency,gridPoint]
  obtain ⟨a,ha,hf⟩ := (shape_slots φ ψ W i hg hs).pair 0 (k-j)
  rw [sub_zero] at hf
  rw [hw,mul_one] at ha
  exact ⟨a,ha,hf⟩

theorem shape_fourth (γ : ℝ) : FourthOp P (shapeSource φ ψ W i γ) :=
  (free_fourth ψ W i γ).sub (free_fourth φ W i γ)

variable {δ : ℝ} (y : Contact Ω δ) (ρ : UnitTorusMollifier)

theorem leading_shape (hg : 0 < γ) (he : i.ε^2/y.S ≤ 4/t^2) :
    Tangent.Cubic.Price y.S (96*shapeCost φ ψ*(γ^4/t^2))
       (WickLeading P (y.a.shortGreen y.s) (freeNoise ρ W i γ) (shapeSource φ ψ W i γ)) := by
  have hd := shapeCost_nn φ ψ
  have hh := leading_bound (short_symbol y) hg
    (show 0 ≤ shapeCost φ ψ * γ*(i.ε^2/y.S) from
      mul_nonneg (by positivity) (div_nonneg (sq_nonneg _) y.positive.le))
    (free_tones ρ W i hg) (shape_tones φ ψ W i hg y.positive) (free_fourth ρ W i γ)
    (shape_fourth φ ψ W i γ)
  refine hh.weaken ?_
  have h := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 24*γ^3*(shapeCost φ ψ*γ))
  rw [← mul_assoc (24*γ^3)]
  exact h.trans_eq (by ring)
end Critical.Trajectory.FirstContact.Outer.Start

namespace Critical.Trajectory.FirstContact.Outer.Residual.ThirdLocal
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open Start Modulation
open Tangent.Cubic (Price)
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ ρ : UnitTorusMollifier} {i : Cutoff} {δ γ t A : ℝ} {y : Contact Ω δ}

def angularSwitch (y : Contact Ω δ) (φ ψ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (i : Cutoff) (γ : ℝ) :=
  switched y ψ W i γ - switched y φ W i γ

theorem angular_price
    (h₁ : Contribution P y (freeNoise ρ W i γ) (freeNoise ψ W i γ) (switched y ψ W i γ) A)
    (h₂ : Contribution P y (freeNoise ρ W i γ) (freeNoise φ W i γ) (switched y φ W i γ) A)
    (hg : 0 < γ) (he : i.ε^2/y.S ≤ 4/t^2) :
    Price y.S (A+A+96*shapeCost φ ψ*(γ^4/t^2))
      (assembled P y.field (note (angularSwitch y φ ψ W i γ))) := by
  have hh := h₁.combo h₂ 1 1
  simp only [one_smul,abs_one,one_mul] at hh
  have hl : shapeSource φ ψ W i γ = freeNoise ψ W i γ - freeNoise φ W i γ := rfl
  rw [← hl] at hh
  have h := hh.add (leading_shape φ ψ W i y ρ hg he)
  rwa [deviation,sub_add_cancel] at h

end Critical.Trajectory.FirstContact.Outer.Residual.ThirdLocal
end
