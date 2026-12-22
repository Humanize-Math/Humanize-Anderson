import Critical.TangentStartControl

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Start
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovStartPairFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovStartPairTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
  {v a b d t p c γ : ℝ}

open Ward Shield.RollingNoise.Six
open scoped NNReal ENNReal
local notation "ν" => (volume : Measure UnitTorus)






variable {E : Set Ω} {δ : ℝ} {y : Contact Ω δ} {T : Ω → Op}
  {α ℓ : ℝ}
open Shield.Alarm Residual.Touch


open Modulation


variable {F : Ω → Op} {x x' : UnitTorus}

variable {G : Ω → Op}

theorem point_pair (k : Source P E y G B γ ℓ D) (x x' : UnitTorus) (z : Ω) :
    y.S*‖⟪resolved y x z,G z (resolved y x' z)⟫_ℂ‖ ≤
    y.S*‖⟪free y x,G z (free y x')⟫_ℂ‖ +
      y.S*‖G z (free y x')‖*‖change y x z‖ +
      y.S*‖G z (free y x)‖*‖change y x' z‖ +
      y.S*‖G z (change y x' z)‖*‖change y x z‖ := by
  rw [mul_assoc y.S _ ‖change y x z‖,mul_assoc y.S _ ‖change y x' z‖,
    mul_assoc y.S _ ‖change y x z‖,← mul_add,← mul_add,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ y.positive.le
  have he (u) : resolved y u z = free y u + change y u z := by
    rw [change,add_sub_cancel]
  rw [he x,he x',map_add,inner_add_right,inner_add_left,inner_add_left,← add_assoc,
    ← k.symm z (free y x) (change y x' z)]
  refine (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add le_rfl ?_))
      (norm_inner_le_norm _ _))) ?_)
  · rw [mul_comm];exact norm_inner_le_norm _ _
  · rw [mul_comm];exact norm_inner_le_norm _ _

def pairPrice (C B : ℝ) :=
  B*(1+2*shiftPrice C+(shiftPrice C)^2)

theorem Trial.pair (h : Trial P E y F T C γ ℓ) (k : Source P E y G B γ ℓ D)
    (hb : 0 ≤ B) (hd : γ^2*ℓ^3 ≤ D) (x x' : UnitTorus) :
    Major P E 128 (fun z => y.S*‖⟪resolved y x z,G z (resolved y x' z)⟫_ℂ‖)
      (pairPrice C B*D) := by
  have hc := zero_le_one.trans h.regular.big
  have hm := shiftPrice_nn hc
  have hl := h.mesh
  have cross (u v) := ((k.action u).product (n := 256) (h.correction v)
    (fun _ => norm_nonneg _)).lower (by decide : 128 ≤ 256)
  have last := (k.operator.action (h.correction x')).product (n := 128)
    ((h.correction x).lower (by decide : 256 ≤ 512)) (fun _ => norm_nonneg _)
  refine ((((k.pairing x x').add (cross x' x)).add (cross x x')).add last).mono ?_
    (.of_forall fun z => point_pair k x x' z)
  have hj : γ^2*ℓ^2 ≤ D :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide : 2 ≤ 3)) (sq_nonneg γ)).trans hd
  calc
    _ = B*D + B*shiftPrice C*(γ^2*ℓ^2) + B*shiftPrice C*(γ^2*ℓ^2) +
      B*(shiftPrice C)^2*(γ^2*ℓ^3) := by ring
    _ ≤ B*D + B*shiftPrice C*D + B*shiftPrice C*D + B*(shiftPrice C)^2*D := by gcongr
    _ = _ := by unfold pairPrice;ring
end Critical.Trajectory.FirstContact.Outer.Start
