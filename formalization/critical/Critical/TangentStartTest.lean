import Critical.TangentStartEntry

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Start
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovStartTestFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovStartTestTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

theorem Test.add (h : Test P E y T C) (k : Test P E y F A) :
    Test P E y (T+F) (C+A) := by
  intro x x'
  refine ((h x x').add (k x x')).mono le_rfl (.of_forall fun z => ?_)
  rw [Pi.add_apply,ContinuousLinearMap.add_apply,inner_add_right,← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) y.positive.le

theorem Test.congr (h : Test P E y T C)
    (he : ∀ᵐ z ∂(μ).restrict E, F z = T z ∨ F z = -T z) : Test P E y F C := by
  intro x x'
  refine (h x x').mono le_rfl ?_
  filter_upwards [he] with z hz
  rcases hz with hh | hh
  · rw [hh]
  · rw [hh,ContinuousLinearMap.neg_apply,inner_neg_right,norm_neg]

theorem Test.zero : Test P E y 0 0 := by
  intro x x'
  refine (Major.fixed (by decide : 0 < 128) (le_refl (0:ℝ))).mono le_rfl
    (.of_forall fun z => ?_)
  simp

theorem Regular.scalar (h : Regular y C) :
    Test P E y (fun _ => ((y.S:ℂ)⁻¹ • (1:Op))) (C*C) := by
  intro x x'
  have hc := zero_le_one.trans h.big
  have hs := y.positive
  refine (Major.fixed (by decide : 0 < 128) (by positivity : 0 ≤ C*C)).mono le_rfl
    (.of_forall fun z => ?_)
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,inner_smul_right,
    norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hs.le,← mul_assoc,
    mul_inv_cancel₀ hs.ne',one_mul]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul (h.actual _ _) (h.actual _ _)
    (norm_nonneg _) hc)

theorem Regular.test (h : Regular y C)
    (he : ∀ x, Major P E 128 (fun z => y.S*‖T z (resolved y x z)‖) A) :
    Test P E y T (C*A) := by
  intro x x'
  have hc := zero_le_one.trans h.big
  refine ((he x').scale hc).mono le_rfl (.of_forall fun z => ?_)
  refine (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) y.positive.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_right (h.actual _ _) (mul_nonneg y.positive.le (norm_nonneg _))

theorem Paired.congr (h : Paired P E y T A)
    (he : ∀ᵐ z ∂(μ).restrict E, F z = T z) : Paired P E y F A := by
  intro x x'
  exact (h x x').mono le_rfl (he.mono fun z hz => by rw [entry,entry,hz])
end Critical.Trajectory.FirstContact.Outer.Start
