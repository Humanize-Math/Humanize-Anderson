import Critical.TangentStartLength

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Start
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovStartControlFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovStartControlTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

structure Trial (P : ProbabilityMeasure Ω) (E : Set Ω) (y : Contact Ω δ)
    (F T : Ω → Op) (C γ ℓ : ℝ) : Prop where
  regular : Regular y C
  small : y.S ≤ 1
  positive : 0 < γ
  mesh : 1 ≤ ℓ
  cutoff : γ * ℓ^2 ≤ 1
  source : Source P E y F C γ ℓ γ
  freeRare : ∀ x, Major P E 512 (fun z => y.S*‖T z (free y x)‖) γ
  actualRare : ∀ x, Major P E 512 (fun z => y.S*‖T z (resolved y x z)‖) γ
  bound : ∀ᵐ z ∂(P:Measure Ω).restrict E, ∀ f : H,
     y.S*‖y.b.V z f‖ ≤ C*(γ*ℓ)*‖f‖ + y.S*‖T z f‖ + y.S*‖F z f‖

def shiftPrice (C : ℝ) := C*(C*C+1+C)
def responsePrice (C : ℝ) := C*C+1+C+C*shiftPrice C

theorem shiftPrice_nn (h : 0 ≤ C) : 0 ≤ shiftPrice C := by unfold shiftPrice;positivity
theorem responsePrice_nn (h : 0 ≤ C) : 0 ≤ responsePrice C := by
  unfold responsePrice shiftPrice
  positivity

namespace Trial
variable (h : Trial P E y F T C γ ℓ)

include h

theorem correction (x : UnitTorus) :
    Major P E 512 (fun z => ‖change y x z‖) (shiftPrice C * (γ*ℓ)) := by
  have hc := zero_le_one.trans h.regular.big
  have hg := h.positive
  have hl := zero_le_one.trans h.mesh
  have hs := y.positive
  have hh := ((Major.fixed (by decide : 0 < 512)
    (by positivity : 0 ≤ C*(γ*ℓ)*C)).add (h.freeRare x)).add (h.source.action x)
  refine (hh.scale hc).mono ?_ ?_
  · calc
      _ ≤ C*(C*(γ*ℓ)*C+γ*ℓ+C*(γ*ℓ)) := by gcongr;exact le_mul_of_one_le_right hg.le h.mesh
      _ = _ := by unfold shiftPrice;ring
  · filter_upwards [h.bound] with z hz
    refine (change_bound y x z).trans (mul_le_mul h.regular.lower ?_
      (mul_nonneg hs.le (norm_nonneg _)) hc)
    exact (hz _).trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left
      (h.regular.free x) (by positivity)) le_rfl) le_rfl)

theorem response (x : UnitTorus) :
    Major P E 128 (fun z => y.S*‖y.b.V z (resolved y x z)‖) (responsePrice C) := by
  have hc := zero_le_one.trans h.regular.big
  have hg := h.positive
  have hl := h.mesh
  have hl' := zero_le_one.trans hl
  have hs := y.positive
  have hm := shiftPrice_nn hc
  have h₁ : γ*ℓ ≤ 1 := (mul_le_mul_of_nonneg_left
    (by nlinarith only [hl] : ℓ ≤ ℓ^2) hg.le).trans h.cutoff
  have h₂ : γ ≤ 1 := (le_mul_of_one_le_right hg.le hl).trans h₁
  have hd := h.source.operator.action (h.correction x)
  have he := ((Major.fixed (by decide : 0 < 512)
    (by positivity : 0 ≤ C*(γ*ℓ)*C)).add (h.actualRare x)).add (h.source.action x)
  refine ((he.lower (by decide : 128 ≤ 512)).add
    (hd.lower (by decide : 128 ≤ 256))).mono ?_ ?_
  · rw [show C*ℓ*(shiftPrice C*(γ*ℓ)) = C*shiftPrice C*(γ*ℓ^2) by ring]
    unfold responsePrice
    exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hc h₁) hc) h₂) (mul_le_of_le_one_right hc h₁))
      (mul_le_of_le_one_right (mul_nonneg hc hm) h.cutoff)
  · filter_upwards [h.bound] with z hz
    refine (hz _).trans ?_
    rw [add_assoc (_+_) (y.S*‖F z (free y x)‖),← mul_add]
    refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left (h.regular.actual x z)
      (by positivity)) le_rfl) (mul_le_mul_of_nonneg_left ?_ hs.le)
    have ht := norm_add_le (F z (free y x)) (F z (change y x z))
    rw [← map_add,change,add_sub_cancel] at ht
    exact ht

end Trial
end Critical.Trajectory.FirstContact.Outer.Start
