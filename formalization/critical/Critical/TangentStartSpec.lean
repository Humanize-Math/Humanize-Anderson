import Critical.OriginTouchMoment
import Critical.TangentStartRare

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Start
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovStartSpecFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovStartSpecTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

def change (y : Contact Ω δ) (x : UnitTorus) (z : Ω) :=
  resolved y x z - free y x

structure Regular (y : Contact Ω δ) (C : ℝ) : Prop where
  big : 1 ≤ C
  input : ∀ x, y.S * ‖Start.input y x‖ ≤ C
  free : ∀ x, ‖Start.free y x‖ ≤ C
  actual : ∀ x z, ‖resolved y x z‖ ≤ C
  lower : 1/δ ≤ C

theorem regular (hd : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (y : Contact Ω δ), y.S ≤ 1 → Regular y C := by
  obtain ⟨A,hA,h⟩ := exists_physicalHeatVector_norm_le_inverse
  let C := 1+16*A+16*A/δ+1/δ
  have hn : 0 ≤ 16*A := by positivity
  have hm : 0 ≤ 16*A/δ := by positivity
  have hk : 0 ≤ 1/δ := by positivity
  have hc : 1 ≤ C := by unfold C;linarith only [hn,hm,hk]
  refine ⟨C,hc,fun a ha => ?_⟩
  have hs := a.positive
  have he (x) : a.S*‖input a x‖ ≤ 16*A := by
    refine (mul_le_mul_of_nonneg_left (h (show 0 < a.S/16 from by positivity)
      (by linarith only [ha]) x) hs.le).trans_eq ?_
    field_simp
    ring
  have hf : 16*A ≤ C := by unfold C;linarith only [hn,hm,hk]
  refine ⟨hc,fun x => (he x).trans hf,fun x => ?_,fun x z => ?_,by unfold C;linarith only [hn,hm,hk]⟩
  · have hb : ‖a.a.shortGreen a.s‖ ≤ a.S := torusFourierMultiplier_norm_le _ _ _
    exact ((a.a.shortGreen _).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans ((he _).trans hf))
  · have hb : ‖a.G z‖ ≤ a.S/δ := (a.solve z).choose_spec.2
    refine ((a.G z).le_opNorm _).trans ((mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans ?_)
    rw [div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right (he _) hd.le).trans (by unfold C;linarith only [hn,hm,hk])

theorem change_bound (y : Contact Ω δ) (x : UnitTorus) (z : Ω) :
    ‖change y x z‖ ≤ (1/δ) * (y.S * ‖y.b.V z (free y x)‖) := by
  have h := (frozen_steps y z).2
  rw [mul_sub,mul_one] at h
  have hh := DFunLike.congr_fun h (input y x)
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply] at hh
  have he : change y x z = y.G z (y.bare z (free y x)) := by
    unfold change resolved free
    exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp hh).trans (add_comm _ _))
  have hb : ‖y.G z‖ ≤ y.S/δ := (y.solve z).choose_spec.2
  rw [he,Contact.bare,ContinuousLinearMap.neg_apply,map_neg,norm_neg]
  exact ((y.G z).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans_eq (by ring))

structure Source (P : ProbabilityMeasure Ω) (E : Set Ω) (y : Contact Ω δ)
    (T : Ω → Op) (C γ ℓ D : ℝ) : Prop where
  action : ∀ x, Major P E 512 (fun z => y.S*‖T z (free y x)‖) (C*(γ*ℓ))
  operator : Major P E 512 (fun z => y.S*‖T z‖) (C*ℓ)
  pairing : ∀ x x', Major P E 128
    (fun z => y.S*‖⟪free y x,T z (free y x')⟫_ℂ‖) (C*D)
  symm : ∀ z f g, ⟪T z f,g⟫_ℂ = ⟪f,T z g⟫_ℂ

theorem Major.action (h : Major P E 512 (fun z => y.S*‖T z‖) A)
    {F : Ω → H} (k : Major P E 512 (fun z => ‖F z‖) B) :
    Major P E 256 (fun z => y.S*‖T z (F z)‖) (A*B) := by
  refine (h.product k (fun _ => norm_nonneg _)).mono le_rfl (.of_forall fun z => ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((T z).le_opNorm _) y.positive.le

end Critical.Trajectory.FirstContact.Outer.Start
