import Critical.TransitFineRestart

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sweepFilterInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot

namespace Slice
variable {Y : Type} [MeasurableSpace Y] {δ τ M E C : ℝ} (a b : Contact Y δ) (z : Y)


theorem sweep_prepare {x y P : ℝ} (q : Plan β) (hc : 0 ≤ C)
    (hy : 0 < y) (hyx : y ≤ x)
    (d : ℕ) (hu : P ≤ (d:ℝ)*(q.setup.M/y)) :
    C + ((P+(2/x+2/y)) * (x/β*C)) ≤ (scaleCost q C * (d+1:ℝ)) * x/y := by
  have hg := q.beta
  have hM := q.setup.nonneg
  have hx := hy.trans_le hyx
  have hd : (1:ℝ) ≤ d+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hr : P+(2/x+2/y) ≤ (d+1:ℝ)*((q.setup.M+4)/y) := by
    refine le_trans (add_le_add (hu.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (by positivity)))
      (add_le_add (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) hy hyx) le_rfl)) ?_
    have h₃ := mul_le_mul_of_nonneg_right hd (show 0 ≤ 4/y by positivity)
    rw [add_div,mul_add]
    rw [←add_div, show (2:ℝ)+2 = 4 by norm_num]
    exact add_le_add le_rfl (by simpa only [one_mul] using h₃)
  unfold scaleCost
  rw [add_mul C,add_mul (C*(d+1:ℝ)),add_div]
  refine add_le_add ?_ ?_
  · rw [le_div_iff₀ hy]
    exact mul_le_mul (le_mul_of_one_le_right hc hd) hyx hy.le (by positivity)
  exact (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ x/β*C)).trans_eq
    (by field_simp; ring)

theorem sweep_form (he : a.b.ref.D = b.b.ref.D)
    {hτ : 0 < τ} {f g : UnitTorusL2}
    (hf : Prefilter hτ (M*a.S/b.S) (E*(M*a.S/b.S)) (returned a b z f))
    (hg : Prefilter hτ (M*a.S/b.S) (E*(M*a.S/b.S)) (returned a b z g))
    (hM : 0 ≤ M) (hE : 0 ≤ E) (he₁ : E ≤ 1) (v : State) (V : UnitTorusOperator) :
    let T := sandwich b z v V
    a.base^2*‖⟪f,sandwich a z v V g⟫_ℂ‖ ≤
      (M*a.S)^2 * (‖smoothCell hτ T‖ + 3*E*‖T‖) := by
  intro T
  have ha := a.positive
  have hs := b.positive
  have hr := congrArg norm (restart a b z he v V V f g)
  rw [sub_self,ContinuousLinearMap.zero_apply,inner_zero_right,sub_zero,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),
    norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at hr
  have hu : b.base^2 ≤ b.S^2 := by
    refine pow_le_pow_left₀ b.base_pos.le ?_ 2
    rw [b.base_eq]
    linarith only [Real.add_one_le_exp (-b.S)]
  let L := M*a.S/b.S
  have hl : 0 ≤ L := by unfold L; positivity
  have hd : E*L*(2*L+E*L) ≤ 3*E*L^2 := by
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_of_le_one_left hl he₁)) (mul_nonneg hE hl)) ?_
    exact le_of_eq (by ring)
  rw [hr]
  refine (mul_le_mul hu ((hf.heated hg T).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hd (norm_nonneg _)))) (norm_nonneg _) (sq_nonneg _)).trans_eq ?_
  unfold L
  field_simp
  ring

end Slice

end Gauge
end Critical.Shield.Method.Vary
