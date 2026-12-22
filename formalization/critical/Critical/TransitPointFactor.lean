import Critical.TransitPointMask

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitPointFactorInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace Gauge.Shot
variable {Y : Type} [MeasurableSpace Y] {δ : ℝ}
  (a b : Contact Y δ) (z : Y)


/-- Bounds for the pair of endpoints after undoing the short heat. X is
an envelope for constants and for the number of faces. -/
structure Tariff (a b : Contact Y δ) (M E C X : ℝ) : Prop where
  lower : 8 ≤ X
  ordered : b.S ≤ a.S
  top : a.S ≤ 1
  price : M*b.S ≤ X
  count : 0 ≤ M
  rem : E ≤ 1
  leak : 0 ≤ E
  vector : C*a.S ≤ X
  large : 0 ≤ C
  gap : 1/δ ≤ X
  scales : 1/b.S ≤ X^20

namespace Tariff
variable {a b : Contact Y δ} {M E C X : ℝ} (t : Tariff a b M E C X)

local notation "F" => columnSize a C
local notation "P₀" => prepSize a b M C
local notation "J₀" => E*M*F

include t

theorem col : F ≤ X^2 := by
  have ha := a.positive
  have hc := t.large
  have hx : 0 ≤ X := by linarith only [t.lower]
  have hg := a.pos
  exact (show F = C*a.S*(1/δ) by unfold columnSize; ring).le.trans
    ((mul_le_mul t.vector t.gap (by positivity) hx).trans_eq (sq X).symm)

theorem prep : P₀*b.S ≤ X^4 := by
  have ha := a.positive
  have hb := b.positive
  have hc := t.large
  have hm := t.count
  have hx : 0 ≤ X := by linarith only [t.lower]
  have hg := a.pos
  have h₁ : (2/a.S + 2/b.S)*b.S ≤ 4 := by
    refine (mul_le_mul_of_nonneg_right
      (add_le_add (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) hb t.ordered)
        le_rfl) hb.le).trans_eq ?_
    field_simp
    ring
  have h₂ : (M + (2/a.S+2/b.S))*b.S ≤ 2*X := by
    rw [add_mul]
    linarith only [t.price,h₁,t.lower]
  have h₃ : C*b.S ≤ X := (mul_le_mul_of_nonneg_left t.ordered hc).trans t.vector
  have h₄ : 0 ≤ F := by unfold columnSize; positivity
  rw [prepSize,add_mul,mul_right_comm _ (columnSize _ _)]
  refine (add_le_add h₃ (mul_le_mul h₂ t.col h₄ (by positivity))).trans ?_
  have h₅ := pow_le_pow_right₀ (show 1 ≤ X by linarith only [t.lower]) (by decide : 1 ≤ 3)
  nlinarith only [h₅,mul_le_mul_of_nonneg_right t.lower (show 0 ≤ X^3 by positivity),
    show 0 ≤ X^3 by positivity]

theorem residue : J₀*b.S ≤ E*X^3 := by
  have hx : 0 ≤ X := by linarith only [t.lower]
  have ha : 0 ≤ F := by
    have := a.pos
    have := a.positive
    have := t.large
    unfold columnSize
    positivity
  rw [mul_right_comm _ (columnSize _ _),mul_assoc E M,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul t.price t.col ha hx)
    t.leak).trans_eq (by ring)

theorem left : a.S^3 / a.base^2 ≤ 4 := by
  have ha := a.positive
  have hu : a.S ≤ 2*a.base := by
    have he : Real.exp (-a.S) ≤ 1/(a.S+1) := by
      rw [Real.exp_neg,one_div]
      exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr (Real.add_one_le_exp _)
    rw [a.base_eq]
    have hc : 1/(a.S+1) ≤ 1-a.S/2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [mul_le_of_le_one_right ha.le t.top]
    linarith only [he,hc]
  rw [div_le_iff₀ (sq_pos_of_pos a.base_pos)]
  nlinarith only [pow_le_pow_left₀ ha.le hu 2,mul_le_of_le_one_right (sq_nonneg a.S) t.top]

omit t in
theorem right (b : Contact Y δ) : b.base^2 ≤ b.S^2 := by
  apply pow_le_pow_left₀ b.base_pos.le
  rw [b.base_eq]
  linarith only [Real.add_one_le_exp (-b.S)]

theorem positive :
    0 ≤ P₀ ∧ 0 ≤ F ∧ 0 ≤ J₀ := by
  have := a.pos
  have := a.positive
  have := b.positive
  have := t.large
  have := t.count
  have := t.leak
  unfold prepSize columnSize
  exact ⟨by positivity,by positivity,by positivity⟩

end Tariff

end Gauge.Shot
end Critical.Shield.Method.Vary
