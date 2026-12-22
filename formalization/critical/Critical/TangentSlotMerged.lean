import Critical.TangentSlotSides
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open Outer Outer.Start Outer.Residual Outer.Residual.ThirdLocal
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance slotMergedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000
local notation "I" => PAM4D.Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)
local notation "e" => torusOperatorMode 1
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
variable {k : I} {C D r t : ℝ}
local notation "State" => Trajectory.Body
variable {Q : KineticMatrix}


open Cubic (Channels readings)
open Cubic.Warm



open Rings

variable {E P : ℝ} {x y : UnitTorus} {z z' : Z} {f g : H}

theorem ring_cost (hp : 1 ≤ P) (hE : 0 ≤ E) (he : E ≤ 1) (hr : (r^2)⁻¹ ≤ P)
    (hg : ringGain ≤ P) :
    ringCost r P E ≤ 26*P^5*Real.sqrt E := by
  have hn := zero_le_one.trans hp
  have hb : 24*ringGain^2/r^2+1 ≤ 25*P^3 := by
    rw [div_eq_mul_inv]
    refine (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ringGain_pos.le hg 2) (by norm_num : (0:ℝ) ≤ 24))
      hr (by positivity) (by positivity)) (one_le_pow₀ hp (n:=3))).trans_eq ?_
    ring
  unfold ringCost
  refine (add_le_add (mul_le_mul (le_self_pow₀ hp (n:=5) (by decide))
    (Real.le_sqrt_of_sq_le (by nlinarith only [he,hE])) hE (by positivity))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (sq_nonneg P))
      (Real.sqrt_nonneg _))).trans_eq ?_
  ring

variable {a}
local notation "Y" => UnitTorusDomain

theorem slot_combined (v : State) (T U : Op) (hr : 0 < r) (hu : 9*(256*r) ≤ 1)
    (hp : 1 ≤ P) (hE : 0 ≤ E) (he : E ≤ 1) (hr' : (r^2)⁻¹ ≤ P) (hc : ringGain ≤ P)
    (hf : SlotSide a z f x r P E) (hg : SlotSide a z g y r P E)
    (hf' : SlotSide a z' f x r P E) (hg' : SlotSide a z' g y r P E)
    (ha : ‖a.b.V z‖ ≤ P) (hb : ‖a.b.V z'‖ ≤ P) (hG : ‖a.G z'‖ ≤ P)
    (ht : a.S⁻¹ ≤ P)
    (hV : dist x y ≤ 32769*r → ∀ u : Y, Alarm.Inside (u:H) x r ∨ Alarm.Inside (u:H) y r →
      a.b.V z' (u:H) = a.b.V z (u:H))
    (hT : ∀ u w : Y, Alarm.Inside (u:H) x r → Alarm.Inside (w:H) y r →
      ⟪(u:H),U (w:H)⟫_ℂ = ⟪(u:H),T (w:H)⟫_ℂ)
    (hL : 32769*r < dist x y → ∀ u w : Y, Alarm.Inside (u:H) x r → Alarm.Inside (w:H) y r →
      ⟪(u:H),T (w:H)⟫_ℂ = 0) :
    ‖slotOutput a z' v U f g-slotOutput a z v T f g‖ ≤
      1024*P^11*Real.sqrt E*((1+‖kinetic v‖) + (‖U‖+‖T‖)) := by
  have hn := zero_le_one.trans hp
  by_cases hd : dist x y ≤ 32769*r
  · refine (slot_near v T U hp hE he hf hg ha hb hG ht (hV hd) hT).trans ?_
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
      (Real.le_sqrt_of_sq_le (by nlinarith only [he,hE])) hE (by positivity))
      (add_le_add (le_add_of_nonneg_left zero_le_one) le_rfl) (by positivity) (by positivity)
  have hd' := lt_of_not_ge hd
  have hL' := hL hd'
  have h₁ := slot_far v T hr hu hp hE he hf hg hd' hL'
  have h₂ := slot_far v U hr hu hp hE he hf' hg' hd'
    (fun u w hu hw => (hT u w hu hw).trans (hL' u w hu hw))
  have hs : 16*ringCost r P E ≤ 512*P^11*Real.sqrt E := by
    refine (mul_le_mul_of_nonneg_left (ring_cost hp hE he hr' hc) (by norm_num : (0:ℝ) ≤ 16)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [pow_le_pow_right₀ hp (by decide : 5 ≤ 11),pow_nonneg hn 5]) (by positivity)
  have ht' : 0 ≤ 512*P^11*Real.sqrt E := by positivity
  refine (norm_sub_le _ _).trans ((add_le_add h₂ h₁).trans ?_)
  conv_rhs => rw [show 1024*P^11 = 512*P^11+512*P^11 by ring,add_mul,add_mul]
  exact add_le_add (mul_le_mul hs
    (add_le_add le_rfl (le_add_of_nonneg_right (norm_nonneg _))) (by positivity) ht')
    (mul_le_mul hs (add_le_add le_rfl (le_add_of_nonneg_left (norm_nonneg _)))
      (by positivity) ht')

end Critical.Shield.Method.Vary.Gauge.Shot
