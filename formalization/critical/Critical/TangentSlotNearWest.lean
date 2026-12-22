import Critical.TangentSlotReport
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open Outer Outer.Start Outer.Residual Outer.Residual.ThirdLocal
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance slotNearWestFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {a}
local notation "Y" => UnitTorusDomain


theorem SlotSize.report_west (h : SlotSize a r P E) (v : State) (T : Op) {Q : ℝ} (hQ : 0 < Q)
    (hd : 32769*r < dist x y)
    (hL : ∀ u w : Y, Alarm.Inside (u:H) x r → Alarm.Inside (w:H) y r →
      ⟪(u:H),T (w:H)⟫_ℂ = 0) :
    ‖Reading.report a.positive (sandwich a z v T) (x,y)‖ ≤
      4096*P^11*Real.sqrt E*(Q+‖kinetic v‖ + ‖T‖) := by
  let c := Q⁻¹
  have hc : 0 < c := by unfold c;positivity
  have hp := h.large
  have hn := zero_le_one.trans hp
  have hh : ‖slotOutput a z (c • v) (c • T) (Reading.pulse a x) (Reading.pulse a y)‖ ≤
      1024*P^11*Real.sqrt E*((1+‖kinetic (c • v)‖)+‖c • T‖) := by
    refine (slot_far (c • v) (c • T) h.pos h.short h.large h.budget h.unit
      (h.side z x) (h.side z y) hd ?_).trans ?_
    · intro u f hu hf
      rw [ContinuousLinearMap.smul_apply,←Complex.coe_smul,inner_smul_right,hL u f hu hf,mul_zero]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine (mul_le_mul_of_nonneg_left (ring_cost hp h.budget h.unit h.cost h.gate)
      (by norm_num : (0:ℝ) ≤ 16)).trans ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [pow_le_pow_right₀ hp (by decide : 5 ≤ 11),pow_nonneg hn 5]) (by positivity)
  have hc' : ‖((↑(a.S^3:ℝ):ℂ)*((-(a.base^2)⁻¹:ℝ):ℂ))‖ ≤ 4 := by
    have ha := a.positive
    rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg ha.le 3),Real.norm_eq_abs,abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ (a.base^2)⁻¹),←div_eq_mul_inv]
    refine le_trans (b:=4*a.S) ?_ (by linarith only [h.left])
    rw [div_le_iff₀ (sq_pos_of_pos a.base_pos)]
    calc
      _ = a.S * a.S^2 := by ring
      _ ≤ a.S * (2*a.base)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ha.le (Reading.base_lower a h.left) 2) ha.le
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ hc
  rw [←show ‖(c:ℂ)‖ = c by rw [Complex.norm_real,Real.norm_of_nonneg hc.le],
    ←norm_mul,←report_scale,report_slot,norm_mul]
  refine (mul_le_mul hc' hh (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
  rw [Complex.norm_real,map_smul,norm_smul,_root_.norm_smul c T,Real.norm_of_nonneg hc.le]
  have hw : c*Q = 1 := inv_mul_cancel₀ hQ.ne'
  linear_combination -4096*P^11*Real.sqrt E * hw

end Critical.Shield.Method.Vary.Gauge.Shot
