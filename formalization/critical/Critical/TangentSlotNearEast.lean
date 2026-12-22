import Critical.TangentSlotReport
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open Outer Outer.Start Outer.Residual Outer.Residual.ThirdLocal
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance slotNearEastFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem SlotSize.report_east (h : SlotSize a r P E) (v : State) (T U : Op) {Q : ℝ} (hQ : 0 < Q)
    (hV : dist x y ≤ 32769*r → ∀ u : Y, Alarm.Inside (u:H) x r ∨ Alarm.Inside (u:H) y r →
      a.b.V z' (u:H) = a.b.V z (u:H))
    (hT : ∀ u w : Y, Alarm.Inside (u:H) x r → Alarm.Inside (w:H) y r →
      ⟪(u:H),U (w:H)⟫_ℂ = ⟪(u:H),T (w:H)⟫_ℂ)
    (hL : 32769*r < dist x y → ∀ u w : Y, Alarm.Inside (u:H) x r → Alarm.Inside (w:H) y r →
      ⟪(u:H),T (w:H)⟫_ℂ = 0) :
    ‖Reading.report a.positive (sandwich a z' v U) (x,y) -
      Reading.report a.positive (sandwich a z v T) (x,y)‖ ≤
      4096*P^11*Real.sqrt E*((Q+‖kinetic v‖) + (‖U‖+‖T‖)) := by

  let c := Q⁻¹
  have hc : 0 < c := by unfold c;positivity
  have hh := h.report_compare (c • v) (c • T) (c • U) hV (z:=z) (z':=z')
    (fun u w hu hw => by
      simp only [ContinuousLinearMap.smul_apply,←Complex.coe_smul,inner_smul_right,hT u w hu hw])
    (fun hd u w hu hw => by
      simp only [ContinuousLinearMap.smul_apply,←Complex.coe_smul,inner_smul_right,hL hd u w hu hw,mul_zero])
  rw [report_scale,report_scale,←mul_sub,norm_mul,Complex.norm_real,map_smul,
    norm_smul,_root_.norm_smul c U,_root_.norm_smul c T,Real.norm_of_nonneg hc.le] at hh
  have hw : c*Q = 1 := inv_mul_cancel₀ hQ.ne'
  apply le_of_mul_le_mul_left _ hc
  refine hh.trans_eq ?_
  linear_combination -4096*P^11*Real.sqrt E * hw

end Critical.Shield.Method.Vary.Gauge.Shot
