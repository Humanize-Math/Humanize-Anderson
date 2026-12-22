import Critical.TangentSlotScheduled
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open Outer Outer.Start Outer.Residual Outer.Residual.ThirdLocal
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance slotTwinReportFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem report_slot (z : Z) (v : State) (T : Op) (x y : UnitTorus) :
    Reading.report a.positive (sandwich a z v T) (x,y) =
      (↑(a.S^3:ℝ):ℂ)*((-(a.base^2)⁻¹:ℝ):ℂ) *
        slotOutput a z v T (Reading.pulse a x) (Reading.pulse a y) := by
  rw [Reading.report_pulse,sandwich,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply,inner_smul_right,← green_symm,mul_assoc]
  rfl

theorem report_scale (z : Z) (c : ℝ) (v : State) (T : Op) (x y : UnitTorus) :
    Reading.report a.positive (sandwich a z (c • v) (c • T)) (x,y) =
      (c:ℂ) * Reading.report a.positive (sandwich a z v T) (x,y) := by
  have he (f g : H) :
      slotOutput a z (c • v) (c • T) f g = (c:ℂ)*slotOutput a z v T f g := by
    change ⟪a.G z f,kineticJet (c • v) (lift a z g) + (c • T) (a.G z g)⟫_ℂ =
      (c:ℂ)*⟪a.G z f, kineticJet v (lift a z g) + T (a.G z g)⟫_ℂ
    rw [Room.kinetic_scale,ContinuousLinearMap.smul_apply,←smul_add,←Complex.coe_smul,
      inner_smul_right]
  rw [report_slot,report_slot,he]
  ring

theorem report_difference (v : State) (T U : Op) (hu : a.S ≤ 1) :
    ‖Reading.report a.positive (sandwich a z' v U) (x,y) -
      Reading.report a.positive (sandwich a z v T) (x,y)‖ ≤ 4*
      ‖slotOutput a z' v U (Reading.pulse a x) (Reading.pulse a y) -
        slotOutput a z v T (Reading.pulse a x) (Reading.pulse a y)‖ := by
  have ha := a.positive
  have hc : a.S^3 / a.base^2 ≤ 4 := by
    refine le_trans (b:=4*a.S) ?_ (by linarith only [hu])
    rw [div_le_iff₀ (sq_pos_of_pos a.base_pos)]
    calc
      _ = a.S * a.S^2 := by ring
      _ ≤ a.S * (2*a.base)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ha.le (Reading.base_lower a hu) 2) ha.le
      _ = _ := by ring
  rw [report_slot,report_slot,←mul_sub,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (pow_nonneg ha.le 3),Real.norm_eq_abs,abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ (a.base^2)⁻¹),←div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)

variable {a}
local notation "Y" => UnitTorusDomain

theorem SlotSize.report_compare (h : SlotSize a r P E) (v : State) (T U : Op)
    (hV : dist x y ≤ 32769*r → ∀ u : Y, Alarm.Inside (u:H) x r ∨ Alarm.Inside (u:H) y r →
      a.b.V z' (u:H) = a.b.V z (u:H))
    (hT : ∀ u w : Y, Alarm.Inside (u:H) x r → Alarm.Inside (w:H) y r →
      ⟪(u:H),U (w:H)⟫_ℂ = ⟪(u:H),T (w:H)⟫_ℂ)
    (hL : 32769*r < dist x y → ∀ u w : Y, Alarm.Inside (u:H) x r → Alarm.Inside (w:H) y r →
      ⟪(u:H),T (w:H)⟫_ℂ = 0) :
    ‖Reading.report a.positive (sandwich a z' v U) (x,y) -
      Reading.report a.positive (sandwich a z v T) (x,y)‖ ≤
      4096*P^11*Real.sqrt E*((1+‖kinetic v‖) + (‖U‖+‖T‖)) := by
  refine (report_difference a v T U h.left).trans ?_
  have hc := slot_combined v T U h.pos h.short h.large h.budget h.unit h.cost h.gate
    (h.side z x) (h.side z y) (h.side z' x) (h.side z' y)
    (h.potential z) (h.potential z') (h.green z') h.inverse hV hT hL
  exact (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)

end Critical.Shield.Method.Vary.Gauge.Shot
