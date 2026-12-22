import Critical.TangentSlotNearEast
import Critical.TangentSlotNearWest
import PaperAlignment.PowerLensShell
/-! Slot comparisons for the actual short heat test at both observation points. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open Outer Outer.Start Outer.Residual Outer.Residual.ThirdLocal
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance briefLinearSlotFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

set_option maxHeartbeats 2600000
set_option Elab.async false
variable {τ : ℝ} (hτ : 0 < τ)
structure BriefSlot (r P E : ℝ) : Prop where
  left : a.S ≤ 1
  inverse : a.S⁻¹ ≤ P
  pos : 0 < r
  short : 9*(256*r) ≤ 1
  large : 1 ≤ P
  budget : 0 ≤ E
  unit : E ≤ 1
  cost : (r^2)⁻¹ ≤ P
  gate : ringGain ≤ P
  potential : ∀ z, ‖a.b.V z‖ ≤ P
  green : ∀ z, ‖a.G z‖ ≤ P
  side : ∀ z x, SlotSide a z (Reading.shortPulse a hτ x) x r P E
theorem brief_report_slot (z : Z) (v : State) (T : Op) (x y : UnitTorus) :
    Reading.shortReport a.positive hτ (sandwich a z v T) (x,y) =
      (↑(a.S^3:ℝ):ℂ)*((-(a.base^2)⁻¹:ℝ):ℂ) *
        slotOutput a z v T (Reading.shortPulse a hτ x) (Reading.shortPulse a hτ y) := by
  rw [Reading.short_report_pulse,sandwich,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply,inner_smul_right,← green_symm,mul_assoc]
  rfl

theorem brief_report_scale (z : Z) (c : ℝ) (v : State) (T : Op) (x y : UnitTorus) :
    Reading.shortReport a.positive hτ (sandwich a z (c • v) (c • T)) (x,y) =
      (c:ℂ) * Reading.shortReport a.positive hτ (sandwich a z v T) (x,y) := by
  have he (f g : H) :
      slotOutput a z (c • v) (c • T) f g = (c:ℂ)*slotOutput a z v T f g := by
    change ⟪a.G z f,kineticJet (c • v) (lift a z g) + (c • T) (a.G z g)⟫_ℂ =
      (c:ℂ)*⟪a.G z f, kineticJet v (lift a z g) + T (a.G z g)⟫_ℂ
    rw [Room.kinetic_scale,ContinuousLinearMap.smul_apply,←smul_add,←Complex.coe_smul,
      inner_smul_right]
  rw [brief_report_slot,brief_report_slot,he]
  ring

theorem brief_report_difference (v : State) (T U : Op) (hu : a.S ≤ 1) :
    ‖Reading.shortReport a.positive hτ (sandwich a z' v U) (x,y) -
      Reading.shortReport a.positive hτ (sandwich a z v T) (x,y)‖ ≤ 4*
      ‖slotOutput a z' v U (Reading.shortPulse a hτ x) (Reading.shortPulse a hτ y) -
        slotOutput a z v T (Reading.shortPulse a hτ x) (Reading.shortPulse a hτ y)‖ := by
  have ha := a.positive
  have hc : a.S^3 / a.base^2 ≤ 4 := by
    refine le_trans (b:=4*a.S) ?_ (by linarith only [hu])
    rw [div_le_iff₀ (sq_pos_of_pos a.base_pos)]
    calc
      _ = a.S * a.S^2 := by ring
      _ ≤ a.S * (2*a.base)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ha.le (Reading.base_lower a hu) 2) ha.le
      _ = _ := by ring
  rw [brief_report_slot,brief_report_slot,←mul_sub,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (pow_nonneg ha.le 3),Real.norm_eq_abs,abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ (a.base^2)⁻¹),←div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)

variable {a hτ}
local notation "Y" => UnitTorusDomain

theorem BriefSlot.report_compare (h : BriefSlot a hτ r P E) (v : State) (T U : Op)
    (hV : dist x y ≤ 32769*r → ∀ u : Y, Alarm.Inside (u:H) x r ∨ Alarm.Inside (u:H) y r →
      a.b.V z' (u:H) = a.b.V z (u:H))
    (hT : ∀ u w : Y, Alarm.Inside (u:H) x r → Alarm.Inside (w:H) y r →
      ⟪(u:H),U (w:H)⟫_ℂ = ⟪(u:H),T (w:H)⟫_ℂ)
    (hL : 32769*r < dist x y → ∀ u w : Y, Alarm.Inside (u:H) x r → Alarm.Inside (w:H) y r →
      ⟪(u:H),T (w:H)⟫_ℂ = 0) :
    ‖Reading.shortReport a.positive hτ (sandwich a z' v U) (x,y) -
      Reading.shortReport a.positive hτ (sandwich a z v T) (x,y)‖ ≤
      4096*P^11*Real.sqrt E*((1+‖kinetic v‖) + (‖U‖+‖T‖)) := by
  refine (brief_report_difference a hτ v T U h.left).trans ?_
  have hc := slot_combined v T U h.pos h.short h.large h.budget h.unit h.cost h.gate
    (h.side z x) (h.side z y) (h.side z' x) (h.side z' y)
    (h.potential z) (h.potential z') (h.green z') h.inverse hV hT hL
  exact (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)


theorem BriefSlot.report_east (h : BriefSlot a hτ r P E) (v : State) (T U : Op) {Q : ℝ} (hQ : 0 < Q)
    (hV : dist x y ≤ 32769*r → ∀ u : Y, Alarm.Inside (u:H) x r ∨ Alarm.Inside (u:H) y r →
      a.b.V z' (u:H) = a.b.V z (u:H))
    (hT : ∀ u w : Y, Alarm.Inside (u:H) x r → Alarm.Inside (w:H) y r →
      ⟪(u:H),U (w:H)⟫_ℂ = ⟪(u:H),T (w:H)⟫_ℂ)
    (hL : 32769*r < dist x y → ∀ u w : Y, Alarm.Inside (u:H) x r → Alarm.Inside (w:H) y r →
      ⟪(u:H),T (w:H)⟫_ℂ = 0) :
    ‖Reading.shortReport a.positive hτ (sandwich a z' v U) (x,y) -
      Reading.shortReport a.positive hτ (sandwich a z v T) (x,y)‖ ≤
      4096*P^11*Real.sqrt E*((Q+‖kinetic v‖) + (‖U‖+‖T‖)) := by

  let c := Q⁻¹
  have hc : 0 < c := by unfold c;positivity
  have hh := h.report_compare (c • v) (c • T) (c • U) hV (z:=z) (z':=z')
    (fun u w hu hw => by
      simp only [ContinuousLinearMap.smul_apply,←Complex.coe_smul,inner_smul_right,hT u w hu hw])
    (fun hd u w hu hw => by
      simp only [ContinuousLinearMap.smul_apply,←Complex.coe_smul,inner_smul_right,hL hd u w hu hw,mul_zero])
  rw [brief_report_scale,brief_report_scale,←mul_sub,norm_mul,Complex.norm_real,map_smul,
    norm_smul,_root_.norm_smul c U,_root_.norm_smul c T,Real.norm_of_nonneg hc.le] at hh
  have hw : c*Q = 1 := inv_mul_cancel₀ hQ.ne'
  apply le_of_mul_le_mul_left _ hc
  refine hh.trans_eq ?_
  linear_combination -4096*P^11*Real.sqrt E * hw


theorem BriefSlot.report_west (h : BriefSlot a hτ r P E) (v : State) (T : Op) {Q : ℝ} (hQ : 0 < Q)
    (hd : 32769*r < dist x y)
    (hL : ∀ u w : Y, Alarm.Inside (u:H) x r → Alarm.Inside (w:H) y r →
      ⟪(u:H),T (w:H)⟫_ℂ = 0) :
    ‖Reading.shortReport a.positive hτ (sandwich a z v T) (x,y)‖ ≤
      4096*P^11*Real.sqrt E*(Q+‖kinetic v‖ + ‖T‖) := by
  let c := Q⁻¹
  have hc : 0 < c := by unfold c;positivity
  have hp := h.large
  have hn := zero_le_one.trans hp
  have hh : ‖slotOutput a z (c • v) (c • T) (Reading.shortPulse a hτ x) (Reading.shortPulse a hτ y)‖ ≤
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
    ←norm_mul,←brief_report_scale,brief_report_slot,norm_mul]
  refine (mul_le_mul hc' hh (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
  rw [Complex.norm_real,map_smul,norm_smul,_root_.norm_smul c T,Real.norm_of_nonneg hc.le]
  have hw : c*Q = 1 := inv_mul_cancel₀ hQ.ne'
  linear_combination -4096*P^11*Real.sqrt E * hw



#print axioms BriefSlot.report_east
#print axioms BriefSlot.report_west
end Critical.Shield.Method.Vary.Gauge.Shot
end
