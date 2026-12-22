import Critical.TangentThermalResponse
import Critical.TangentThermalDecay

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open Outer Outer.Start Outer.Residual Outer.Residual.ThirdLocal
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance thermalBudgetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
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


variable (b : Contact Z δ) (z : Z)
variable {P F : ℝ} 

theorem marked_price (v : State) (D : Op) (hP : 1 ≤ P)
    (hu : ‖a.G z‖ ≤ P) (hV : ‖a.b.V z‖ ≤ P^7) (hs : a.S⁻¹ ≤ P^6) :
    ‖markedLeg a z v D‖ ≤ 24*P^8*(‖kinetic v‖ + ‖D‖) := by
  have hp := zero_lt_one.trans_le hP
  have hl : ‖a.a.L a.s‖ ≤ a.S⁻¹ := by
    unfold RealAxis.HeatSymbol.L
    exact torusFourierMultiplier_norm_le _ _ _
  have ht := hl.trans (hs.trans (pow_le_pow_right₀ hP (by decide : 6 ≤ 7)))
  have he : 1+(‖a.b.V z‖+‖a.a.L a.s‖)*‖a.G z‖ ≤ 3*P^8 := by
    refine (add_le_add (one_le_pow₀ hP (n:=8))
      (mul_le_mul (add_le_add hV ht) hu (norm_nonneg _) (by positivity))).trans_eq ?_
    ring
  refine (norm_add_le _ _).trans ((add_le_add ((insertion_norm a z v).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by norm_num)) (by positivity)))
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _)))).trans ?_)
  rw [mul_add (24*P^8)]
  refine add_le_add (le_of_eq (by ring)) ?_
  rw [mul_comm ‖D‖]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  linarith only [le_self_pow₀ hP (n:=8) (by decide),hp]

theorem marked_pair (ha : b.a = a.a) (hs : b.s = a.s) (v : State) (D E : Op) (f g : H)
    (hP : 1 ≤ P) (hF : 0 ≤ F) (hu : ‖b.G z‖ ≤ P)
    (hV : ‖b.b.V z‖ ≤ P^7) (ht : b.S⁻¹ ≤ P^6)
    (hf : ‖a.G z f‖ ≤ P^7) (hg : ‖g‖ ≤ P^13)
    (h₁ : ‖(b.b.V z-a.b.V z) (a.G z f)‖ ≤ 2*P^14*F)
    (h₂ : ‖(b.b.V z-a.b.V z) (a.G z g)‖ ≤ 2*P^14*F)
    (h₃ : ‖(E-D) (a.G z g)‖ ≤ (‖E‖+‖D‖)*(P^7*F)) :
    ‖-⟪b.G z f,markedLeg b z v E g⟫_ℂ - -⟪a.G z f,markedLeg a z v D g⟫_ℂ‖ ≤
      100*P^36*F*(‖kinetic v‖ + (‖E‖+‖D‖)) := by
  let L := ‖kinetic v‖ + (‖E‖+‖D‖)
  have hl : 0 ≤ L := by unfold L; positivity
  have hp := zero_lt_one.trans_le hP
  have h₄ : ‖markedLeg b z v E‖ ≤ 24*P^8*L :=
    (marked_price b z v E hP hu hV ht).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (le_add_of_nonneg_right (norm_nonneg _))) (by positivity))
  have h₅ : ‖(E-D) (a.G z g)‖ ≤ L*(P^7*F) := h₃.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg _)) (by positivity))
  refine (marked_change_price a b z ha hs v D E f g hu hf hg h₁ h₂ h₅).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h₄ (by positivity)) (by positivity))
    (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right h₄ (by positivity))) (by positivity))).trans ?_
  change _ ≤ 100*P^36*F*L
  rw [show P*(2*P^14*F)*(24*P^8*L*P^13)+P^7*(L*(P^7*F)+24*P^8*L*(2*P^14*F)) =
    (48*P^36+P^14+48*P^29)*F*L by ring]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hF) hl
  linarith only [pow_le_pow_right₀ hP (by decide : 14 ≤ 36),
    pow_le_pow_right₀ hP (by decide : 29 ≤ 36),pow_nonneg hp.le 36]

end Critical.Shield.Method.Vary.Gauge.Shot

