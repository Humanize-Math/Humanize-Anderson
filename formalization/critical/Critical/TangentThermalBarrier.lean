import Critical.TangentThermalTrack

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open Outer Outer.Start Outer.Residual Outer.Residual.ThirdLocal
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance thermalBarrierFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
local notation "I" => PAM4D.Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)

open Alarm Alarm.Mass
variable (b : Contact Z δ)


local notation "Op" => UnitTorusOperator
local notation "Ends" => UnitTorus × UnitTorus
local notation "State" => Trajectory.Body


variable (z : Z) {P F : ℝ} 

private theorem budget_return {x : UnitTorus}
    (hP : 1 ≤ P) (hV : ‖a.b.V z‖ ≤ P^7) (hW : ‖b.b.V z‖ ≤ P^7)
    (ht : a.S⁻¹ ≤ P^6) (hu : b.S⁻¹ ≤ P^6)
    (hf : ‖markedSource a x‖ ≤ P^13) (hg : ‖a.G z (markedSource a x)‖ ≤ P^7) :
    ‖cooled a b x z‖ ≤ 3*P^14 ∧ ‖returned a b z (markedSource a x)‖ ≤ 5*P^14 := by
  have hp := zero_lt_one.trans_le hP
  have hL (c : Contact Z δ) (hw : c.S⁻¹ ≤ P^6) : ‖c.a.L c.s‖ ≤ P^7 := by
    exact (torusFourierMultiplier_norm_le _ _ _).trans
      (hw.trans (pow_le_pow_right₀ hP (by decide)))
  have hh : ‖a.a.L a.s-b.a.L b.s‖ ≤ P^7+P^7 :=
    (norm_sub_le _ _).trans (add_le_add (hL a ht) (hL b hu))
  have hs : P^13 ≤ P^14 := pow_le_pow_right₀ hP (by decide)
  have he : ‖increment a b z‖ ≤ P^7+P^7+(P^7+P^7) :=
    (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hV hW)) hh)
  constructor
  · exact (norm_sub_le _ _).trans ((add_le_add (hf.trans hs)
      (((a.a.L a.s-b.a.L b.s).le_of_opNorm_le hh _).trans
        (mul_le_mul_of_nonneg_left hg (by positivity)))).trans_eq (by ring))
  exact (norm_sub_le _ _).trans ((add_le_add (hf.trans hs)
    (((increment a b z).le_of_opNorm_le he _).trans
      (mul_le_mul_of_nonneg_left hg (by positivity)))).trans_eq (by ring))

private theorem budget_side (v : State) (D U : Op) (h : U = sandwich b z v D)
    {f g : UnitTorusL2} {C K : ℝ} (hf : ‖f‖ ≤ C) (hg : ‖g‖ ≤ K)
    (hP : 1 ≤ P) (hu : ‖b.G z‖ ≤ P) (hV : ‖b.b.V z‖ ≤ P^7) (ht : b.S⁻¹ ≤ P^6)
    {L : ℝ} (hL : ‖kinetic v‖ + ‖D‖ ≤ L) :
    ‖((b.base^2:ℝ):ℂ)*⟪f,U g⟫_ℂ‖ ≤ P*C*(24*P^8*L*K) := by
  have hp := zero_lt_one.trans_le hP
  have hc := (norm_nonneg _).trans hf
  have hl := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans hL
  have hh := (marked_price b z v D hP hu hV ht).trans (mul_le_mul_of_nonneg_left hL (by positivity))
  rw [h,entry,norm_neg]
  change ‖⟪b.G z f,markedLeg b z v D g⟫_ℂ‖ ≤ _
  exact (norm_inner_le_norm _ _).trans (mul_le_mul
    (((b.G z).le_of_opNorm_le hu _).trans (mul_le_mul_of_nonneg_left hf hp.le))
    (((markedLeg b z v D).le_of_opNorm_le hh _).trans
      (mul_le_mul_of_nonneg_left hg (by positivity))) (norm_nonneg _) (by positivity))


/-- The restarted response differs from the free transported column only through
the two potential increments and the single increment of the compensated jet. -/
theorem barrier (v : State) (D E U : Z → Op) (h : U z = sandwich b z v (D z))
    (p : Ends) (he : a.b.ref.D = b.b.ref.D)
    (hP : 1 ≤ P) (hF : 0 ≤ F) (hu : ‖b.G z‖ ≤ P)
    (hV : ‖a.b.V z‖ ≤ P^7) (hW : ‖b.b.V z‖ ≤ P^7)
    (ht : a.S⁻¹ ≤ P^6) (hw : b.S⁻¹ ≤ P^6)
    (hf : ∀ x, ‖markedSource a x‖ ≤ P^13) (hg : ∀ x, ‖a.G z (markedSource a x)‖ ≤ P^7)
    (h₁ : ‖markDiff a b p.1 z‖ ≤ 2*P^14*F)
    (h₂ : ‖markDiff a b p.2 z‖ ≤ 2*P^14*F)
    (h₃ : ‖(E z-D z) (a.G z (markedSource a p.2))‖ ≤ (‖E z‖+‖D z‖)*(P^7*F)) :
    ‖-⟪a.G z (markedSource a p.1),markedLeg a z v (E z) (markedSource a p.2)⟫_ℂ -
      ((b.base^2:ℝ):ℂ)*⟪cooled a b p.1 z,U z (cooled a b p.2 z)⟫_ℂ‖ ≤
      385*P^37*F*(‖kinetic v‖ + (‖E z‖+‖D z‖)) := by
  let L := ‖kinetic v‖ + (‖E z‖+‖D z‖)
  have hl : 0 ≤ L := by unfold L; positivity
  have hp := zero_lt_one.trans_le hP
  have hL : ‖kinetic v‖ + ‖D z‖ ≤ L :=
    add_le_add le_rfl (le_add_of_nonneg_left (norm_nonneg _))
  have hA := (budget_return a b z hP hV hW ht hw (hf p.1) (hg _)).1
  have hB := (budget_return a b z hP hV hW ht hw (hf p.2) (hg _)).2
  have hy : ‖onLeft a b U p z‖ ≤ 240*P^37*F*L :=
    (budget_side b z v (D z) (U z) h h₁ hB hP hu hW hw hL).trans_eq (by ring)
  have hx : ‖onRight a b U p z‖ ≤ 144*P^37*F*L :=
    (budget_side b z v (D z) (U z) h hA h₂ hP hu hW hw hL).trans_eq (by ring)
  have hz : ‖changeJet a D E p z‖ ≤ P^37*F*L := by
    have h₄ := h₃.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (norm_nonneg (kinetic v))) (by positivity))
    have h₅ : P^7*(L*(P^7*F)) ≤ P^37*F*L := by
      rw [show P^7*(L*(P^7*F)) = P^14*F*L by ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP (by decide)) hF) hl
    exact (norm_inner_le_norm _ _).trans
      ((mul_le_mul (hg _) h₄ (norm_nonneg _) (by positivity)).trans h₅)
  unfold markedLeg
  rw [marked_replay a b he v D E p U h,sub_right_comm _ (changeJet _ _ _ _ _),
    sub_right_comm _ (onRight _ _ _ _ _),sub_right_comm _ (onLeft _ _ _ _ _),sub_self,
    zero_sub]
  exact (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add ((norm_neg _).le.trans hy) hx)) hz).trans_eq (by unfold L; ring))

end Critical.Shield.Method.Vary.Gauge.Shot
