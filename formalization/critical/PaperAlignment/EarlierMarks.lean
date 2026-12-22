import Critical.TangentThermalResponse
import Critical.AnnulusBallSandwich

/-! Resolvent comparison of the physical marked leg for two samples, including its kinetic term. -/

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open Outer Outer.Start Outer.Residual Outer.Residual.ThirdLocal
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
local notation "I" => PAM4D.Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)
local notation "e" => torusOperatorMode 1
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
variable {P : ProbabilityMeasure Z} {k : I} {C D r t : ℝ}
local notation "State" => Trajectory.Body
variable {Q : KineticMatrix}

open Cubic (Channels readings)
open Cubic.Warm

variable (z z' : Z)

/- Differencing the resolvent equation in its domain also controls
the unbounded kinetic term, before returning to the Hilbert space. -/

theorem earlier_marked_lift (f : H) :
    lift a z' f = lift a z f - lift a z' ((a.b.V z'-a.b.V z) (a.G z f)) := by
  let u := lift a z f
  have he : a.T z u = f := (a.inverse z).apply_inverse f
  have hv : a.T z' u = f+(a.b.V z'-a.b.V z) (a.G z f) := by
    conv_rhs => lhs; rw [← he]
    rw [a.screened_add,a.screened_add,ContinuousLinearMap.sub_apply]
    change _ + a.b.V z' (a.G z f) = _
    change _ + a.b.V z' (a.G z f) = _ + a.b.V z (a.G z f) + _
    abel
  have hi := (a.inverse z').inverse_apply u
  rw [hv,map_add] at hi
  exact Subtype.ext (eq_sub_of_add_eq hi)



theorem earlier_marked_change (v : State) (D E : Op) (f : H) :
    markedLeg a z' v E f - markedLeg a z v D f =
      (E-D) (a.G z f) - markedLeg a z' v E ((a.b.V z'-a.b.V z) (a.G z f)) := by
  have hu := earlier_marked_lift a z z' f
  have hv : a.G z' f = a.G z f - a.G z' ((a.b.V z'-a.b.V z) (a.G z f)) :=
    congrArg Subtype.val hu
  simp only [markedLeg,ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply]
  rw [ContinuousLinearMap.sub_apply E D]
  have h : ∀ (y : Z) g, insertion a y v g = kineticJet v (lift a y g) :=
    fun _ _ => rfl
  rw [h z' f,hu,h z,h z',hv,map_sub,map_sub]
  abel

theorem earlier_marked_change_price (v : State) (D E : Op) (f g : H)
    {B L F T : ℝ} (hb : ‖a.G z'‖ ≤ B) (hf : ‖a.G z f‖ ≤ F)
    (hg : ‖g‖ ≤ L)
    (h₁ : ‖(a.b.V z'-a.b.V z) (a.G z f)‖ ≤ T)
    (h₂ : ‖(a.b.V z'-a.b.V z) (a.G z g)‖ ≤ T)
    {Y : ℝ} (h₃ : ‖(E-D) (a.G z g)‖ ≤ Y) :
    ‖-⟪a.G z' f,markedLeg a z' v E g⟫_ℂ - -⟪a.G z f,markedLeg a z v D g⟫_ℂ‖ ≤
      B*T*(‖markedLeg a z' v E‖*L) + F*(Y + ‖markedLeg a z' v E‖*T) := by
  let M := markedLeg a z' v E
  let N := markedLeg a z v D
  have hm : ‖a.G z' f-a.G z f‖ ≤ B*T := by
    have hv : a.G z' f = a.G z f - a.G z' ((a.b.V z'-a.b.V z) (a.G z f)) :=
      congrArg Subtype.val (earlier_marked_lift a z z' f)
    rw [hv,sub_right_comm,sub_self,zero_sub,norm_neg]
    exact ((a.G z').le_of_opNorm_le hb _).trans
      (mul_le_mul_of_nonneg_left h₁ ((norm_nonneg _).trans hb))
  have hn : ‖M g-N g‖ ≤ Y+‖M‖*T := by
    rw [show M g-N g = _ from earlier_marked_change a z z' v D E g]
    exact (norm_sub_le _ _).trans (add_le_add h₃ ((M.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))))
  rw [neg_sub_neg, norm_sub_rev]
  have he : ⟪a.G z' f,M g⟫_ℂ - ⟪a.G z f,N g⟫_ℂ =
      ⟪a.G z' f-a.G z f,M g⟫_ℂ + ⟪a.G z f,M g-N g⟫_ℂ := by
    rw [inner_sub_left,inner_sub_right]; abel
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ((norm_inner_le_norm _ _).trans ?_)
    ((norm_inner_le_norm _ _).trans ?_))
  · exact mul_le_mul hm ((M.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hg (norm_nonneg _))) (norm_nonneg _) ((norm_nonneg _).trans hm)
  · exact mul_le_mul hf hn (norm_nonneg _) ((norm_nonneg _).trans hf)


def earlierLegFee (v : State) (E : Op) :=
  (8*(δ+‖a.b.V z‖*a.S+1)*‖Trajectory.Body.kinetic v‖ + a.S*‖E‖)/δ

theorem earlier_marked_norm (v : State) (E : Op) :
    ‖markedLeg a z v E‖ ≤ earlierLegFee a z v E := by
  have ha := a.positive
  have hb := a.pos
  have hg : ‖a.G z‖ ≤ a.S/δ := (a.solve z).choose_spec.2
  have hl : ‖a.a.L a.s‖ ≤ a.S⁻¹ := by
    unfold RealAxis.HeatSymbol.L
    exact torusFourierMultiplier_norm_le _ _ _
  have he : 1 + (‖a.b.V z‖+‖a.a.L a.s‖)*‖a.G z‖ ≤ (δ+‖a.b.V z‖*a.S+1)/δ := by
    refine (add_le_add le_rfl (mul_le_mul (add_le_add le_rfl hl) hg (norm_nonneg _)
      (by positivity))).trans_eq ?_
    field_simp
    ring
  unfold markedLeg earlierLegFee
  refine (norm_add_le _ _).trans ((add_le_add ((insertion_norm a z v).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by norm_num)) (by positivity)))
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hg (norm_nonneg _)))).trans_eq ?_)
  field_simp
  ring

end Critical.Shield.Method.Vary.Gauge.Shot