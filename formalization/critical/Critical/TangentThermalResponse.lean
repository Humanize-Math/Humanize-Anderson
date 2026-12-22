import Critical.TangentThermalPoint

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open Outer Outer.Start Outer.Residual Outer.Residual.ThirdLocal
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance thermalResponseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable (b : Contact Z δ) (z : Z)
variable (ha : b.a = a.a) (hs : b.s = a.s)

/- Differencing the resolvent equation in its domain also controls
the unbounded kinetic term, before returning to the Hilbert space. -/
include ha hs in
theorem marked_lift (f : H) :
    lift b z f = lift a z f - lift b z ((b.b.V z-a.b.V z) (a.G z f)) := by
  let u := lift a z f
  have he : a.T z u = f := (a.inverse z).apply_inverse f
  have hv : b.T z u = f+(b.b.V z-a.b.V z) (a.G z f) := by
    conv_rhs => lhs; rw [← he]
    rw [b.screened_add,a.screened_add,ha,hs,ContinuousLinearMap.sub_apply]
    change _ + b.b.V z (a.G z f) = _
    change _ + b.b.V z (a.G z f) = _ + a.b.V z (a.G z f) + _
    abel
  have hi := (b.inverse z).inverse_apply u
  rw [hv,map_add] at hi
  exact Subtype.ext (eq_sub_of_add_eq hi)

def markedLeg (v : State) (D : Op) : Op := insertion a z v + D*a.G z

include ha hs in
theorem marked_change (v : State) (D E : Op) (f : H) :
    markedLeg b z v E f - markedLeg a z v D f =
      (E-D) (a.G z f) - markedLeg b z v E ((b.b.V z-a.b.V z) (a.G z f)) := by
  have hu := marked_lift a b z ha hs f
  have hv : b.G z f = a.G z f - b.G z ((b.b.V z-a.b.V z) (a.G z f)) :=
    congrArg Subtype.val hu
  simp only [markedLeg,ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply]
  rw [ContinuousLinearMap.sub_apply E D]
  have h : ∀ (y : Contact Z δ) g, insertion y z v g = kineticJet v (lift y z g) :=
    fun _ _ => rfl
  rw [h b f,hu,h a,h b,hv,map_sub,map_sub]
  abel

include ha hs in
theorem marked_change_price (v : State) (D E : Op) (f g : H)
    {B L F T : ℝ} (hb : ‖b.G z‖ ≤ B) (hf : ‖a.G z f‖ ≤ F)
    (hg : ‖g‖ ≤ L)
    (h₁ : ‖(b.b.V z-a.b.V z) (a.G z f)‖ ≤ T)
    (h₂ : ‖(b.b.V z-a.b.V z) (a.G z g)‖ ≤ T)
    {Y : ℝ} (h₃ : ‖(E-D) (a.G z g)‖ ≤ Y) :
    ‖-⟪b.G z f,markedLeg b z v E g⟫_ℂ - -⟪a.G z f,markedLeg a z v D g⟫_ℂ‖ ≤
      B*T*(‖markedLeg b z v E‖*L) + F*(Y + ‖markedLeg b z v E‖*T) := by
  let M := markedLeg b z v E
  let N := markedLeg a z v D
  have hm : ‖b.G z f-a.G z f‖ ≤ B*T := by
    have hv : b.G z f = a.G z f - b.G z ((b.b.V z-a.b.V z) (a.G z f)) :=
      congrArg Subtype.val (marked_lift a b z ha hs f)
    rw [hv,sub_right_comm,sub_self,zero_sub,norm_neg]
    exact ((b.G z).le_of_opNorm_le hb _).trans
      (mul_le_mul_of_nonneg_left h₁ ((norm_nonneg _).trans hb))
  have hn : ‖M g-N g‖ ≤ Y+‖M‖*T := by
    rw [show M g-N g = _ from marked_change a b z ha hs v D E g]
    exact (norm_sub_le _ _).trans (add_le_add h₃ ((M.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))))
  rw [neg_sub_neg, norm_sub_rev]
  have he : ⟪b.G z f,M g⟫_ℂ - ⟪a.G z f,N g⟫_ℂ =
      ⟪b.G z f-a.G z f,M g⟫_ℂ + ⟪a.G z f,M g-N g⟫_ℂ := by
    rw [inner_sub_left,inner_sub_right]; abel
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ((norm_inner_le_norm _ _).trans ?_)
    ((norm_inner_le_norm _ _).trans ?_))
  · exact mul_le_mul hm ((M.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hg (norm_nonneg _))) (norm_nonneg _) ((norm_nonneg _).trans hm)
  · exact mul_le_mul hf hn (norm_nonneg _) ((norm_nonneg _).trans hf)

end Critical.Shield.Method.Vary.Gauge.Shot

