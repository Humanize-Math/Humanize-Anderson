import Critical.TangentThermalBudget
import Critical.TangentThermalSilentBound
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open Outer Outer.Start Outer.Residual Outer.Residual.ThirdLocal
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance slotPivotFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable (z z' : Z) {P E : ℝ}

theorem point_lift (f : H) :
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

theorem point_change (v : State) (D E : Op) (f : H) :
    markedLeg a z' v E f - markedLeg a z v D f =
      (E-D) (a.G z f) - markedLeg a z' v E ((a.b.V z'-a.b.V z) (a.G z f)) := by
  have hu := point_lift a z z' f
  have hv : a.G z' f = a.G z f - a.G z' ((a.b.V z'-a.b.V z) (a.G z f)) :=
    congrArg Subtype.val hu
  simp only [markedLeg,ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply]
  rw [ContinuousLinearMap.sub_apply E D]
  have h : ∀ p g, insertion a p v g = kineticJet v (lift a p g) :=
    fun _ _ => rfl
  rw [h z' f,hu,h z,h z',hv,map_sub,map_sub]
  abel


theorem pivot_difference (v : State) (D U : Op) (f g : H)
    (hP : 0 ≤ P) (hG : ‖a.G z'‖ ≤ P) (hf : ‖a.G z f‖ ≤ P) (hg : ‖g‖ ≤ P)
    (h₁ : ‖(a.b.V z'-a.b.V z) (a.G z f)‖ ≤ E)
    (h₂ : ‖(a.b.V z'-a.b.V z) (a.G z g)‖ ≤ E) :
    ‖⟪a.G z' f,markedLeg a z' v U g⟫_ℂ - ⟪a.G z f,markedLeg a z v D g⟫_ℂ‖ ≤
      P*E*(‖markedLeg a z' v U‖*P) + (‖⟪a.G z f,(U-D) (a.G z g)⟫_ℂ‖ +
      P*(‖markedLeg a z' v U‖*E)) := by
  let M := markedLeg a z' v U
  let T := (a.b.V z'-a.b.V z) (a.G z g)
  have he : ⟪a.G z' f,M g⟫_ℂ - ⟪a.G z f,markedLeg a z v D g⟫_ℂ =
      ⟪a.G z' f-a.G z f,M g⟫_ℂ +
        (⟪a.G z f,(U-D) (a.G z g)⟫_ℂ - ⟪a.G z f,M T⟫_ℂ) := by
    rw [← inner_sub_right,show (U-D) (a.G z g)-M T = M g-markedLeg a z v D g from
      (point_change a z z' v D U g).symm,inner_sub_left,inner_sub_right]
    abel
  have hm : ‖a.G z' f-a.G z f‖ ≤ P*E := by
    have hv : a.G z' f = a.G z f - a.G z' ((a.b.V z'-a.b.V z) (a.G z f)) :=
      congrArg Subtype.val (point_lift a z z' f)
    rw [hv,sub_right_comm,sub_self,zero_sub,norm_neg]
    exact ((a.G z').le_of_opNorm_le hG _).trans (mul_le_mul_of_nonneg_left h₁ hP)
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ((norm_inner_le_norm _ _).trans ?_)
    ((norm_sub_le _ _).trans (add_le_add le_rfl ((norm_inner_le_norm _ _).trans ?_))))
  · exact mul_le_mul hm ((M.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hg (norm_nonneg _))) (norm_nonneg _) ((norm_nonneg _).trans hm)
  · exact mul_le_mul hf ((M.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))) (norm_nonneg _) hP

theorem pivot_pair {u v u' v' : H} (T : Op) (hp : 0 ≤ P) (hE : 0 ≤ E) (he : E ≤ P)
    (hf : ‖u‖ ≤ P) (hg : ‖v‖ ≤ P) (h₁ : ‖u-u'‖ ≤ E) (h₂ : ‖v-v'‖ ≤ E)
    (hz : ⟪u',T v'⟫_ℂ = 0) : ‖⟪u,T v⟫_ℂ‖ ≤ 3*P*E*‖T‖ := by
  simpa using Board.silent_total_fee hp hE he hf hg h₁ h₂ 0 T 0 le_rfl (by simpa using hz)

theorem pivot_side {u u' : H} (T V : Op) (hT : ‖T‖ ≤ P) (hV : ‖V‖ ≤ P)
    (hf : ‖u-u'‖ ≤ E) (he : T u' = V u') : ‖(T-V) u‖ ≤ 2*P*E := by
  rw [← show (T-V) (u-u') = (T-V) u by
    rw [map_sub,ContinuousLinearMap.sub_apply T V u',he,sub_self,sub_zero]]
  exact ((T-V).le_opNorm _).trans
    (mul_le_mul ((norm_sub_le _ _).trans ((add_le_add hT hV).trans_eq (two_mul _).symm))
      hf (norm_nonneg _) (by linarith only [hT,norm_nonneg T]))

end Critical.Shield.Method.Vary.Gauge.Shot
