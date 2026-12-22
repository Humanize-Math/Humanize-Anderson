import PaperAlignment.EarlierSandwich

/-! Resolvent comparison of the physical marked leg for two samples, including its kinetic term. -/

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open Outer Outer.Start Outer.Residual Outer.Residual.ThirdLocal
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance iEarlierFacePairUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2100000
set_option Elab.async false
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

variable (b : Contact Z δ) (fa : b.a = a.a) (fs : b.s = a.s) (z : Z)
include fa fs

/- Differencing the resolvent equation in its domain also controls
the unbounded kinetic term, before returning to the Hilbert space. -/

theorem face_marked_lift (f : H) :
    lift b z f = lift a z f - lift b z ((b.b.V z-a.b.V z) (a.G z f)) := by
  let u := lift a z f
  have he : a.T z u = f := (a.inverse z).apply_inverse f
  have hv : b.T z u = f+(b.b.V z-a.b.V z) (a.G z f) := by
    conv_rhs => lhs; rw [← he]
    rw [b.screened_add,a.screened_add,fa,fs,ContinuousLinearMap.sub_apply]
    change _ + b.b.V z (a.G z f) = _
    change _ + b.b.V z (a.G z f) = _ + a.b.V z (a.G z f) + _
    abel
  have hi := (b.inverse z).inverse_apply u
  rw [hv,map_add] at hi
  exact Subtype.ext (eq_sub_of_add_eq hi)



theorem face_marked_change (v : State) (D E : Op) (f : H) :
    markedLeg b z v E f - markedLeg a z v D f =
      (E-D) (a.G z f) - markedLeg b z v E ((b.b.V z-a.b.V z) (a.G z f)) := by
  have hu := face_marked_lift a b fa fs z f
  have hv : b.G z f = a.G z f - b.G z ((b.b.V z-a.b.V z) (a.G z f)) :=
    congrArg Subtype.val hu
  simp only [markedLeg,ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply]
  rw [ContinuousLinearMap.sub_apply E D]
  have h : ∀ (c : Contact Z δ) g, insertion c z v g = kineticJet v (lift c z g) :=
    fun _ _ => rfl
  rw [h b f,hu,h a,h b,hv,map_sub,map_sub]
  abel

theorem face_marked_change_price (v : State) (D E : Op) (f g : H)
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
      congrArg Subtype.val (face_marked_lift a b fa fs z f)
    rw [hv,sub_right_comm,sub_self,zero_sub,norm_neg]
    exact ((b.G z).le_of_opNorm_le hb _).trans
      (mul_le_mul_of_nonneg_left h₁ ((norm_nonneg _).trans hb))
  have hn : ‖M g-N g‖ ≤ Y+‖M‖*T := by
    rw [show M g-N g = _ from face_marked_change a b fa fs z v D E g]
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
end


/-! Same-sample comparison of the two contacts at a mesh crossing. -/

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body Shot
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance iEarlierFaceSandwichUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2400000
set_option Elab.async false

local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
local notation "State" => Trajectory.Body
variable {Ω : Type} [MeasurableSpace Ω] {β C δ S R r L D K : ℝ} {a : Contact (ℕ → Ω) β}
  {z z' : ℕ → Ω} {u x : UnitTorus} {p : PT}

variable {b : Contact (ℕ → Ω) β}

theorem face_sandwich {T U : Op} (fa : b.a = a.a) (fs : b.s = a.s)
    (hn : ∀ x, normalPulse b x = normalPulse a x) (v : State) (hr : 0 < r) (hR : 0 ≤ R)
    (hx : dist x p.1 ≤ R/240) (hy : dist x p.2 ≤ R/240) (hs : a.S ≤ 1)
    (hδ : 0 ≤ δ) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hV : EarlierOn x R (b.b.V z-a.b.V z) L) (hT : EarlierOn x R (U-T) K)
    (hf : ∀ u, CompactInput (a.G z (normalPulse a u)) u r (C/a.S) δ) :
    ‖Reading.report b.positive (sandwich b z v U) p -
      Reading.report a.positive (sandwich a z v T) p‖ ≤
      earlierBill C β a.S (earlierLegFee b z v U)
        (earlierGain r R δ (b.b.V z-a.b.V z) L) (earlierGain r R δ (U-T) K) := by
  have ha := a.positive
  have hb := a.pos
  have hh := face_marked_change_price a b fa fs z v T U (normalPulse a p.1) (normalPulse a p.2)
    (b.solve z).choose_spec.2 (hf p.1).1 (pulse_norm a hs p.2)
    (hV.compact hr hR hx hδ hL (hf p.1))
    (hV.compact hr hR hy hδ hL (hf p.2))
    (hT.compact hr hR hy hδ hK (hf p.2))
  have hp := Reading.pulseCost_nn
  have hc : 0 ≤ C/a.S := (norm_nonneg _).trans (hf p.1).1
  have hm := earlier_marked_norm b z v U
  have hS : b.S = a.S := by rw [Contact.S,Contact.S,fs]
  rw [hS] at hh
  rw [report_normal,report_normal,Shot.entry,Shot.entry,hn,hn,hS,←mul_sub,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have he := hh.trans (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (by positivity)) (by positivity))
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hm (by positivity))) hc))
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ a.S^3)).trans_eq ?_
  unfold earlierBill earlierGain
  field_simp
  ring

end Critical.Shield.Method.Vary.Gauge.Board