import Critical.TangentThirdLocal
import Critical.OriginSlopeOperator
import Critical.OriginTouchPair

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3ConvertFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3ConvertTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}


open Modulation ProbabilityTheory
namespace Residual
open Tangent.Cubic (avg)
local notation "τ₃" => Tangent.Cubic.triple
variable {Z F G J : Ω → ℂ} {L E t w : ℝ}

open Shield.Alarm Shield.Alarm.Mass
open Shield.Method.Vary.Gauge.Shot (Scale)
open Tangent.Origin (root hundred grows)
open scoped ENNReal
variable {x x' : UnitTorus} {R κ τ ε g : ℝ} {Λ : Ω → ℝ}

namespace ThirdLocal
variable {q d s b : ℝ} {a r ξ η l k : Op} {u v : H}

open Shield.Method.Vary.Gauge.Shot (liftOp)
open Born
variable {δ γ c : ℝ} (y : Contact Ω δ)
  (φ ψ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
local notation "bare₀" => fun z => ((y.S:ℂ) • y.bare z : Op)
local notation "ξ₀" => source φ W i y.S γ
local notation "η₀" => source ψ W i y.S γ
local notation "K₀" => y.a.shortGreen y.s
local notation "F₀" => freeNoise φ W i γ
local notation "T₀" => freeNoise ψ W i γ

theorem scale_lift (z) (f : H) :
    liftOp y z f =
      normalized y ((bare₀) z f+(bare₀) z (liftOp y z f)) := by
  have hn := Complex.ofReal_ne_zero.mpr y.positive.ne'
  conv_lhs => rw [Slope.lift_action,Slope.field_action]
  simp only [normalized,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.mul_apply,← smul_add,map_smul,smul_inv_smul₀ hn]

theorem scaled_value (z) (u v : H) (c : ℝ) :
    ⟪u,(bare₀) z v+(bare₀) z (liftOp y z v)+drift y c v⟫_ℂ =
    (y.S:ℂ)*⟪u,(y.field z+massDrift c) v⟫_ℂ := by
  rw [Slope.field_action,← inner_smul_right]
  simp only [drift,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply,smul_add]

theorem scaled_core (z) (u v : H) :
    ⟪u+liftOp y z u,η₀ z (v+liftOp y z v)⟫_ℂ =
    (y.S:ℂ)*Touch.core W i y ψ γ u v z := by
  simp only [Touch.core,state,lift_eq,source,ContinuousLinearMap.smul_apply,
    inner_smul_right,sub_eq_add_neg]

variable {y φ ψ W i} {z : Ω}

theorem coefficients (hq : 0 ≤ q) (hq' : q ≤ 1) (hd : 0 ≤ d)
    (hy : y.S*‖y.b.V z‖ ≤ d) (ht : ‖η₀ z‖ ≤ d)
    (hk : ‖normalized y‖ ≤ 1) (hc : y.S*|c-1| ≤ q^2) :
    Operators ((bare₀) z) (drift y c) (ξ₀ z) (η₀ z)
      (liftOp y z) (normalized y) (1/δ) d q := by
  have hs := y.positive
  have he := y.pos
  refine ⟨hq,hq',by positivity,hd,?_,ht,hk,?_,?_,scale_lift y z,?_,
    fun u v => (scaled_symm φ W i y.S γ z u v).symm,
    fun u v => (scaled_symm ψ W i y.S γ z u v).symm,?_⟩
  · refine (norm_smul_le (y.S:ℂ) (y.bare z)).trans ?_
    rwa [Contact.bare,norm_neg,Complex.norm_real,Real.norm_of_nonneg hs.le]
  · apply ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _)
    intro u
    rw [drift_norm]
    exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)
  · intro u
    change ‖y.G z (y.bare z u)‖ ≤ 1/δ*‖((y.S:ℂ) • y.bare z) u‖
    rw [ContinuousLinearMap.smul_apply,norm_smul,Complex.norm_real,Real.norm_of_nonneg hs.le]
    exact ((y.G z).le_of_opNorm_le (y.solve z).choose_spec.2 _).trans_eq (by ring)
  · intro u v
    simp only [Contact.bare,ContinuousLinearMap.smul_apply,ContinuousLinearMap.neg_apply,
      inner_smul_left,inner_smul_right,inner_neg_left,inner_neg_right,Complex.conj_ofReal,
      y.b.symm]
  · intro u v
    simp only [normalized,ContinuousLinearMap.smul_apply,inner_smul_left,
      inner_smul_right,map_inv₀,Complex.conj_ofReal,y.a.sym_short]

end ThirdLocal

end Residual
end Critical.Trajectory.FirstContact.Outer
