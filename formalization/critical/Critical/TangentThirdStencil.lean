import Critical.TangentThirdSpeed

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3StencilFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3StencilTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open Touch Shield.Method Shield.Method.Paths Start
variable {j : ℕ} {S : Ω → Tape (j+1)} {π π' : Tape (j+1) → Tape j}
  {p : Seed.Cover w} {y φ ψ W i} {U V Q : Ω → Op}

/-- D is the derivative of the kinetic energy applied to the free Green
operator. After a second Green factor the form has local bounded
approximants at every accuracy r. The mass direction is exact. -/
structure Stencil (y : Contact Ω δ) (D : Op) (w M : ℝ) : Prop where
  cost : 0 ≤ M
  bound : ‖D‖ ≤ M
  pencil : ∀ r : ℝ, 0 < r → r ≤ 1 → ∃ Q : Op,
    ‖Q‖ ≤ M/r ∧ (∀ {x f R}, Inside f x R → Inside (Q f) x (R+2*w)) ∧
    ∀ u v : H, ‖⟪normalized y u,D v⟫_ℂ - ⟪normalized y u,Q (normalized y v)⟫_ℂ‖ ≤
      M*r*‖u‖*‖v‖

theorem scalar_stencil (hk : ‖normalized y‖ ≤ 1) (hw : 0 < w) :
    Stencil y (normalized y) w 1 := by
  refine ⟨zero_le_one,hk,fun r hr hu => ⟨1,?_,?_,?_⟩⟩
  · have hh : ‖(1:Op)‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro u; simp
    exact hh.trans ((le_div_iff₀ hr).mpr (by simpa using hu))
  · intro x f R hf
    exact hf.mono (by linarith only [hw])
  intro u v
  rw [ContinuousLinearMap.one_apply,sub_self,norm_zero]
  positivity

def angle (y : Contact Ω δ) (D : Op) (z : Ω) : Op :=
  (liftOp y z).adjoint * D * y.field z

theorem angle_apply (D : Op) (u v : H) (z : Ω) :
    slab (angle y D) u v z = ⟪liftOp y z u,D (y.field z v)⟫_ℂ := by
  simp only [slab,angle,ContinuousLinearMap.mul_apply,ContinuousLinearMap.adjoint_inner_right]

theorem angle_test {D : Op} {r : ℝ} (h : ∀ u v : H,
    ‖⟪normalized y u,D v⟫_ℂ - ⟪normalized y u,N (normalized y v)⟫_ℂ‖ ≤ r*‖u‖*‖v‖)
    (u v : H) (z : Ω) :
    ‖slab (angle y D) u v z - (y.S:ℂ)⁻¹*⟪liftOp y z u,N (liftOp y z v)⟫_ℂ‖ ≤
      y.S*(r*‖y.field z u‖*‖y.field z v‖) := by
  have hh (f : H) : liftOp y z f = (y.S:ℂ) • normalized y (y.field z f) := by
    rw [Slope.lift_action,normalized,ContinuousLinearMap.smul_apply,
      smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr y.positive.ne')]
  rw [angle_apply,hh u,hh v,map_smul,inner_smul_right,← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr y.positive.ne'),one_mul,
    inner_smul_left,inner_smul_left,← mul_sub,Complex.conj_ofReal,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg y.positive.le]
  exact mul_le_mul_of_nonneg_left (h _ _) y.positive.le

end ThirdLocal

end Residual
end Critical.Trajectory.FirstContact.Outer
