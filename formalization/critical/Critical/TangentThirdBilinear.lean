import Critical.TangentThirdLocal

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3BilinearFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3BilinearTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

structure Trio (X F Q : ℂ) (s q A B : ℝ) : Prop where
  linear : ‖F‖ ≤ s^2*256*q
  quadratic : ‖X-F‖ ≤ s^2*A*q^2
  cubic : ‖X-F-Q‖ ≤ s^2*B*q^3

theorem Trio.full {X F Q : ℂ} (h : Trio X F Q s q A B) (ha : 0 ≤ A)
    (hq : 0 ≤ q) (hu : q ≤ 1) : ‖X‖ ≤ s^2*(256+A)*q := by
  rw [← sub_add_cancel X F]
  exact (norm_add_le _ _).trans ((add_le_add (h.quadratic.trans
    (mul_le_mul_of_nonneg_left ((sq q).le.trans (mul_le_of_le_one_left hq hu))
      (by positivity))) h.linear).trans_eq (by ring))

theorem small_inner {A B : ℝ} (hu : ‖u‖ ≤ A) (hv : ‖v‖ ≤ B) :
    ‖⟪u,v⟫_ℂ‖ ≤ A*B :=
  (norm_inner_le_norm _ _).trans (mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu))

variable (h : Operators a r ξ η l k b d q)
    (e : Ready a r ξ η l u q d s R x)
    (e' : Ready a r ξ η l v q d s R x')

theorem Ready.field (e : Ready a r ξ η l u q d s R x) (hq : 0 ≤ q) :
    ‖ξ u‖ ≤ 16*s*q :=
  (e.noise u e.inside).trans ((mul_le_mul_of_nonneg_left e.size hq).trans_eq (by ring))

theorem Ready.signal (e : Ready a r ξ η l u q d s R x) (hq : 0 ≤ q) :
    ‖η u‖ ≤ 16*s*q :=
  (e.test u e.inside).trans ((mul_le_mul_of_nonneg_left e.size hq).trans_eq (by ring))

theorem Ready.actual (e : Ready a r ξ η l u q d s R x) (h : Operators a r ξ η l k b d q) :
    ‖a u‖ ≤ 32*s*q :=
  (e.direct h e.inside).trans ((mul_le_mul_of_nonneg_left e.size
    (mul_nonneg (by norm_num) h.small)).trans_eq (by ring))

def valueFee (b : ℝ) := 32*firstFee b
def valueThird (b : ℝ) := 16*(thirdFee b+firstFee b)

include h e e'

theorem value :
    Trio ⟪u,a v+a (l v)+r v⟫_ℂ ⟪u,ξ v⟫_ℂ ⟪u,ξ (k (ξ v))⟫_ℂ s q
      (valueFee b) (valueThird b) := by
  have he : ⟪u,a v+a (l v)+r v⟫_ℂ-⟪u,ξ v⟫_ℂ = ⟪a u,l v⟫_ℂ := by
    rw [h.symm u,← inner_sub_right,e'.model _ e'.inside]
    congr 1
    abel
  refine ⟨(small_inner e.size (e'.field h.small)).trans_eq (by ring),?_,?_⟩
  · rw [he]
    exact (small_inner (e.actual h) (lift h e')).trans_eq (by unfold valueFee;ring)
  have he' : ⟪a u,l v⟫_ℂ-⟪u,ξ (k (ξ v))⟫_ℂ =
      ⟪ξ u,l v-k (ξ v)⟫_ℂ-⟪r u,l v⟫_ℂ := by
    rw [← h.noise u,e.model _ e.inside,inner_sub_left,inner_sub_right]
    abel
  rw [he,he']
  have hr := ((r.le_of_opNorm_le h.mass u)).trans
    (mul_le_mul_of_nonneg_left e.size (sq_nonneg _))
  exact (norm_sub_le _ _).trans ((add_le_add
    (small_inner (e.field h.small) (correction h e'))
    (small_inner hr (lift h e'))).trans_eq (by unfold valueThird;ring))

end ThirdLocal

end Residual
end Critical.Trajectory.FirstContact.Outer
