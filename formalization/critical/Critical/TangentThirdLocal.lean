import Critical.TangentThirdCells

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3LocalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3LocalTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

/-- Dimensionless operators at one observation radius. The signed input
a is local on the tested patches. l is the physical resolvent lift,
k the free inverse. The source η may use a different mollifier. -/
structure Operators (a r ξ η l k : Op) (b d q : ℝ) : Prop where
  small : 0 ≤ q
  cutoff : q ≤ 1
  bound : 0 ≤ b
  cap : 0 ≤ d
  actual : ‖a‖ ≤ d
  signal : ‖η‖ ≤ d
  free : ‖k‖ ≤ 1
  mass : ‖r‖ ≤ q^2
  response : ∀ u, ‖l u‖ ≤ b*‖a u‖
  expand : ∀ u, l u = k (a u+a (l u))
  symm : ∀ u v, ⟪a u,v⟫_ℂ = ⟪u,a v⟫_ℂ
  noise : ∀ u v, ⟪ξ u,v⟫_ℂ = ⟪u,ξ v⟫_ℂ
  test : ∀ u v, ⟪η u,v⟫_ℂ = ⟪u,η v⟫_ℂ
  heat : ∀ u v, ⟪k u,v⟫_ℂ = ⟪u,k v⟫_ℂ

structure Ready (a r ξ η l : Op) (u : H) (q d s R : ℝ) (x : UnitTorus) : Prop where
  room : 0 ≤ s
  size : ‖u‖ ≤ 16*s
  inside : Inside u x R
  model : ∀ v, Inside v x R → a v = ξ v - r v
  noise : ∀ v, Inside v x R → ‖ξ v‖ ≤ q*‖v‖
  test : ∀ v, Inside v x R → ‖η v‖ ≤ q*‖v‖
  tail : ∃ v, Inside v x R ∧ ‖v‖ ≤ ‖l u‖ ∧ d*‖l u-v‖ ≤ s*q^2

def firstFee (b : ℝ) := b*32
def secondFee (b : ℝ) := 1+2*firstFee b
def thirdFee (b : ℝ) := 16+secondFee b

variable (h : Operators a r ξ η l k b d q) (e : Ready a r ξ η l u q d s R x)

theorem Ready.direct (e : Ready a r ξ η l u q d s R x) (h : Operators a r ξ η l k b d q)
    (hv : Inside v x R) : ‖a v‖ ≤ 2*q*‖v‖ := by
  rw [e.model _ hv]
  have hr := h.small
  have hh := mul_le_of_le_one_left hr h.cutoff
  exact (norm_sub_le _ _).trans ((add_le_add (e.noise v hv)
    ((r.le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (h.mass.trans ((sq q).le.trans hh)) (norm_nonneg _)))).trans_eq (by ring))

include h e

theorem lift : ‖l u‖ ≤ s*firstFee b*q := by
  have hq := h.small
  refine (h.response u).trans ((mul_le_mul_of_nonneg_left
    ((e.direct h e.inside).trans (mul_le_mul_of_nonneg_left e.size (by positivity)))
    h.bound).trans_eq ?_)
  unfold firstFee
  ring

theorem interact {T : Op} (ht : ‖T‖ ≤ d)
    (hv : ∀ v, Inside v x R → ‖T v‖ ≤ 2*q*‖v‖) :
    ‖T (l u)‖ ≤ s*secondFee b*q^2 := by
  obtain ⟨v,hi,hv',he⟩ := e.tail
  have hq := h.small
  have h₀ : ‖T (l u)-T v‖ ≤ s*q^2 := by
    rw [← map_sub]
    exact ((T.le_of_opNorm_le ht _)).trans he
  rw [← sub_add_cancel (T (l u)) (T v)]
  exact (norm_add_le _ _).trans
    ((add_le_add h₀ ((hv v hi).trans (mul_le_mul_of_nonneg_left
      (hv'.trans (lift h e)) (by positivity)))).trans_eq (by unfold secondFee;ring))

theorem interaction : ‖η (l u)‖ ≤ s*secondFee b*q^2 := by
  refine interact h e h.signal (fun v hv => (e.test _ hv).trans ?_)
  exact mul_le_mul_of_nonneg_right (by linarith only [h.small]) (norm_nonneg _)

theorem correction : ‖l u-k (ξ u)‖ ≤ s*thirdFee b*q^2 := by
  have hh : ‖a (l u)‖ ≤ s*secondFee b*q^2 :=
    interact h e h.actual (fun _ hv => e.direct h hv)
  have he : l u-k (ξ u) = k (a (l u)-r u) := by
    conv_lhs => lhs;rw [h.expand u,e.model _ e.inside]
    rw [← map_sub]
    congr 1
    abel
  rw [he]
  refine ((k.le_of_opNorm_le h.free _).trans_eq (one_mul _)).trans
    ((norm_sub_le _ _).trans ((add_le_add hh ((r.le_of_opNorm_le h.mass _).trans
      (mul_le_mul_of_nonneg_left e.size (sq_nonneg _)))).trans_eq ?_))
  unfold thirdFee
  ring

end ThirdLocal

end Residual
end Critical.Trajectory.FirstContact.Outer
