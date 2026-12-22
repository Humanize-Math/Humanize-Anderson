import Critical.TangentThirdBilinear

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3SignalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3SignalTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

def signalFee (b : ℝ) := 32*firstFee b+firstFee b*secondFee b
def signalThird (b : ℝ) := 32*thirdFee b+firstFee b*secondFee b

variable (h : Operators a r ξ η l k b d q)
    (e : Ready a r ξ η l u q d s R x)
    (e' : Ready a r ξ η l v q d s R x')
include h e e'

theorem signal :
    Trio ⟪u+l u,η (v+l v)⟫_ℂ ⟪u,η v⟫_ℂ
      (⟪u,η (k (ξ v))⟫_ℂ+⟪u,ξ (k (η v))⟫_ℂ) s q
      (signalFee b) (signalThird b) := by
  have he : ⟪u+l u,η (v+l v)⟫_ℂ-⟪u,η v⟫_ℂ =
      ⟪η u,l v⟫_ℂ + ⟪l u,η v⟫_ℂ + ⟪l u,η (l v)⟫_ℂ := by
    rw [h.test u,map_add,inner_add_left,inner_add_right,inner_add_right]
    abel
  have hc := small_inner (lift h e) (interaction h e')
  refine ⟨(small_inner e.size (e'.signal h.small)).trans_eq (by ring),?_,?_⟩
  · rw [he]
    have hn := h.bound
    have hu := h.small
    have hh' : 0 ≤ s^2*firstFee b*secondFee b*q^2 := by
      unfold secondFee firstFee;positivity
    refine (norm_add_le _ _).trans ((add_le_add
      ((norm_add_le _ _).trans (add_le_add
        (small_inner (e.signal h.small) (lift h e'))
        (small_inner (lift h e) (e'.signal h.small)))) hc).trans ?_)
    unfold signalFee
    linarith only [mul_le_of_le_one_right hh' h.cutoff]
  have he' : ⟪η u,l v⟫_ℂ + ⟪l u,η v⟫_ℂ + ⟪l u,η (l v)⟫_ℂ -
      (⟪u,η (k (ξ v))⟫_ℂ+⟪u,ξ (k (η v))⟫_ℂ) =
      ⟪η u,l v-k (ξ v)⟫_ℂ + ⟪l u-k (ξ u),η v⟫_ℂ + ⟪l u,η (l v)⟫_ℂ := by
    rw [inner_sub_left,inner_sub_right,h.heat,h.noise,h.test u (k (ξ v))]
    abel
  rw [he,he']
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add
      (small_inner (e.signal h.small) (correction h e'))
      (small_inner (correction h e) (e'.signal h.small)))) hc).trans_eq
        (by unfold signalThird;ring))

end ThirdLocal

end Residual
end Critical.Trajectory.FirstContact.Outer
