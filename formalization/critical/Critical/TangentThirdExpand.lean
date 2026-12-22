import Critical.TangentThirdClip

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3ExpandFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3ExpandTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

def InFourth (P : ProbabilityMeasure Ω) (X : Ω → ℂ) := ∃ A, Quart P X A

theorem Quart.finite (h : Quart P X A) : InFourth P X := ⟨A,h⟩

namespace InFourth

theorem zero : InFourth P 0 := by
  refine ⟨0,le_rfl,measurable_const,sq_nonneg _,fun z => sq_nonneg _,?_,?_,?_⟩
  · simp
  · simp
  simp

theorem add (h : InFourth P X) (k : InFourth P Y) : InFourth P (X+Y) := by
  obtain ⟨A,h⟩ := h
  obtain ⟨B,k⟩ := k
  have ha := h.lower
  have hb := k.lower
  refine ⟨2*(A+B),Quart.dom ((h.energy.add k.energy).scale (by norm_num : (0:ℝ) ≤ 2))
    (by positivity) (h.meas.add k.meas) ?_ ?_⟩
  · nlinarith only [sq_nonneg A,sq_nonneg B,mul_nonneg ha hb]
  intro z
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
    (by nlinarith only [sq_nonneg (‖X z‖-‖Y z‖)])

theorem triple_add (h : InFourth P X) (k : InFourth P F)
    (hy : InFourth P Y) (hz : InFourth P Z) :
    τ₃ μ (X+F) Y Z = τ₃ μ X Y Z+τ₃ μ F Y Z := by
  obtain ⟨_,ha⟩ := h.add k
  obtain ⟨_,hb⟩ := k
  obtain ⟨_,hc⟩ := hy
  obtain ⟨_,hd⟩ := hz
  have he := ha.rms.triple_sub hb.rms hc hd
  rw [add_sub_cancel_right] at he
  exact sub_eq_iff_eq_add.mp he

theorem triple_sub (h : InFourth P X) (k : InFourth P F)
    (hy : InFourth P Y) (hz : InFourth P Z) :
    τ₃ μ (X-F) Y Z = τ₃ μ X Y Z - τ₃ μ F Y Z := by
  obtain ⟨_,ha⟩ := h
  obtain ⟨_,hb⟩ := k
  obtain ⟨_,hc⟩ := hy
  obtain ⟨_,hd⟩ := hz
  exact (ha.rms.triple_sub hb.rms hc hd).symm

variable {ι : Type*} {V : ι → Ω → ℂ}

theorem finite_sum (u : Finset ι) (hv : ∀ i, InFourth P (V i)) :
    InFourth P (∑ i ∈ u, V i) := by
  classical
  induction u using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i u hi ih => rw [Finset.sum_insert hi]; exact (hv i).add ih

theorem triple_sum (u : Finset ι) (hv : ∀ i, InFourth P (V i))
    (hy : InFourth P Y) (hz : InFourth P Z) :
    τ₃ μ (∑ i ∈ u, V i) Y Z = ∑ i ∈ u, τ₃ μ (V i) Y Z := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    simp [Tangent.Cubic.triple,avg]
  | @insert i u hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,
      (hv i).triple_add (finite_sum u hv) hy hz,ih]

end InFourth

end Residual
end Critical.Trajectory.FirstContact.Outer
