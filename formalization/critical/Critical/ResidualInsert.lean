import Critical.ResidualTest

/-! No independence of the insertion history and first wave is
assumed. All bounds below use the original joint realization. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance rsInsertFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance rsInsertTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => Grid 4
variable (k : I)

variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual
open Born Shield.Alarm ProbabilityTheory


def changed (γ c : ℝ) (f : H) (z : Ω) : H :=
  (y.S:ℂ) • (y.bare z-freeNoise φ W i γ z+massDrift c) (lifted φ W i y γ f z)

theorem history {V : ℝ} (h : Free φ W i y γ A V)
    {n : ℕ} {S : ℕ → Ω → Op}
    (ht : Covered P T B) (hs : ∀ j < n, Covered P (S j) C)
    (he : ∀ z, (y.S:ℂ) • (y.bare z-freeNoise φ W i γ z+massDrift c) =
      T z - ∑ j ∈ Finset.range n, S j z)
    (hb : 2*((2+32*V)*B) ≤ A^4/2) (hc : 2*((n:ℝ)^2*((2+32*V)*C)) ≤ A^4/2)
    (f : H) : Fourth P (changed φ W i y γ c f) (A^4*‖f‖^2) := by
  let u := lifted φ W i y γ f
  let Y (j) (z) := S j z (u z)
  have hu := lifted_meas φ W i y γ f
  have hm (j) (hj : j < n) : Measurable (Y j) :=
    measurable_operator_apply_random _ (hs j hj).meas hu
  have hh := Residual.fourth_sum hm (fun j hj => h.action (hs j hj) f)
  have hd : changed φ W i y γ c f = fun z => T z (u z)-∑ j ∈ Finset.range n, Y j z := by
    funext z
    rw [changed,← ContinuousLinearMap.smul_apply,he,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.sum_apply]
  rw [hd]
  have hi := (measurable_operator_apply_random _ ht.meas hu).sub
    (Finset.measurable_sum _ fun j hj => hm j (Finset.mem_range.mp hj))
  refine ((h.action ht f).combine hh hi (fun z => norm_sub_le _ _)).price ?_
  have hl := mul_le_mul_of_nonneg_right ((add_le_add hb hc).trans_eq (add_halves _))
    (sq_nonneg ‖f‖)
  exact le_trans (le_of_eq (by ring)) hl

structure Controlled (γ c A V J : ℝ) : Prop extends Free φ W i y γ A V where
  nn : 0 ≤ J
  mass : y.S * |c-1| ≤ J*A
  extra : ∀ f, Fourth P (changed φ W i y γ c f) (A^4*‖f‖^2)

end Residual

end Critical.Trajectory.FirstContact.Outer
