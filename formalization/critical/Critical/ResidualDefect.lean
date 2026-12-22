import Critical.ResidualInsert

/-! Quadratic price for the exact defect, in fourth moment.
The screening gap is only used after this estimate. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance rsDefectFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance rsDefectTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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


def gap (γ : ℝ) (f : H) (z : Ω) : H :=
  (y.S:ℂ) • defect (y.a.shortGreen y.s) (y.bare z) (freeNoise φ W i γ z) f
def drift (c : ℝ) : Op := (y.S:ℂ) • massDrift c

theorem gap_split (γ c : ℝ) (f : H) (z : Ω) :
    gap φ W i y γ f z = changed φ W i y γ c f z -
      drift y c (lifted φ W i y γ f z) + source φ W i y.S γ z (wave φ W i y γ f z) := by
  rw [gap,defect_split _ _ _ (massDrift c),smul_add,smul_sub]
  rfl

theorem drift_norm (c : ℝ) (u : H) : ‖drift y c u‖ = y.S*|c-1| *‖u‖ := by
  rw [drift,massDrift,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply,norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg y.positive.le,Real.norm_eq_abs,mul_assoc]

def gapPrice (V J : ℝ) := 2*(2*(1+J^2*(2*(1+V)))+16*V^2)

theorem gap_meas (γ : ℝ) (f : H) : Measurable (gap φ W i y γ f) := by
  have hm (u : H) : Measurable (fun z => y.bare z u) := (y.b.meas u).neg
  have hc : Continuous (fun u : H => (y.S:ℂ) • u) := continuous_const.smul continuous_id
  exact hc.measurable.comp ((measurable_operator_apply_random _ hm
    (lifted_meas φ W i y γ f)).sub (free_meas φ W i γ f))

theorem changed_meas (γ c : ℝ) (f : H) : Measurable (changed φ W i y γ c f) := by
  have hm (u : H) : Measurable (fun z => (y.bare z-freeNoise φ W i γ z+massDrift c) u) :=
    ((y.b.meas u).neg.sub (free_meas φ W i γ u)).add (measurable_const (a := massDrift c u))
  have hc : Continuous (fun u : H => (y.S:ℂ) • u) := continuous_const.smul continuous_id
  exact hc.measurable.comp (measurable_operator_apply_random _ hm (lifted_meas φ W i y γ f))

variable {φ W i y} {V J : ℝ}

theorem Controlled.defect (h : Controlled φ W i y γ c A V J) (f : H) :
    Fourth P (gap φ W i y γ f) (gapPrice V J*A^2*‖f‖^2) := by
  have hm := (drift y c).continuous.measurable.comp (lifted_meas φ W i y γ f)
  have hc := (h.toFree.trial f).image hm (mul_nonneg h.nn h.pos) (fun z => by
    change ‖drift y c _‖ ≤ _
    rw [drift_norm]
    exact mul_le_mul_of_nonneg_right h.mass (norm_nonneg (lifted φ W i y γ f z)))
  have hd := (h.extra f).combine hc ((changed_meas φ W i y γ c f).sub hm) (fun z => norm_sub_le _ _)
  have hs := h.toFree.second h.raw f
  refine (hd.combine hs (gap_meas φ W i y γ f) ?_).price ?_
  · intro z
    rw [gap_split φ W i y γ c]
    exact norm_add_le _ _
  · have hx : A^4 ≤ A^2 := pow_le_pow_of_le_one h.pos h.small (by decide)
    have he := mul_le_mul_of_nonneg_right hx (sq_nonneg ‖f‖)
    unfold gapPrice
    linarith only [he]

end Residual

end Critical.Trajectory.FirstContact.Outer
