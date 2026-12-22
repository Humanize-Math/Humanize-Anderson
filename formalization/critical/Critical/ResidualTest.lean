import Critical.ResidualFree

/-! Fourth moment prices for the first two Born waves and a
general perturbation tested on the same trial state. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance rsTestFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance rsTestTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

variable {V : ℝ} {y W φ i}
variable (h : Free φ W i y γ A V)

theorem Covered.meas (ht : Covered P T B) (f : H) : Measurable (fun z => T z f) := by
  obtain ⟨_,_,hd⟩ := ht
  exact hd.meas f

theorem Covered.test (ht : Covered P T B) (f : H) : Fourth P (fun z => T z f) (B*‖f‖^2) := by
  obtain ⟨_,hh,hd⟩ := ht
  exact hh.fixed hd f

include h in
theorem Free.first (f : H) : Fourth P (wave φ W i y γ f) (V*A*‖f‖^2) := by
  refine ((h.raw.test f).image (wave_meas φ W i y γ f) zero_le_one ?_).price
    (by rw [one_pow,one_mul])
  intro z
  rw [← normalized_eq]
  exact (normalized y).le_of_opNorm_le h.norm _

include h in
theorem Free.second (ht : Covered P T B) (f : H) :
    Fourth P (fun z => T z (wave φ W i y γ f z)) (16*B*(V*A*‖f‖^2)) := by
  obtain ⟨_,hs⟩ := h.symbol
  have hh := response φ W i hs h.norm y.S γ h.raw ht f
  simp_rw [normalized_eq] at hh
  exact hh

include h in
theorem Free.trial (f : H) :
    Fourth P (lifted φ W i y γ f) (2*(1+V)*‖f‖^2) := by
  refine ((fourth_const P f).combine (h.first f) (lifted_meas φ W i y γ f)
    (fun z => norm_add_le _ _)).price ?_
  have hb := mul_le_of_le_one_right h.cost h.small
  rw [mul_assoc (2:ℝ) (1+V),add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right hb
    (sq_nonneg _))) (by norm_num)

include h in
theorem Free.action (ht : Covered P T B) (f : H) :
    Fourth P (fun z => T z (lifted φ W i y γ f z)) ((2+32*V)*B*‖f‖^2) := by
  have hm := measurable_operator_apply_random _ ht.meas (lifted_meas φ W i y γ f)
  refine ((ht.test f).combine (h.second ht f) hm ?_).price ?_
  · intro z
    change ‖T z (f+wave φ W i y γ f z)‖ ≤ _
    rw [map_add]
    exact norm_add_le _ _
  · have hb := mul_le_of_le_one_right h.cost h.small
    obtain ⟨_,hh,_⟩ := ht
    calc
      _ ≤ 2*(B*‖f‖^2+16*B*(V*‖f‖^2)) := by have := hh.positive;gcongr
      _ = _ := by ring

end Residual

end Critical.Trajectory.FirstContact.Outer
