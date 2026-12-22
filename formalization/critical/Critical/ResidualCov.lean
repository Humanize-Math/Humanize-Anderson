import Critical.ResidualRMS

/-! The two local approximants only have to be independent of
one another. Their marginals may change under localization. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance rsCovFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance rsCovTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open Trajectory (centeredRead)
variable {F G Z : Ω → ℂ}


theorem centered_diff (h : RMS P X A) (hf : RMS P F C) (z : Ω) :
    centeredRead P (fun z => X z-F z) z = centeredRead P X z - centeredRead P F z := by
  simp only [centeredRead,integral_sub h.int hf.int]
  ring

theorem covar_indep (h : RMS P F C) (k : RMS P G D) (hi : IndepFun F G μ) :
    covar P F G = 0 := by
  let f (z : ℂ) := z-∫ x, F x ∂μ
  let g (z : ℂ) := conj (z-∫ x, G x ∂μ)
  have hf : Measurable f := measurable_id.sub measurable_const
  have hg : Measurable g := continuous_star.measurable.comp (measurable_id.sub measurable_const)
  have he : (∫ z, centeredRead P F z ∂μ) = 0 := by
    rw [show centeredRead P F = fun z => F z - ∫ x, F x ∂μ from rfl,
      integral_sub h.int (integrable_const _)]
    simp
  unfold covar
  rw [Mass.independent_product (V := fun z => conj (centeredRead P G z)) h.center.meas
    (continuous_star.measurable.comp k.center.meas) (hi.comp hf hg),he,zero_mul]

theorem covar_diff (h : RMS P X A) (k : RMS P Y B) (hf : RMS P F C) (hg : RMS P G D) :
    covar P X Y - covar P F G =
      covar P (fun z => X z-F z) Y + covar P F (fun z => Y z-G z) := by
  unfold covar
  rw [← integral_sub (h.center.pair k.center).1 (hf.center.pair hg.center).1,
    ← integral_add ((h.sub hf).center.pair k.center).1
      (hf.center.pair (k.sub hg).center).1]
  apply integral_congr_ae
  filter_upwards with z
  rw [centered_diff h hf,centered_diff k hg,map_sub]
  ring

theorem approximate (h : RMS P X A) (k : RMS P Y A)
    (hx : RMS P (fun z => X z-F z) B) (hy : RMS P (fun z => Y z-G z) B)
    (hi : IndepFun F G μ) :
    ‖covar P X Y‖ ≤ 12*A*B := by
  have ha := h.pos
  by_cases hh : A ≤ B
  · exact (h.cov k).trans (by have hb := hx.pos;gcongr;norm_num)
  have hf : RMS P F (A+B) := by simpa only [sub_sub_cancel] using h.sub hx
  have hg : RMS P G (A+B) := by simpa only [sub_sub_cancel] using k.sub hy
  have he := covar_diff h k hf hg
  rw [covar_indep hf hg hi,sub_zero] at he
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (hx.cov k) (hf.cov hy)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right (le_of_not_ge hh) hx.pos]

end Residual

end Critical.Trajectory.FirstContact.Outer
