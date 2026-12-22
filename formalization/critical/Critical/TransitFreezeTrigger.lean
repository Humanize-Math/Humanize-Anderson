import Critical.MaskConvolution

noncomputable section
namespace Critical.Shield.Freeze
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open scoped FixedMass InnerProductSpace ContinuousMap
local instance transitFreezeTriggerInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

variable {Z : Type} [MeasurableSpace Z] {t w δ D ε : ℝ}


private theorem strict (x : ℝ) : -1/8 < j₀ x := by
  by_cases hx : x ≤ -1/8
  · rw [j₀,Real.smoothTransition.zero_of_nonpos (show 2+16*x ≤ 0 by linarith),mul_zero]
    norm_num
  have hh : 0 ≤ Real.smoothTransition (2-16*x) * Real.smoothTransition (2+16*x) :=
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have he : Real.smoothTransition (2-16*x) * Real.smoothTransition (2+16*x) ≤ 1 :=
    (mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)
  rw [j₀,mul_assoc]
  rcases le_total x 0 with h|h
  · exact lt_of_lt_of_le (not_le.mp hx) (le_mul_of_le_one_right h he)
  exact lt_of_lt_of_le (by norm_num) (mul_nonneg h hh)

theorem reserve : ∃ ε : ℝ, 0 < ε ∧ ∀ x : ℝ, -1/8 + ε ≤ j₀ x := by
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by norm_num : (-1:ℝ)/8 ≤ 1/8)) j₀_smooth.continuous.continuousOn
  refine ⟨j₀ x - -1/8,sub_pos.mpr (strict x),?_⟩
  intro y
  rw [add_sub_cancel]
  by_cases hy : y ∈ Icc (-1/8:ℝ) (1/8)
  · exact hx hy
  have h₀ : j₀ x ≤ j₀ 0 := hx (by constructor <;> norm_num)
  rw [show j₀ 0 = 0 by simp [j₀]] at h₀
  rcases lt_or_ge y (-1/8) with h|h
  · rw [j₀,j₀,Real.smoothTransition.zero_of_nonpos (show 2+16*y ≤ 0 by linarith),mul_zero]
    exact h₀
  have ht := not_le.mp (fun he => hy ⟨h,he⟩)
  rw [j₀,j₀,Real.smoothTransition.zero_of_nonpos (show 2-16*y ≤ 0 by linarith),mul_zero,zero_mul]
  exact h₀

variable (b : Choice Z) (d : Density) (hw : 0 < w) (hε : 0 < ε)
   (η : Z → C(UnitTorus, ℝ)) (ω : Z)

def raised (hε : 0 < ε) : Choice Z where
  F ω y := min 1 (b.F ω y + ε)
  measurable := measurable_const.min (b.measurable.add measurable_const)
  range z y := ⟨le_min zero_le_one (add_nonneg (b.range z y).1 hε.le),min_le_left _ _⟩

private theorem integrable (x : UnitTorus) :
    Integrable (fun y => d.ρ hw (x,y) * b.F ω y) volume := by
  have hf : Measurable (b.F ω) := b.measurable.comp measurable_prodMk_left
  have hr : Continuous (fun y => d.ρ hw (x,y)) :=
    (d.continuous hw).comp (continuous_const.prodMk continuous_id)
  refine (hr.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).mono'
    (hr.measurable.mul hf).aestronglyMeasurable (.of_forall fun y => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (d.nonneg hw _ _) (b.range ω y).1)]
  exact mul_le_of_le_one_right (d.nonneg hw _ _) (b.range ω y).2

theorem increase (hε : 0 < ε) (x : UnitTorus) :
    (raised b hε).smooth d hw ω x ≤ b.smooth d hw ω x + ε := by
  have hr : Continuous (fun y => d.ρ hw (x,y)) :=
    (d.continuous hw).comp (continuous_const.prodMk continuous_id)
  have hi : Integrable (fun y => d.ρ hw (x,y)) volume := hr.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hh := integrable b d hw ω x
  refine (integral_mono (integrable (raised b hε) d hw ω x)
    (hh.add (hi.mul_const ε)) (fun y => ?_)).trans_eq ?_
  · change d.ρ hw (x,y) * min 1 (b.F ω y + ε) ≤ _ + _
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (d.nonneg hw _ _)
  simp only [Pi.add_apply]
  rw [integral_add hh (hi.mul_const ε),integral_mul_const,d.unit,one_mul]
  rfl

/-- Auxiliary decision for testing the same realized mask with a nearby
matrix. Subtracting the increase leaves its input to the switch unchanged. -/
def trigger (hε : 0 < ε) (h : ∀ x : ℝ, -1/8 + ε ≤ j₀ x) :
    Screen.Activation (b.mask d hw η ω) where
  ρ := d.ρ hw
  F := (raised b hε).F ω
  ψ := ψ
  j₀ x := b.smooth d hw ω x + j₀ (η ω x) - (raised b hε).smooth d hw ω x
  convolution x := by
    change ψ (b.smooth d hw ω x + j₀ (η ω x)) =
      ψ ((raised b hε).smooth d hw ω x + (_ - (raised b hε).smooth d hw ω x))
    rw [add_sub_cancel]
  unit := d.unit hw
  floor x := by linarith only [h (η ω x),increase b d hw ω hε x]
  plateau _ h := ψ_on h.le

end Critical.Shield.Freeze
