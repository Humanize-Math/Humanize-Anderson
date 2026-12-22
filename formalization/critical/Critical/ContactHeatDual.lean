import Critical.ContactHeatMaximum

/-! A dual test for the even moment, using Young's inequality with
integer exponents. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact.Dual
open PAM4D FixedMass MeasureTheory
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 370000
set_option maxRecDepth 2200

theorem young {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    ((n:ℝ)+1)*a^n*b ≤ (n:ℝ)*a^(n+1)+b^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := mul_le_mul_of_nonneg_right ih hb
    have hh : 0 ≤ ((n:ℝ)+1)*a^n*(a-b)^2 := by positivity
    push_cast
    simp only [pow_succ] at he ⊢
    linarith only [he,hh]

def dual (v : ℂ) : ℂ := 58*((‖v‖:ℂ)^56*conj v)

theorem dual_size (v : ℂ) : ‖dual v‖ = 58*‖v‖^57 := by
  rw [dual,norm_mul,norm_mul,norm_pow,Complex.norm_conj,Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _),pow_succ _ 56]
  norm_num

theorem dual_pair (v : ℂ) : dual v*v = ((58*‖v‖^58:ℝ):ℂ) := by
  rw [dual,mul_assoc,mul_assoc,Complex.conj_mul']
  push_cast
  ring

theorem dual_bound (v u : ℂ) : ‖dual v*u‖ ≤ 57*‖v‖^58+‖u‖^58 := by
  rw [norm_mul,dual_size]
  have h := young (norm_nonneg v) (norm_nonneg u) 57
  norm_num at h
  exact h

theorem continuous_dual : Continuous dual := by
  exact continuous_const.mul (((Complex.continuous_ofReal.comp continuous_norm).pow 56).mul
    Complex.continuous_conj)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Ω → UnitTorusL2} {C : ℝ}

theorem integrable_power (hm : Measurable F) (h : ∀ z, ‖F z‖ ≤ C) (f : UnitTorusL2) :
    Integrable (fun z => ‖⟪f,F z⟫_ℂ‖^58) μ := by
  have hh : Measurable (fun z => ⟪f,F z⟫_ℂ) := (innerSL ℂ f).measurable.comp hm
  refine (integrable_const ((‖f‖*C)^58)).mono' (hh.norm.pow_const 58).aestronglyMeasurable
    (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (h z) (norm_nonneg _))) 58

theorem integrable_dual (hm : Measurable F) (h : ∀ z, ‖F z‖ ≤ C) (f : UnitTorusL2) :
    Integrable (fun z => dual ⟪f,F z⟫_ℂ • F z) μ := by
  have hh : Measurable (fun z => ⟪f,F z⟫_ℂ) := (innerSL ℂ f).measurable.comp hm
  refine (integrable_const (58*(‖f‖*C)^57*C)).mono'
    ((continuous_dual.measurable.comp hh).aestronglyMeasurable.smul hm.aestronglyMeasurable) (.of_forall fun z => ?_)
  rw [norm_smul,dual_size]
  have he := (norm_inner_le_norm (𝕜 := ℂ) f (F z)).trans
    (mul_le_mul_of_nonneg_left (h z) (norm_nonneg _))
  have hl := (norm_nonneg _).trans he
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) he 57)
    (by norm_num)) (h z) (norm_nonneg _) (by positivity)

end Critical.Trajectory.FirstContact.Contact.Dual
