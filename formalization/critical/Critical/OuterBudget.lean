import Critical.OuterCost

/-! Uniform cost of a raw source, its Green image and the remaining
heat term. The logarithm is charged once at each Green convolution. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Setup
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 140000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {a : Setup Ω} {U Y : Ω → UnitTorusL2} {A B C J D : ℝ} {μ : Measure Ω}
  {f : UnitTorusL2} {b : Probe f}

def both (H : ℝ) := 2*H + 2*H*sumCost

theorem both_nonneg {H : ℝ} (hh : 0 ≤ H) : 0 ≤ both H := by
  have := sumCost_nonneg
  unfold both
  positivity

theorem costs {H : ℝ} (hs : a.Small) (hm : Measurable U) (h : Energy P U a.i.ε A B)
    (hh : 0 ≤ H) (ha : A ≤ H*a.x) (hb : B ≤ H*a.x) :
    a.SourceCost (P : Measure Ω) U (both H) := by
  have hx := hs.positive
  have hu := hs.one_le
  have ht := sumCost_nonneg
  have h₁ : H ≤ both H := by
    unfold both
    linarith only [hh,mul_nonneg hh ht]
  have h₂ : H*sumCost ≤ both H := by
    unfold both
    linarith only [hh,mul_nonneg hh ht]
  refine ⟨hm,⟨h.mass.integrable,h.mass.bound.trans ?_⟩,
    ⟨(h.smoothed hs.length).integrable,(h.smoothed hs.length).bound.trans ?_⟩,
    ⟨(h.cooled hs.length).integrable,(h.cooled hs.length).bound.trans ?_⟩⟩
  · exact div_le_div_of_nonneg_right
      (ha.trans (mul_le_mul_of_nonneg_right h₁ hx.le)) (by positivity)
  · have hlog := Real.log_nonneg hs.length
    have hα := ha.trans (mul_le_mul_of_nonneg_left (show a.x ≤ a.x^2 by nlinarith) hh)
    have hβ := mul_le_mul hb (mul_le_mul_of_nonneg_left hs.log ht)
      (by positivity : 0 ≤ sumCost*(1+Real.log a.i.length)) (by positivity)
    unfold Energy.allowance both
    linarith only [hα,hβ]
  · have hb' : B * sumCost ≤ both H * a.x := by
      exact (mul_le_mul_of_nonneg_right hb ht).trans (by
        rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right h₂ hx.le)
    exact (show B * (sumCost / (a.i.ε^2*a.i.length)^2) =
      (B*sumCost)/a.i.length^2/a.i.ε^4 by ring).trans_le
      ((div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hb' (sq_nonneg _))
        (by positivity)).trans_eq (by ring))

theorem enlarge {F : Ω → UnitTorusL2} (h : Second μ F A) (hab : A ≤ B) :
    Second μ F B := ⟨h.integrable,h.bound.trans hab⟩

omit [MeasurableSpace Ω] in
theorem allowance_le (hs : a.Small) (ha : 0 ≤ A) :
    Energy.allowance a.i.length A 2 ≤ (2*A+4*sumCost)*a.x := by
  unfold Energy.allowance
  linarith only [mul_le_mul_of_nonneg_left hs.one_le ha,
    mul_le_mul_of_nonneg_left hs.log sumCost_nonneg]

theorem remove_mean [IsProbabilityMeasure μ] {I : ℝ}
    (hm : Measurable (a.centered I))
    (h : Second μ (fun w => a.X w (a.v w)) (B*a.x/a.i.ε^4))
    (hs : a.Small) (hj : |I| ≤ J/a.i.ε^2) :
    Second μ (a.centered I) ((2*B + 2*J^2)*a.x/a.i.ε^4) := by
  let v : UnitTorusL2 := (I:ℂ) • oneMode
  have hv : ‖v‖^2 ≤ J^2*a.x/a.i.ε^4 := by
    rw [show ‖v‖ = |I| by
      unfold v
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,oneMode,
        (torusOperatorMode_orthonormal 1).norm_eq_one,mul_one]]
    refine (pow_le_pow_left₀ (abs_nonneg _) hj 2).trans ?_
    rw [div_pow,← pow_mul]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _) hs.one_le)
      (pow_nonneg a.i.positive.le _)
  have hc : Second μ (fun _ => v) (J^2*a.x/a.i.ε^4) :=
    ⟨integrable_const _,(moment_constant (μ := μ) hv).bound⟩
  refine enlarge (h.combine hc (a := 2) (b := 2) (by norm_num) (by norm_num) hm ?_) (by ring_nf; exact le_rfl)
  filter_upwards with w
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (a.X w (a.v w)) v) 2).trans ?_
  nlinarith only [sq_nonneg (‖a.X w (a.v w)‖ - ‖v‖)]

end Critical.Trajectory.FirstContact.Outer.Setup
