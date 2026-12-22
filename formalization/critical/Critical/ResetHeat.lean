import Critical.GapTruncation
import Critical.GapPartition
import FixedMass.PhysicalJumpFromGap

/-! A spatial truncation estimate for the actual heat-sandwiched mask.
The level A is a threshold on the squared modulus of a solution.
Only a sixteenth spatial power is used. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Filter Set
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 420000
local notation "ν" => (volume : Measure UnitTorus)

open Screen.CutHeat

variable {σ ε A : ℝ} {hσ : 0 < σ} {Φ : UnitTorusOperator}

theorem maximum (c : Screen.CutHeat σ hσ Φ ε) (u : UnitTorusL2)
    (hu : ∀ᵐ x ∂ν, ‖u x‖ ≤ A) :
    ∀ᵐ x ∂ν, ‖Φ u x‖ ≤ A := by
  rw [c.realization,operator]
  filter_upwards [boundedIntegralKernelOperator_coe (Screen.CutHeat.kernel_measurable σ c.measurable)
    (torusHeatKernel_bounded (L := 1) hσ).choose_spec.1
    (fun z => (Screen.CutHeat.kernel_norm_le σ c.cutoff z).trans
      ((torusHeatKernel_bounded (L := 1) hσ).choose_spec.2 z)) u] with x hx
  have hc : Continuous (fun y : UnitTorus => H σ (x,y) * A) :=
    ((uvCompactTorusHeat4_continuous hσ).comp (continuous_const.sub continuous_id)).mul
      continuous_const
  rw [hx,boundedIntegralKernelFn]
  refine (norm_integral_le_of_norm_le
    (hc.integrable_of_hasCompactSupport (μ := ν) (HasCompactSupport.of_compactSpace _))
    ?_).trans_eq ?_
  · filter_upwards [hu] with y hy
    rw [norm_mul,← heat_norm]
    exact mul_le_mul (kernel_norm_le σ c.cutoff _) hy (norm_nonneg _) (norm_nonneg _)
  rw [integral_mul_const,row_mass hσ,one_mul]

private theorem split (hA : 0 < A) (u : UnitTorusL2)
    (hi : Integrable (fun x => ‖u x‖^16) ν) :
    ∃ v : UnitTorusL2, (∀ᵐ x ∂ν, ‖(u-v) x‖ ≤ Real.sqrt A) ∧
      ‖v‖^2 ≤ (∫ x, ‖u x‖^16 ∂ν)/A^7 := by
  let S := {x : UnitTorus | A < ‖u x‖^2}
  have hm : MeasurableSet S := measurableSet_lt measurable_const
    ((Lp.stronglyMeasurable u).measurable.norm.pow_const _)
  let v := restrictedTorusL2 S hm u
  have hv : ⇑v =ᵐ[ν] S.indicator u := by unfold v; exact MemLp.coeFn_toLp _
  refine ⟨v,?_,?_⟩
  · filter_upwards [hv,Lp.coeFn_sub u v] with x hx he
    rw [he,Pi.sub_apply,hx]
    by_cases h : x ∈ S
    · rw [indicator_of_mem h,sub_self,norm_zero]
      exact Real.sqrt_nonneg _
    rw [indicator_of_not_mem h,sub_zero]
    exact Real.le_sqrt_of_sq_le (le_of_not_gt h)
  rw [le_div_iff₀ (by positivity)]
  unfold v
  rw [restrictedTorusL2_norm_sq,← integral_mul_const]
  refine (integral_mono_ae (((Lp.memLp u).norm.integrable_sq.integrableOn).mul_const _)
    hi.integrableOn ?_).trans (setIntegral_le_integral hi (.of_forall fun x => by positivity))
  filter_upwards [ae_restrict_mem hm] with x hx
  change A < ‖u x‖^2 at hx
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA.le hx.le 7)
    (sq_nonneg ‖u x‖)).trans_eq (by ring)

theorem masked (c : Screen.CutHeat σ hσ Φ ε) (m : C(UnitTorus,ℝ))
    (hm : ∀ x, m x ∈ Icc (0:ℝ) 1) (u : UnitTorusL2) (hA : 0 < A)
    (hi : Integrable (fun x => ‖u x‖^16) ν) :
    (⟪Φ u,Screen.multiplication m (Φ u)⟫_ℂ).re ≤
      2*A*(∫ x, m x ∂ν) + 2*((∫ x, ‖u x‖^16 ∂ν)/A^7) := by
  obtain ⟨v,hv,ht⟩ := split hA u hi
  have hw := maximum c (u-v) hv
  have hc : ‖Φ v‖ ≤ ‖v‖ := (Φ.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) c.contract)
  have he : Integrable (fun x => (2*A)*m x + 2*‖Φ v x‖^2) ν :=
    ((m.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul
      _).add ((Lp.memLp (Φ v)).norm.integrable_sq.const_mul _)
  rw [Screen.multiplication_inner,Complex.ofReal_re]
  refine (integral_mono_of_nonneg
    (.of_forall fun x => mul_nonneg (hm x).1 (sq_nonneg _)) he ?_).trans ?_
  · rw [map_sub] at hw
    filter_upwards [hw,Lp.coeFn_sub (Φ u) (Φ v)] with x hx hx'
    rw [hx',Pi.sub_apply] at hx
    have hu := dist_triangle (Φ u x) (Φ v x) 0
    rw [dist_zero_right,dist_zero_right,dist_eq_norm] at hu
    have hu := hu.trans (add_le_add_right hx _)
    have hh : ‖Φ u x‖^2 ≤ 2*A+2*‖Φ v x‖^2 := by
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hu 2,
        sq_nonneg (Real.sqrt A-‖Φ v x‖),Real.sq_sqrt hA.le]
    refine (mul_le_mul_of_nonneg_left hh (hm x).1).trans ?_
    rw [mul_add,mul_comm _ (2*A)]
    exact add_le_add le_rfl (mul_le_of_le_one_left (by positivity) (hm x).2)
  rw [integral_add
    ((m.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _)
    ((Lp.memLp (Φ v)).norm.integrable_sq.const_mul _),integral_const_mul,
    integral_const_mul,complexL2_integral_norm_sq]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (norm_nonneg _) hc 2).trans ht) (by norm_num))

end Critical.Shield.Reset
