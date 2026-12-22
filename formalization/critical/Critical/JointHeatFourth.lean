import Critical.JointYoung

/-! Weighted Young inequality on a heat row, followed by the column
mass identity. The cutoff need not be symmetric. Thus one fourth
moment at the terminal radius suffices for all insertion layers. -/
noncomputable section
namespace Critical.Screen.CutHeat
open PAM4D FixedMass MeasureTheory Shield.Method
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 95000

private theorem young (x y : ℝ) :
    4*x^3*y ≤ 3*x^4+y^4 := by
  have hr : 0 ≤ (x-y)^2*((x+y)^2+2*x^2) := by positivity
  linarith only [hr]

variable {σ : ℝ} {χ : UnitTorus × UnitTorus → ℝ}
  (hs : 0 < σ) (hm : Measurable χ) (hc : ∀ z, χ z ∈ Set.Icc (0:ℝ) 1)

include hs hm hc in
private theorem fourth_row (f : UnitTorusL2) (x : UnitTorus)
    (hi : Integrable (fun y : UnitTorus => H σ (x,y) * ‖f y‖^4) volume) :
    ‖boundedIntegralKernelFn volume (kernel σ χ) f x‖^4 ≤
      ∫ y : UnitTorus, H σ (x,y) * ‖f y‖^4 := by
  let F y := kernel σ χ (x,y) * f y
  let R := ‖boundedIntegralKernelFn volume (kernel σ χ) f x‖
  have hn : R ≤ ∫ y : UnitTorus, ‖F y‖ := norm_integral_le_integral_norm _
  have hB := (torusHeatKernel_bounded (L := 1) hs).choose_spec
  have hF : Integrable F volume := boundedIntegralKernel_slice (kernel_measurable σ hm)
    (fun z => (kernel_norm_le σ hc z).trans (hB.2 z)) f x
  have h0 : 0 ≤ R := norm_nonneg _
  have hX : Integrable (fun y : UnitTorus => H σ (x,y)) volume :=
    ((uvCompactTorusHeat4_continuous hs).comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h₁ : 4*R^3*R ≤
      ∫ y : UnitTorus, (3*R^4)*H σ (x,y) + H σ (x,y)*‖f y‖^4 := by
    refine (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 4*R^3)).trans ?_
    rw [← integral_const_mul]
    refine integral_mono (hF.norm.const_mul _) ((hX.const_mul _).add hi) ?_
    intro y
    have he : ‖F y‖ ≤ H σ (x,y) * ‖f y‖ := by
      rw [← heat_norm]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        (kernel_norm_le σ hc _) (norm_nonneg _))
    refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4*R^3)).trans ?_
    dsimp only
    linarith only [mul_le_mul_of_nonneg_left (young R ‖f y‖) (heat_nonneg σ (x,y))]
  rw [integral_add (hX.const_mul _) hi,integral_const_mul,row_mass hs] at h₁
  change R^4 ≤ _
  linarith only [h₁]

theorem fourth_contraction (f : UnitTorusL2)
    (hf : Integrable (fun y => ‖f y‖^4) (volume : Measure UnitTorus)) :
    Integrable (fun x => ‖operator hs hm hc f x‖^4) (volume : Measure UnitTorus) ∧
      fourth (operator hs hm hc f) ≤ fourth f := by
  let A (z : UnitTorus × UnitTorus) := H σ z * ‖f z.2‖^4
  have hB := (torusHeatKernel_bounded (L := 1) hs).choose_spec
  have hh : Continuous (H σ) := (uvCompactTorusHeat4_continuous hs).comp
    (continuous_fst.sub continuous_snd)
  have hp : Integrable (fun z : UnitTorus × UnitTorus => ‖f z.2‖^4) (volume.prod volume) := by
    simpa only [one_mul] using
      ((integrable_const (μ := (volume : Measure UnitTorus)) (1:ℝ)).mul_prod hf)
  have ha : Integrable A (volume.prod volume) := by
    refine hp.bdd_mul hh.aestronglyMeasurable
      ⟨(torusHeatKernel_bounded (L := 1) hs).choose,fun z => ?_⟩
    rw [Real.norm_of_nonneg (heat_nonneg _ _),← heat_norm]
    exact hB.2 z
  have he : ∀ᵐ x : UnitTorus, ‖operator hs hm hc f x‖^4 ≤ ∫ y : UnitTorus, A (x,y) := by
    filter_upwards [boundedIntegralKernelOperator_coe (kernel_measurable σ hm) hB.1
      (fun z => (kernel_norm_le σ hc z).trans (hB.2 z)) f,ha.prod_right_ae] with x hx h'
    rw [operator,hx]
    exact fourth_row hs hm hc f x h'
  have hi : Integrable (fun x => ‖operator hs hm hc f x‖^4) (volume : Measure UnitTorus) := by
    refine ha.integral_prod_left.mono' (((Lp.stronglyMeasurable
      (operator hs hm hc f)).norm.pow 4).aestronglyMeasurable) ?_
    filter_upwards [he] with x hx
    rwa [Real.norm_of_nonneg (by positivity : 0 ≤ ‖operator hs hm hc f x‖^4)]
  refine ⟨hi,(integral_mono_ae hi ha.integral_prod_left he).trans_eq ?_⟩
  rw [← integral_prod _ ha,integral_prod_symm _ ha]
  apply integral_congr_ae
  filter_upwards with y
  dsimp only [A]
  rw [integral_mul_const,column_mass hs,one_mul]

end Critical.Screen.CutHeat
