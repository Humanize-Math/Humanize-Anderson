import FixedMass.PhysicalCutoffIncrementKernel

/-! The heat mixture between two cutoff scales is the integral kernel
of the physical bounded residual operator. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

local instance cutoffIncrementUnitTorusNegInvariant : (volume : Measure UnitTorus).IsNegInvariant := by
  constructor
  change Measure.map (fun x : Fin 4 → AddCircle (1 : ℝ) ↦ -x) volume = volume
  rw [volume_pi]
  exact (measurePreserving_pi (fun _ : Fin 4 ↦ (volume : Measure (AddCircle (1 : ℝ))))
    (fun _ : Fin 4 ↦ (volume : Measure (AddCircle (1 : ℝ))))
    (fun _ ↦ Measure.measurePreserving_neg (volume : Measure (AddCircle (1 : ℝ))))).map_eq

def cutoffIncrementPairKernel (m a b α : ℝ) (z : UnitTorus × UnitTorus) : ℂ :=
  cutoffIncrementHeatKernel m a b α (z.1 - z.2)

theorem measurable_cutoffIncrementPairKernel (m a b α : ℝ) :
    Measurable (cutoffIncrementPairKernel m a b α) :=
  Complex.continuous_ofReal.measurable.comp
    ((measurable_cutoffIncrementHeatKernel m a b α).comp (measurable_fst.sub measurable_snd))

private theorem cutoffResidualIncrement_mode {m a b α : ℝ} (hm : 0 < m)
    (hab : a ≤ b) (hShift : α*(a+b) < a) (k : Grid 4) :
    cutoffResidualIncrement m a b α hm (torusOperatorMode 1 k) =
      (cutoffResidualSymbol m a b α k : ℂ) • torusOperatorMode 1 k := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext j
  rw [cutoffResidualIncrement_repr hm hab hShift]
  simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← torusOperatorFourierBasis_apply,
    HilbertBasis.repr_self, lp.single_apply, Pi.single_apply]
  split_ifs with h
  · subst j
    rfl
  · simp

set_option maxHeartbeats 850000 in
theorem cutoffResidualIncrement_eq_integralKernelOperator {m r b α C : ℝ}
    (hm : 0 < m) (hr : 0 < r) (hr₁ : r ≤ 1) (hα : 0 ≤ α) (hα₁ : α ≤ 1/10)
    (hb : r^2 ≤ b) (hb₁ : b ≤ 4*r^2) (hC : 0 ≤ C)
    (hBound : ∀ z, ‖cutoffIncrementPairKernel m (r^2) b α z‖ ≤ C) :
    cutoffResidualIncrement m (r^2) b α hm =
      boundedIntegralKernelOperator (μ := (volume : Measure UnitTorus))
        (measurable_cutoffIncrementPairKernel m (r^2) b α) hC hBound := by
  let a := r^2
  have ha : 0 < a := sq_pos_of_pos hr
  have hShift : α*(a+b) < a := by
    have hb' : b ≤ 4*a := hb₁
    have h₀ : α*(a+b) ≤ α*(5*a) := mul_le_mul_of_nonneg_left (by linarith only [hb']) hα
    have h₁ := mul_le_mul_of_nonneg_right hα₁ (show 0 ≤ 5*a by positivity)
    linarith only [h₀,h₁,ha]
  have hDense : Dense ((Submodule.span ℂ (range (torusOperatorMode 1))) : Set UnitTorusL2) :=
    dense_iff_closure_eq.mpr (congrArg (fun s : Submodule ℂ UnitTorusL2 ↦ (s : Set UnitTorusL2))
      (torusOperatorMode_span_dense (L := 1)))
  apply ContinuousLinearMap.ext_on hDense
  rintro f ⟨k,rfl⟩
  rw [cutoffResidualIncrement_mode hm hb hShift]
  let N := cutoffIncrementHeatKernel m a b α
  let A := cutoffIncrementPairKernel m a b α
  let w := torusOperatorMode 1 k
  let s : ℂ := cutoffResidualSymbol m a b α k
  apply Lp.ext
  filter_upwards [boundedIntegralKernelOperator_coe (measurable_cutoffIncrementPairKernel m a b α) hC hBound w,
    Lp.coeFn_smul s w,torusOperatorMode_coe (L := 1) k] with x hx hSm hh
  change (s • w) x = _
  rw [hSm, hx]
  change s * w x = ∫ y, A (x,y) * w y
  rw [hh]
  symm
  calc
    _ = ∫ y, (N (x-y) : ℂ) * torusOperatorModeFn 1 k y :=
      integral_congr_ae ((torusOperatorMode_coe (L := 1) k).mono (fun y hy ↦ by rw [hy]; rfl))
    _ = ∫ y, (N y : ℂ) * torusOperatorModeFn 1 k (x-y) := by
      rw [← integral_sub_left_eq_self (fun y ↦ (N y : ℂ) * torusOperatorModeFn 1 k (x-y)) volume x]
      simp
    _ = _ := by
      simp_rw [torusOperatorModeFn_sub, mul_left_comm (↑(N _) : ℂ), integral_const_mul]
      change torusOperatorModeFn 1 k x * (∫ y, (N y : ℂ) * compactTorusCharacter 1 k y) = _
      rw [cutoffIncrementHeatKernel_fourier hm hr hr₁ hα hα₁ hb hb₁ k, mul_comm]

theorem cutoffResidualIncrement_ae_eq_integral {m r b α : ℝ}
    (hm : 0 < m) (hr : 0 < r) (hr₁ : r ≤ 1) (hα : 0 ≤ α) (hα₁ : α ≤ 1/10)
    (hb : r^2 ≤ b) (hb₁ : b ≤ 4*r^2) (f : UnitTorusL2) :
    ⇑(cutoffResidualIncrement m (r^2) b α hm f) =ᵐ[(volume : Measure UnitTorus)]
      fun x ↦ ∫ y, (cutoffIncrementHeatKernel m (r^2) b α (x-y) : ℂ) * f y := by
  obtain ⟨C,hC,h⟩ := exists_cutoffIncrementHeatKernel_bounds 0
  have hB (z : UnitTorus × UnitTorus) : ‖cutoffIncrementPairKernel m (r^2) b α z‖ ≤ C*(b-r^2)*r⁻¹^4 := by
    obtain ⟨hn,hb'⟩ := (h hm.le hr hr₁ hα hα₁ hb hb₁).1 (z.1-z.2)
    simpa only [cutoffIncrementPairKernel,Complex.norm_real,Real.norm_of_nonneg hn] using hb'
  rw [cutoffResidualIncrement_eq_integralKernelOperator hm hr hr₁ hα hα₁ hb hb₁
    (mul_nonneg (mul_nonneg hC (sub_nonneg.mpr hb)) (by positivity)) hB]
  exact boundedIntegralKernelOperator_coe _ _ _ _

end FixedMass
