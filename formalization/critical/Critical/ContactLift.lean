import Critical.ContactRelative

/-! Lift the relative displacement to the centered fundamental cell.
No bound on the mean density, beyond its two scalar integrals, will
be needed in the application. -/
noncomputable section
namespace Critical.Stay.Source
open PAM4D FixedMass MeasureTheory Filter
open scoped FixedMass ComplexConjugate InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000

def cellMeasure : Measure (Coordinates 4) := volume.restrict (centeredFundamentalCell4 1)

def displacement (V : UnitTorus × UnitTorus → ℂ) (z : Coordinates 4) :=
  relative V (torusProjection4 1 z)

private theorem projected_mode (k : Grid 4) (x : Coordinates 4) :
    (torusOperatorModeFn 1 k (torusProjection4 1 x)).re = Real.cos (phaseArgument k x) := by
  have he : torusOperatorModeFn 1 k (torusProjection4 1 x) =
      Complex.exp ((phaseArgument k x:ℂ)*Complex.I) := by
    simp only [torusOperatorModeFn,inv_one,one_pow,Complex.ofReal_one,one_mul,
      torusProjection4,fourier_coe_apply,div_one,phaseArgument,periodicFrequency,gridPoint]
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he,Complex.exp_re]
  simp

private theorem cell_size : ∀ᵐ x ∂cellMeasure, squareSum x ≤ 1 := by
  refine (ae_restrict_mem (centeredFundamentalCell4_measurable 1)).mono fun x hx => ?_
  have h (j : Fin 4) : (x j)^2 ≤ 1/4 := by
    have hh := hx j (Set.mem_univ _)
    change -(1:ℝ)/2 ≤ x j ∧ x j < 1/2 at hh
    nlinarith only [mul_nonneg (sub_nonneg.mpr hh.1) (sub_nonneg.mpr hh.2.le)]
  refine (Finset.sum_le_sum (s := Finset.univ) fun j _ => h j).trans ?_
  norm_num

variable {V : UnitTorus × UnitTorus → ℂ} (hv : Continuous V)
include hv

theorem displacement_integrable : Integrable (displacement V) cellMeasure := by
  have h := relative_integrable hv
  exact ((torusProjection4_centered_measurePreserving 1).integrable_comp h.1).mpr h

theorem displacement_second :
    Integrable (fun x => squareSum x * |displacement V x|) cellMeasure := by
  have hm : Continuous (squareSum (n := 4)) := by unfold squareSum; fun_prop
  have hi := (displacement_integrable hv).abs
  refine hi.mono (hm.aestronglyMeasurable.mul hi.1) ?_
  filter_upwards [cell_size] with x hx
  rw [norm_mul,Real.norm_of_nonneg (squareSum_nonneg x)]
  exact mul_le_of_le_one_left (norm_nonneg _) hx

theorem displacement_eq (k : Grid 4) :
    (∫ z, (torusOperatorModeFn 1 k z).re * relative V z) =
      ∫ x, Real.cos (phaseArgument k x) * displacement V x ∂cellMeasure := by
  have hm := torusProjection4_centered_measurePreserving 1
  have hc : Measurable (fun z => (torusOperatorModeFn 1 k z).re * relative V z) :=
    (Complex.continuous_re.measurable.comp (continuous_unitTorusOperatorModeFn k).measurable).mul
      (relative_meas hv)
  have he := integral_map hm.aemeasurable hc.aestronglyMeasurable
  rw [hm.map_eq] at he
  simpa only [displacement,cellMeasure,projected_mode] using he

end Critical.Stay.Source
