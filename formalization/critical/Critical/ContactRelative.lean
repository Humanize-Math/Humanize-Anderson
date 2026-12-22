import Critical.ContactFourier
import FixedMass.PhysicalModeLipschitz
import PAM4D.NoiseCoupling

/-! Average over simultaneous translations before taking the Fourier
coefficient. The resulting formula only uses the relative displacement
of the endpoints. -/
noncomputable section
namespace Critical.Stay.Source
open PAM4D FixedMass MeasureTheory Filter
open scoped FixedMass ComplexConjugate InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 330000

local notation "ν" => (volume : Measure UnitTorus)

def relative (V : UnitTorus × UnitTorus → ℂ) (z : UnitTorus) :=
  ∫ x, (V (x,x+z)).re

variable {V : UnitTorus × UnitTorus → ℂ} (hv : Continuous V)

include hv in
theorem relative_meas : Measurable (relative V) := by
  have hc : Continuous (fun p : UnitTorus × UnitTorus => (V (p.2,p.2+p.1)).re) :=
    Complex.continuous_re.comp (hv.comp (continuous_snd.prodMk (continuous_snd.add continuous_fst)))
  exact hc.measurable.stronglyMeasurable.integral_prod_right'.measurable

include hv in
theorem relative_integrable : Integrable (relative V) := by
  have hc : Continuous (fun p : UnitTorus × UnitTorus => (V (p.2,p.2+p.1)).re) :=
    Complex.continuous_re.comp (hv.comp (continuous_snd.prodMk (continuous_snd.add continuous_fst)))
  exact (hc.integrable_of_hasCompactSupport (μ := (ν).prod ν)
    (HasCompactSupport.of_compactSpace _)).integral_prod_left

include hv in
theorem mean_relative (hr : ∀ z, ((V z).re:ℂ) = V z) (k : Grid 4) :
    (∫ z, (conj (torusOperatorModeFn 1 k z.1) * torusOperatorModeFn 1 k z.2) * V z
      ∂(ν).prod ν).re = ∫ z, (torusOperatorModeFn 1 k z).re * relative V z := by
  let e := torusOperatorModeFn 1 k
  let F (z : UnitTorus × UnitTorus) := (conj (e z.1) * e z.2) * V z
  let H (z : UnitTorus × UnitTorus) := (e z.2).re * (V (z.1,z.1+z.2)).re
  have he : Continuous e := continuous_unitTorusOperatorModeFn k
  have hF : Continuous F :=
    ((Complex.continuous_conj.comp (he.comp continuous_fst)).mul (he.comp continuous_snd)).mul hv
  have hH : Continuous H :=
    (Complex.continuous_re.comp (he.comp continuous_snd)).mul
      (Complex.continuous_re.comp (hv.comp (continuous_fst.prodMk (continuous_fst.add continuous_snd))))
  have h₀ (x z : UnitTorus) : (F (x,x+z)).re = H (x,z) := by
    have hu : conj (e x)*e x = 1 := by
      rw [mul_comm,Complex.mul_conj,← Complex.sq_norm,norm_unitTorusOperatorModeFn]
      norm_num
    have hh : (V (x,x+z)).im = 0 := (congrArg Complex.im (hr (x,x+z))).symm
    change (conj (e x) * e (x+z) * V (x,x+z)).re = _
    rw [show e (x+z) = e x*e z from torusOperatorModeFn_unit_add k x z,← mul_assoc,hu,one_mul,
      Complex.mul_re,hh,mul_zero,sub_zero]
  change (∫ z, F z ∂(ν).prod ν).re = _
  have hi : Integrable F ((ν).prod ν) := hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine Eq.trans (show (∫ z, F z ∂(ν).prod ν).re = ∫ z, (F z).re ∂(ν).prod ν from (integral_re hi).symm) ?_
  have hi' : Integrable (fun z => (F z).re) ((ν).prod ν) :=
    (Complex.continuous_re.comp hF).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_prod _ hi']
  have hh (x : UnitTorus) : (∫ z, (F (x,z)).re) = ∫ z, H (x,z) := by
    rw [← integral_add_left_eq_self (μ := ν) (fun z => (F (x,z)).re) x]
    simp only [h₀]
  simp_rw [hh]
  have hI : Integrable (Function.uncurry (fun x z => H (x,z))) ((ν).prod ν) :=
    hH.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_integral_swap hI]
  simp only [relative,H,e,integral_const_mul]

end Critical.Stay.Source
