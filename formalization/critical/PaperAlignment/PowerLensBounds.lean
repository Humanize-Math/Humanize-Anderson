import PaperAlignment.PowerLensColumn
noncomputable section
namespace Critical.Tangent.FreeSum.Weight
open PAM4D FixedMass MeasureTheory RealAxis Filter Set Topology
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance lensBoundsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
set_option maxRecDepth 3500
set_option Elab.async false

namespace Aperture
variable {r t : ℝ} (q : Aperture r t) (hr : 0 < r) (ht : 0 < t)
  (h : 2*t ≤ r^2) (hu : r^2 ≤ 1) (a : HeatSymbol) {c : ℝ}

def toll (σ : ℝ) := 4*exists_physicalHeatVector_norm_le_inverse.choose*64/σ^4

theorem toll_nonneg (σ : ℝ) : 0 ≤ toll σ := by
  have hb := exists_physicalHeatVector_norm_le_inverse.choose_spec.1
  unfold toll
  positivity

theorem inbound_norm (hc : 0 ≤ c) (y : UnitTorus) :
    ‖q.inbound hr ht h hu a c y‖ ≤ (c*toll q.σ)*(q.σ*r)^2 := by
  have hB := exists_physicalHeatVector_norm_le_inverse.choose_spec.1
  have hσ := q.positive
  have hlo : q.span ≤ 1 := by
    unfold span
    linarith only [sq_nonneg (q.σ*r),ht,hu,mul_le_of_le_one_left (sq_nonneg r) q.small]
  rw [inbound,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ c*r^4)]
  have he := (rescale ht h hu a).le_opNorm (physicalHeatVector (q.span_pos hr) y)
  have ha := (exists_physicalHeatVector_norm_le_inverse.choose_spec.2 (q.span_pos hr) hlo y).trans
    (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) q.lower) hB)
  exact (mul_le_mul_of_nonneg_left (he.trans
    (mul_le_mul (rescale_norm ht h hu a) ha (norm_nonneg _) (by norm_num))) (by positivity)).trans_eq
      (by unfold toll;field_simp;ring)

theorem beam_square (hc : 0 ≤ c) (y : UnitTorus) :
    (∫ z : UnitTorus, ‖q.beam hr ht h hu a c y z‖^2) ≤ (c*toll q.σ)^2*r^4 := by
  let f := smooth (q.scale hr) (smooth (q.scale hr) (q.inbound hr ht h hu a c y))
  have hs := q.scale hr
  have hp : 0 < (q.σ*r)^2/128 := by positivity
  let g := torusFourierHeat ((q.σ*r)^2/128) hp.le f
  have he : (∫ z : UnitTorus, ‖q.beam hr ht h hu a c y z‖^2) = ‖g‖^2 := by
    rw [← complexL2_integral_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [physicalHeat_apply_eventuallyEq_inner hp f] with x hx
    exact congrArg (fun z : ℂ => ‖z‖^2) hx.symm
  have hf : ‖g‖ ≤ c*toll q.σ*r^2 := by
    have hg : ‖g‖ ≤ ‖f‖ := ((torusFourierHeat _ hp.le).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (torusFourierMultiplier_norm_le _ _ _))
    exact hg.trans ((smooth_bound hs _).trans
      ((smooth_bound hs _).trans ((q.inbound_norm hr ht h hu a hc y).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le
          (mul_le_of_le_one_left hr.le q.small) 2) (mul_nonneg hc (toll_nonneg _))))))
  rw [he]
  exact (pow_le_pow_left₀ (norm_nonneg _) hf 2).trans_eq (by ring)
end Aperture
end Critical.Tangent.FreeSum.Weight
end
