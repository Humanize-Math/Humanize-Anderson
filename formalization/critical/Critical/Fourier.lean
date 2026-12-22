import FixedMass.PhysicalInverseGaussian
import FixedMass.DistributionLaw
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The unscaled Fourier kernel on the unit torus. All H⁻ᵗ spaces are
represented isometrically by square-root weighted complex ℓ² coefficients.
At order 16 we use the operator-to-H⁻⁵ map of PAM4D and lose 11 derivatives.
The detector loses another 78. No free resolvent is subtracted. -/

noncomputable section
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace FixedMass
namespace Critical
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

abbrev Mode := Grid 4 × Grid 4
abbrev Fourier := TorusOperatorH5
scoped instance fourierMeasurable : MeasurableSpace Fourier := borel _
scoped instance fourierBorel : BorelSpace Fourier := ⟨rfl⟩

def frequency (k : Grid 4) : ℝ :=
  ∑ j : Fin 4, (gridPoint (2 * Real.pi / 1) k j) ^ 2

def energy (k : Mode) := 1 + frequency k.1 + frequency k.2

theorem energy_ge (k : Mode) : 1 ≤ energy k :=
  le_trans (le_add_of_nonneg_right (show 0 ≤ frequency k.1 from
    Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))

def factor (s : ℝ) (k : Mode) : ℝ := Real.sqrt (energy k ^ (-s))

theorem factor_pos (s : ℝ) (k : Mode) : 0 < factor s k :=
  Real.sqrt_pos.mpr (Real.rpow_pos_of_pos (zero_lt_one.trans_le (energy_ge k)) _)

theorem factor_le {s : ℝ} (hs : 0 ≤ s) (k : Mode) : factor s k ≤ 1 :=
  Real.sqrt_le_one.mpr (Real.rpow_le_one_of_one_le_of_nonpos (energy_ge k) (neg_nonpos.mpr hs))

theorem factor_add (s t : ℝ) (k : Mode) :
    factor (s+t) k = factor s k * factor t k := by
  have hp := zero_lt_one.trans_le (energy_ge k)
  rw [factor, neg_add, Real.rpow_add hp, Real.sqrt_mul (Real.rpow_nonneg hp.le _)]
  rfl

private theorem two_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

private theorem coeff_bound {s : ℝ} (hs : 0 ≤ s) (x : Fourier) (k : Mode) :
    ‖(factor s k : ℂ) * x k‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖x k‖ ^ (2 : ℝ≥0∞).toReal := by
  apply Real.rpow_le_rpow (norm_nonneg _) _ two_pos.le
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (factor_pos _ _).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (factor_le hs k)

/-- Embedding H⁻ᵗ → H⁻⁽ᵗ⁺ˢ⁾ in isometric Fourier coordinates. -/
def lower {s : ℝ} (hs : 0 ≤ s) (x : Fourier) : Fourier :=
  ⟨fun k => (factor s k : ℂ) * x k, memℓp_gen
    (((lp.memℓp x).summable two_pos).of_nonneg_of_le
      (fun _ => Real.rpow_nonneg (norm_nonneg _) _) (coeff_bound hs x))⟩

theorem lower_apply {s : ℝ} (hs : 0 ≤ s) (x : Fourier) (k : Mode) :
    lower hs x k = (factor s k : ℂ) * x k := rfl

theorem lower_inj {s : ℝ} (hs : 0 ≤ s) : Function.Injective (lower hs) := by
  intro x y heq
  ext k
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (factor_pos s k).ne')
    (congrArg (fun z : Fourier => z k) heq)

theorem lower_bound {s : ℝ} (hs : 0 ≤ s) (x : Fourier) : ‖lower hs x‖ ≤ ‖x‖ := by
  apply lp.norm_le_of_tsum_le two_pos (norm_nonneg _)
  rw [lp.norm_rpow_eq_tsum two_pos x]
  exact ((lp.memℓp (lower hs x)).summable two_pos).tsum_le_tsum (coeff_bound hs x)
    ((lp.memℓp x).summable two_pos)

theorem lower_continuous {s : ℝ} (hs : 0 ≤ s) : Continuous (lower hs) := by
  have h : LipschitzWith 1 (lower hs) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have heq : lower hs x - lower hs y = lower hs (x-y) := by
      ext k
      simp only [lp.coeFn_sub, Pi.sub_apply, lower_apply, mul_sub]
    rw [dist_eq_norm, dist_eq_norm, heq, NNReal.coe_one, one_mul]
    exact lower_bound hs _
  exact h.continuous

def kernel16 (R : UnitTorusOperator) : Fourier :=
  lower (show (0 : ℝ) ≤ 11 by norm_num) (torusOperatorKernelH5 (L := 1) le_rfl R)

def to94 := lower (show (0 : ℝ) ≤ 78 by norm_num)

theorem kernel16_continuous : Continuous kernel16 :=
  (lower_continuous _).comp (continuous_torusOperatorKernelH5 le_rfl)

theorem kernel16_apply (R : UnitTorusOperator) (k : Mode) :
    kernel16 R k = (factor 16 k : ℂ) * torusOperatorKernelCoeff R k.1 k.2 := by
  rw [kernel16, lower_apply, torusOperatorKernelH5_apply, torusOperatorH5Coord]
  change (factor 11 k : ℂ) * ((factor 5 k : ℂ) * _) = _
  rw [← mul_assoc, ← Complex.ofReal_mul, ← factor_add, show (11 : ℝ) + 5 = 16 by norm_num]

theorem kernel94_apply (R : UnitTorusOperator) (k : Mode) :
    to94 (kernel16 R) k = (factor 94 k : ℂ) * torusOperatorKernelCoeff R k.1 k.2 := by
  rw [to94, lower_apply, kernel16_apply, ← mul_assoc, ← Complex.ofReal_mul,
    ← factor_add, show (78 : ℝ) + 16 = 94 by norm_num]

theorem kernel16_ne_zero {A : UnitTorusDomain →ₗ[ℂ] UnitTorusL2} {R : UnitTorusOperator}
    (hR : IsDomainInverse A R) : kernel16 R ≠ 0 := by
  intro h
  let f := torusOperatorMode 1 0
  have hr : R f = 0 := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [map_zero, HilbertBasis.repr_apply_apply, torusOperatorFourierBasis_apply]
    have hcoeff : kernel16 R (k,0) = 0 := by rw [h]; rfl
    rw [kernel16_apply] at hcoeff
    exact (mul_eq_zero.mp hcoeff).resolve_left (Complex.ofReal_ne_zero.mpr (factor_pos _ _).ne')
  have hz : (⟨R f,hR.inDomain f⟩ : UnitTorusDomain) = 0 := Subtype.ext hr
  have hf := hR.apply_inverse f
  rw [hz, map_zero] at hf
  exact (torusOperatorMode_orthonormal 1).ne_zero 0 hf.symm

end Critical
