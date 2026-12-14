import PAM4D.TorusBoundedIntegralKernel
import PAM4D.HeatFourier

/-! Identification of the true positive-time Haar heat operator on L²
with the Fourier multiplier of the physical free generator. -/

open AddCircle Filter Function MeasureTheory Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Topology

noncomputable section

namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]

local instance : (volume : Measure (PAMTorus L)).IsNegInvariant := by
  constructor
  rw [volume_pi]
  exact (measurePreserving_pi (fun _ : Fin 4 => (volume : Measure (AddCircle L)))
    (fun _ : Fin 4 => (volume : Measure (AddCircle L)))
    (fun _ => Measure.measurePreserving_neg (volume : Measure (AddCircle L)))).map_eq

def torusHeatSymbol (L t : ℝ) (k : Grid 4) : ℂ :=
  Complex.exp (-((t * squareSum (periodicFrequency L k) : ℝ) : ℂ))

omit [Fact (0 < L)] in
theorem torusHeatSymbol_norm_le {t : ℝ} (ht : 0 ≤ t) (k : Grid 4) :
    ‖torusHeatSymbol L t k‖ ≤ 1 := by
  have hSq : 0 ≤ squareSum (periodicFrequency L k) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [torusHeatSymbol, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg ht hSq)

def torusFourierHeat (t : ℝ) (ht : 0 ≤ t) : PhysicalTorusL2 L →L[ℂ] PhysicalTorusL2 L :=
  torusFourierMultiplier (torusHeatSymbol L t) zero_le_one (torusHeatSymbol_norm_le ht)

theorem torusFourierHeat_repr (t : ℝ) (ht : 0 ≤ t) (f : PhysicalTorusL2 L) (k : Grid 4) :
    (torusOperatorFourierBasis L).repr (torusFourierHeat t ht f) k =
      torusHeatSymbol L t k * (torusOperatorFourierBasis L).repr f k :=
  torusFourierMultiplier_repr _ _ _ _ _

theorem torusFourierHeat_norm_le (t : ℝ) (ht : 0 ≤ t) :
    ‖torusFourierHeat (L := L) t ht‖ ≤ 1 := torusFourierMultiplier_norm_le _ _ _

theorem torusOperatorModeFn_sub (k : Grid 4) (x z : PAMTorus L) :
    torusOperatorModeFn L k (x - z) =
      torusOperatorModeFn L k x * compactTorusCharacter L k z := by
  obtain ⟨a, rfl⟩ : ∃ a : Coordinates 4, torusProjection4 L a = x :=
    ⟨torusRepresentative4 L x,torusProjection4_representative L x⟩
  obtain ⟨b, rfl⟩ : ∃ b : Coordinates 4, torusProjection4 L b = z :=
    ⟨torusRepresentative4 L z,torusProjection4_representative L z⟩
  rw [← torusProjection4_sub, compactTorusCharacter_projection]
  unfold torusOperatorModeFn spatialCharacter
  rw [mul_assoc, Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  change fourier (k j) (((a j - b j : ℝ) : AddCircle L)) =
    fourier (k j) ((a j : ℝ) : AddCircle L) *
      Complex.exp (-Complex.I * (↑(periodicFrequency L k j * b j) : ℂ))
  rw [fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add]
  congr 1
  unfold periodicFrequency gridPoint
  push_cast
  have hL : (L : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : 0 < L).ne'
  field_simp [hL]
  ring

def torusHeatKernel (L t : ℝ) [Fact (0 < L)] (z : PAMTorus L × PAMTorus L) : ℂ :=
  compactTorusHeat4 L t (z.1 - z.2)

theorem torusHeatKernel_measurable (t : ℝ) : Measurable (torusHeatKernel L t) :=
  Complex.continuous_ofReal.measurable.comp
    ((compactTorusHeat4_measurable L t).comp (measurable_fst.sub measurable_snd))

theorem torusHeatKernel_bounded {t : ℝ} (ht : 0 < t) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z, ‖torusHeatKernel L t z‖ ≤ B := by
  obtain ⟨C, hC, hHeat⟩ := periodHeat4Real_uniform
  refine ⟨C * (t⁻¹ ^ 2 + L⁻¹ ^ 4), by positivity, fun z => ?_⟩
  change ‖(periodHeat4Real L t (torusRepresentative4 L (z.1 - z.2)) : ℂ)‖ ≤ _
  rw [Complex.norm_real, Real.norm_of_nonneg (periodHeat4Real_nonneg _ _ _)]
  exact hHeat (Fact.out : 0 < L) ht _

/-- The literal spatial integral against the heat kernel defines a
bounded operator on L² at each positive time. -/
def torusHeatIntegralOperator (t : ℝ) (ht : 0 < t) : PhysicalTorusL2 L →L[ℂ] PhysicalTorusL2 L :=
  boundedIntegralKernelOperator (torusHeatKernel_measurable t)
    (torusHeatKernel_bounded (L := L) ht).choose_spec.1 (torusHeatKernel_bounded (L := L) ht).choose_spec.2

theorem torusHeatIntegralOperator_coe (t : ℝ) (ht : 0 < t) (f : PhysicalTorusL2 L) :
    (⇑(torusHeatIntegralOperator t ht f)) =ᵐ[volume] boundedIntegralKernelFn volume (torusHeatKernel L t) f :=
  boundedIntegralKernelOperator_coe _ _ _ _

private theorem torusHeatIntegralOperator_mode {t : ℝ} (ht : 0 < t) (k : Grid 4) :
    torusHeatIntegralOperator t ht (torusOperatorMode (L := L) k) =
      torusHeatSymbol L t k • torusOperatorMode L k := by
  apply Lp.ext
  filter_upwards [torusHeatIntegralOperator_coe t ht (torusOperatorMode L k),
    Lp.coeFn_smul (torusHeatSymbol L t k) (torusOperatorMode L k), torusOperatorMode_coe (L := L) k] with x hx hSm hh
  rw [hx, hSm]
  change (∫ y, torusHeatKernel L t (x, y) * torusOperatorMode L k y) =
    torusHeatSymbol L t k * torusOperatorMode L k x
  rw [hh]
  calc
    _ = ∫ y, (compactTorusHeat4 L t (x - y) : ℂ) * torusOperatorModeFn L k y :=
      integral_congr_ae ((torusOperatorMode_coe (L := L) k).mono (fun y hy => by rw [hy]; rfl))
    _ = ∫ y, (compactTorusHeat4 L t y : ℂ) * torusOperatorModeFn L k (x - y) := by
      rw [← integral_sub_left_eq_self (fun y =>
        (compactTorusHeat4 L t y : ℂ) * torusOperatorModeFn L k (x - y)) volume x]
      simp
    _ = _ := by
      simp_rw [torusOperatorModeFn_sub]
      conv_lhs =>
        arg 2
        ext y
        rw [mul_left_comm]
      rw [integral_const_mul, compactTorusHeat4_fourierMultiplier L ht, mul_comm]
      rfl

theorem torusHeatIntegralOperator_eq_fourier (t : ℝ) (ht : 0 < t) :
    torusHeatIntegralOperator (L := L) t ht = torusFourierHeat t ht.le := by
  have hDense : Dense ((Submodule.span ℂ (range (torusOperatorMode L))) : Set (PhysicalTorusL2 L)) :=
    dense_iff_closure_eq.mpr (congrArg (fun s : Submodule ℂ (PhysicalTorusL2 L) => (s : Set (PhysicalTorusL2 L)))
      (torusOperatorMode_span_dense (L := L)))
  apply ContinuousLinearMap.ext_on hDense
  rintro f ⟨k, rfl⟩
  rw [torusHeatIntegralOperator_mode ht]
  apply (torusOperatorFourierBasis L).repr.injective
  ext j
  rw [torusFourierHeat_repr]
  simp only [LinearIsometryEquiv.map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    ← torusOperatorFourierBasis_apply, HilbertBasis.repr_self, lp.single_apply, Pi.single_apply]
  split_ifs with h
  · subst j
    rfl
  · simp

end PAM4D
