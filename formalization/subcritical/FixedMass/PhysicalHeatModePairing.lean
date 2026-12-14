import FixedMass.PhysicalHeatKernelForm

/-! Fixed Fourier pairings of the literal heat-smoothed kernel. -/

open Filter Function MeasureTheory PAM4D
open scoped BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace FixedMass

local instance physicalHeatModePairing_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem continuous_unitTorusOperatorModeFn (k : Grid 4) :
    Continuous (torusOperatorModeFn 1 k) := by
  unfold torusOperatorModeFn
  exact continuous_const.mul (continuous_finset_prod _ fun j _ ↦
    (fourier (k j)).continuous.comp (continuous_apply j))

theorem torusFourierHeat_apply_unit_mode {t : ℝ} (ht : 0 ≤ t) (k : Grid 4) :
    torusFourierHeat t ht (torusOperatorMode 1 k) =
      torusHeatSymbol 1 t k • torusOperatorMode 1 k := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext j
  rw [torusFourierHeat_repr]
  simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← torusOperatorFourierBasis_apply,
    HilbertBasis.repr_self, lp.coeFn_single, Pi.single_apply]
  split_ifs with hj
  · subst j; rfl
  · simp

theorem integral_physicalHeatSmoothedKernel_modePairing {t : ℝ} (ht : 0 < t)
    (V : UnitTorusOperator) (k l : Grid 4) :
    (∫ z, (conj (torusOperatorModeFn 1 k z.1) * torusOperatorModeFn 1 l z.2) *
      physicalHeatSmoothedKernel ht V z ∂(volume : Measure UnitTorus).prod volume) =
      (conj (torusHeatSymbol 1 t k) * torusHeatSymbol 1 t l) * torusOperatorKernelCoeff V k l := by
  let e (i : Grid 4) := torusOperatorMode 1 i
  let a (i : Grid 4) := torusOperatorModeFn 1 i
  let ν : Measure UnitTorus := volume
  let S := torusFourierHeat (L := 1) t ht.le
  let K := physicalHeatSmoothedKernel ht V
  let H (z : UnitTorus × UnitTorus) := (conj (a k z.1) * a l z.2) * K z
  have hH : Continuous H :=
    ((Complex.continuous_conj.comp ((continuous_unitTorusOperatorModeFn k).comp continuous_fst)).mul
      ((continuous_unitTorusOperatorModeFn l).comp continuous_snd)).mul
      (continuous_physicalHeatSmoothedKernel ht V)
  have hI : Integrable H (ν.prod ν) :=
    hH.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hInner (x : UnitTorus) : (∫ y, H (x,y) ∂ν) =
      conj (a k x) * ∫ y, K (x,y) * e l y ∂ν := by
    rw [← integral_const_mul]
    refine integral_congr_ae ((torusOperatorMode_coe (L := 1) l).mono fun y hy ↦ ?_)
    change (conj (a k x) * a l y) * K (x,y) =
      conj (a k x) * (K (x,y) * e l y)
    change e l y = a l y at hy
    rw [hy]
    ring
  have hApply := physicalHeatSmoothedKernel_is_integral_kernel ht V (e l)
  have hAfter : (fun x ↦ ∫ y, H (x,y) ∂ν) =ᵐ[ν]
      fun x ↦ conj (e k x) * S (V (S (e l))) x := by
    filter_upwards [hApply,torusOperatorMode_coe (L := 1) k] with x hx hK
    rw [hInner x]
    change e k x = a k x at hK
    rw [hK]
    congr 1
  calc
    (∫ z, H z ∂ν.prod ν) = ∫ x, ∫ y, H (x,y) ∂ν ∂ν := integral_prod H hI
    _ = ⟪e k, S (V (S (e l)))⟫_ℂ := by
      rw [L2.inner_def]
      refine (integral_congr_ae hAfter).trans ?_
      apply integral_congr_ae
      exact ae_of_all _ fun x ↦ by
        change conj (e k x) * S (V (S (e l))) x = ⟪e k x, S (V (S (e l))) x⟫_ℂ
        rw [RCLike.inner_apply]
        apply mul_comm
    _ = _ := by
      rw [← torusFourierHeat_inner_symmetric ht.le]
      change ⟪torusFourierHeat t ht.le (e k), V (torusFourierHeat t ht.le (e l))⟫_ℂ = _
      rw [torusFourierHeat_apply_unit_mode ht.le, torusFourierHeat_apply_unit_mode ht.le,
        map_smul, inner_smul_left, inner_smul_right]
      simp only [torusOperatorKernelCoeff,e,Complex.star_def]
      ring

theorem torusHeatSymbol_pair_ne_zero (t : ℝ) (k l : Grid 4) :
    conj (torusHeatSymbol 1 t k) * torusHeatSymbol 1 t l ≠ 0 :=
  mul_ne_zero ((map_ne_zero (starRingEnd ℂ)).2 (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)

theorem torusOperatorKernelCoeff_eq_inverse_heatIntegral {t : ℝ} (ht : 0 < t)
    (V : UnitTorusOperator) (k l : Grid 4) :
    torusOperatorKernelCoeff V k l = (conj (torusHeatSymbol 1 t k) * torusHeatSymbol 1 t l)⁻¹ *
      ∫ z, (conj (torusOperatorModeFn 1 k z.1) * torusOperatorModeFn 1 l z.2) *
        physicalHeatSmoothedKernel ht V z ∂(volume : Measure UnitTorus).prod volume := by
  rw [integral_physicalHeatSmoothedKernel_modePairing, ← mul_assoc,
    inv_mul_cancel₀ (torusHeatSymbol_pair_ne_zero t k l), one_mul]

end FixedMass
