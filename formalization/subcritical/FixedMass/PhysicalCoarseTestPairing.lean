import FixedMass.PhysicalCoarseTensorTest

/-! Literal operator pairing for the finite tensor tests of v9, §5.1.
The heat time can be split separately in each factor of each summand. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace ComplexConjugate

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def unitCoarseTestL2 (f : C(UnitTorus, ℝ)) : UnitTorusL2 :=
  ContinuousMap.toLp (E := ℂ) 2 (volume : Measure UnitTorus) ℝ
    ⟨fun x ↦ (f x : ℂ),Complex.continuous_ofReal.comp f.continuous⟩

theorem unitCoarseTestL2_ae_coe (f : C(UnitTorus, ℝ)) :
    ⇑(unitCoarseTestL2 f) =ᵐ[(volume : Measure UnitTorus)] fun x ↦ (f x : ℂ) :=
  ContinuousMap.coeFn_toLp (𝕜 := ℝ) (volume : Measure UnitTorus) _

set_option maxHeartbeats 850000 in
theorem integral_physicalHeatSmoothedKernel_continuousRealPair {t : ℝ} (ht : 0 < t)
    (V : UnitTorusOperator) (f k : C(UnitTorus, ℝ)) :
    (∫ z, (f z.1 * k z.2 : ℝ) * (physicalHeatSmoothedKernel ht V z).re
      ∂(volume : Measure UnitTorus).prod volume) =
      (⟪torusFourierHeat t ht.le (unitCoarseTestL2 f),
        V (torusFourierHeat t ht.le (unitCoarseTestL2 k))⟫_ℂ).re := by
  let ν : Measure UnitTorus := volume
  let S := torusFourierHeat (L := 1) t ht.le
  let K := physicalHeatSmoothedKernel ht V
  let F := unitCoarseTestL2 f
  let G := unitCoarseTestL2 k
  let H (z : UnitTorus × UnitTorus) := ((f z.1 * k z.2 : ℝ) : ℂ) * K z
  have hH : Continuous H := (Complex.continuous_ofReal.comp
    ((f.continuous.comp continuous_fst).mul (k.continuous.comp continuous_snd))).mul
      (continuous_physicalHeatSmoothedKernel ht V)
  have hI : Integrable H (ν.prod ν) := hH.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hRe : (∫ z, (f z.1 * k z.2 : ℝ) * (K z).re ∂ν.prod ν) = (∫ z, H z ∂ν.prod ν).re := by
    have h := integral_re (𝕜 := ℂ) hI
    change (∫ z, (H z).re ∂ν.prod ν) = (∫ z, H z ∂ν.prod ν).re at h
    rw [← h]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [H,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have hInner (x : UnitTorus) : (∫ y, H (x,y) ∂ν) = (f x : ℂ) * ∫ y, K (x,y) * G y ∂ν := by
    rw [← integral_const_mul]
    refine integral_congr_ae ((unitCoarseTestL2_ae_coe k).mono fun y hy ↦ ?_)
    change ((f x * k y : ℝ) : ℂ) * K (x,y) = (f x : ℂ) * (K (x,y) * G y)
    change G y = (k y : ℂ) at hy
    rw [hy,Complex.ofReal_mul]
    ring
  have hApply := physicalHeatSmoothedKernel_is_integral_kernel ht V G
  have hAfter : (fun x ↦ ∫ y, H (x,y) ∂ν) =ᵐ[ν] fun x ↦ conj (F x) * S (V (S G)) x := by
    filter_upwards [hApply,unitCoarseTestL2_ae_coe f] with x hx hF
    rw [hInner x]
    change F x = (f x : ℂ) at hF
    rw [hF,Complex.conj_ofReal]
    congr 1
  have hEq : (∫ z, H z ∂ν.prod ν) = ⟪S F, V (S G)⟫_ℂ := by
    calc
      _ = ∫ x, ∫ y, H (x,y) ∂ν ∂ν := integral_prod H hI
      _ = ⟪F,S (V (S G))⟫_ℂ := by
        rw [L2.inner_def]
        refine (integral_congr_ae hAfter).trans (integral_congr_ae (.of_forall fun x ↦ ?_))
        change conj (F x) * S (V (S G)) x = ⟪F x,S (V (S G)) x⟫_ℂ
        rw [RCLike.inner_apply,mul_comm]
      _ = _ := (torusFourierHeat_inner_symmetric ht.le _ _).symm
  exact hRe.trans (congrArg Complex.re hEq)

theorem torusFourierHeat_unit_add_apply {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (f : UnitTorusL2) :
    torusFourierHeat s hs (torusFourierHeat t ht f) = torusFourierHeat (s+t) (add_nonneg hs ht) f := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [torusFourierHeat_repr,torusFourierHeat_repr,torusFourierHeat_repr,← mul_assoc]
  congr 1
  rw [torusHeatSymbol,torusHeatSymbol,torusHeatSymbol,← Complex.exp_add]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 850000 in
theorem physicalFullKernelCellPairing_tensorTest_eq_heatPair
    {Ω I : Type*} [Fintype I] {t : ℝ} (ht : 0 < t) (V : Ω → UnitTorusOperator)
    (a : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (p : Ω) :
    physicalFullKernelCellPairing ht V (physicalCoarseTensorTest a f k) univ p =
      ∑ i, a i * (⟪torusFourierHeat t ht.le (unitCoarseTestL2 (f i)),
        V p (torusFourierHeat t ht.le (unitCoarseTestL2 (k i)))⟫_ℂ).re := by
  let ν : Measure UnitTorus := volume
  let K := physicalHeatSmoothedKernel ht (V p)
  have hI (i : I) : Integrable (fun z : UnitTorus × UnitTorus ↦ a i * (f i z.1 * k i z.2 * (K z).re))
      (ν.prod ν) := (continuous_const.mul (((f i).continuous.comp continuous_fst).mul
        ((k i).continuous.comp continuous_snd) |>.mul
          (Complex.continuous_re.comp (continuous_physicalHeatSmoothedKernel ht (V p))))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
  rw [physicalFullKernelCellPairing,univ_prod_univ,Measure.restrict_univ]
  have hEq (z : UnitTorus × UnitTorus) : physicalCoarseTensorTest a f k z * (K z).re =
      ∑ i, a i * (f i z.1 * k i z.2 * (K z).re) := by
    change (∑ i, a i * f i z.1 * k i z.2) * (K z).re = _
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  change (∫ z, physicalCoarseTensorTest a f k z * (K z).re ∂ν.prod ν) = _
  simp_rw [hEq]
  rw [integral_finset_sum _ (fun i _ ↦ hI i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul]
  exact congrArg (a i * ·) (integral_physicalHeatSmoothedKernel_continuousRealPair ht (V p) (f i) (k i))

private theorem unitCoarse_heat_congr {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a = b) (f : UnitTorusL2) :
    torusFourierHeat a ha f = torusFourierHeat b hb f := by
  subst b
  rfl

set_option maxHeartbeats 850000 in
theorem unitCoarseTestL2_subtract_heat_times {t s : ℝ} (ht : 0 ≤ t) (hs : t ≤ s)
    (f : C(UnitTorus, ℝ)) :
    torusFourierHeat t ht (torusFourierHeat (s-t) (sub_nonneg.mpr hs) (unitCoarseTestL2 f)) =
      torusFourierHeat s (ht.trans hs) (unitCoarseTestL2 f) := by
  rw [torusFourierHeat_unit_add_apply]
  exact unitCoarse_heat_congr _ _ (by ring) (unitCoarseTestL2 f)

end FixedMass
