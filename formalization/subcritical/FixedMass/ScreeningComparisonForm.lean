import FixedMass.ScreeningComparisonAlgebra

/-! Local energy of the screened resolvent in the region of comparison. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ComplexConjugate ContDiff ContinuousMap ENNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1500000

def screeningComparisonPotential {Ω : Type*} [MeasurableSpace Ω]
    (U : ScreeningPotentialSection Ω) (sample : Ω) (r : ℝ) : UnitTorusOperator :=
  -U.operator sample + ((2 / r ^ 2 : ℝ) : ℂ) • 1

theorem screeningComparisonPotential_inner_symmetric {Ω : Type*} [MeasurableSpace Ω]
    (U : ScreeningPotentialSection Ω) (sample : Ω) (r : ℝ) (u v : UnitTorusL2) :
    ⟪screeningComparisonPotential U sample r u,v⟫_ℂ =
      ⟪u,screeningComparisonPotential U sample r v⟫_ℂ := by
  simp only [screeningComparisonPotential, ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, inner_add_left, inner_add_right, inner_neg_left,
    inner_neg_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal, U.operator_inner_symmetric]

theorem screeningComparisonPotential_commutes {Ω : Type*} [MeasurableSpace Ω]
    (U : ScreeningPotentialSection Ω) (sample : Ω) (r : ℝ) (χ : C(UnitTorus, ℂ)) (f : UnitTorusL2) :
    screeningComparisonPotential U sample r (torusMultiplication χ f) =
      torusMultiplication χ (screeningComparisonPotential U sample r f) := by
  simp only [screeningComparisonPotential, ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, map_add, map_neg, map_smul,
    U.operator_commutes_cutoff]

/-- The local part alone is coercive after a shift of twice the inverse
square radius, regardless of the size of the potential. -/
theorem screeningComparisonPotential_coercive {Ω : Type*} [MeasurableSpace Ω]
    {m r δ : ℝ} (hm : 0 < m) (hr : 0 < r) (hδ : 0 < δ)
    (U : ScreeningPotentialSection Ω) (sample : Ω)
    (hGap : physicalScreeningGapAt m hm hr δ (U.operator sample)) (u : UnitTorusDomain) :
    ‖(u : UnitTorusL2)‖ ^ 2 ≤ r ^ 2 *
      (⟪(u : UnitTorusL2),boundedPerturbedDomainOperator m (screeningComparisonPotential U sample r) u⟫_ℂ).re := by
  let w := (u : UnitTorusL2)
  let L := freeCorrection m (r ^ 2) hm (pow_pos hr 2)
  let A := screenedOperator m (r ^ 2) hm (pow_pos hr 2) (U.operator sample)
  let B := boundedPerturbedDomainOperator m (screeningComparisonPotential U sample r)
  have hEq : B u = A u - L w + ((2 / r ^ 2 : ℝ) : ℂ) • w := by
    change (bareDomainOperator m) u + (-U.operator sample w + ((2 / r ^ 2 : ℝ) : ℂ) • w) =
      bareDomainOperator m u + L w - U.operator sample w - L w + ((2 / r ^ 2 : ℝ) : ℂ) • w
    abel
  have hLp : (⟪w,L w⟫_ℂ).re ≤ (r ^ 2)⁻¹ * ‖w‖ ^ 2 := by
    refine (re_inner_le_norm (𝕜 := ℂ) w (L w)).trans ?_
    calc
      _ ≤ ‖w‖ * ((r ^ 2)⁻¹ * ‖w‖) := mul_le_mul_of_nonneg_left
        ((L.le_opNorm w).trans (mul_le_mul_of_nonneg_right (freeCorrection_norm_le hm (pow_pos hr 2)) (norm_nonneg _)))
        (norm_nonneg _)
      _ = _ := by ring
  have hA : 0 ≤ (⟪w,A u⟫_ℂ).re := (mul_nonneg (div_nonneg hδ.le (sq_nonneg r)) (sq_nonneg _)).trans (hGap u)
  have hB : ‖w‖ ^ 2 / r ^ 2 ≤ (⟪w,B u⟫_ℂ).re := by
    have hSelf : (⟪w,w⟫_ℂ).re = ‖w‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) w).symm
    rw [hEq,inner_add_right,inner_sub_right,inner_smul_right]
    simp only [Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      hSelf]
    rw [inv_mul_eq_div] at hLp
    rw [show (2 / r ^ 2) * ‖w‖ ^ 2 = 2 * (‖w‖ ^ 2 / r ^ 2) by ring]
    linarith only [hLp,hA]
  change ‖w‖ ^ 2 ≤ r ^ 2 * (⟪w,B u⟫_ℂ).re
  calc
    ‖w‖ ^ 2 = r ^ 2 * (‖w‖ ^ 2 / r ^ 2) := by field_simp [hr.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hB (sq_nonneg r)

private theorem dampingSquareRoot_exponential_shift (ψ : C(UnitTorus, ℝ)) (a : ℝ)
    (u : UnitTorusL2) :
    let d : C(UnitTorus, ℝ) := ⟨fun x => Real.exp (ψ x - a) ^ 2,
      (Real.continuous_exp.comp (ψ.continuous.sub continuous_const)).pow 2⟩
    dampingSquareRoot d u = ((Real.exp (-a) : ℝ) : ℂ) •
      torusMultiplication (unitTorusExponentialWeight ψ) u := by
  intro d
  have hRoot (x : UnitTorus) : Real.sqrt (d x) = Real.exp (-a) * Real.exp (ψ x) := by
    change Real.sqrt (Real.exp (ψ x - a) ^ 2) = _
    rw [Real.sqrt_sq (Real.exp_pos _).le, ← Real.exp_add, show -a + ψ x = ψ x - a by ring]
  apply Lp.ext
  filter_upwards [dampingSquareRoot_coe d u,
    torusMultiplication_coe (unitTorusExponentialWeight ψ) u,
    Lp.coeFn_smul ((Real.exp (-a) : ℝ) : ℂ) (torusMultiplication (unitTorusExponentialWeight ψ) u)] with x hx hy hz
  rw [hx,hz,Pi.smul_apply,smul_eq_mul,hy]
  change (Real.sqrt (d x) : ℂ) * u x = (Real.exp (-a) : ℂ) * ((Real.exp (ψ x) : ℂ) * u x)
  rw [hRoot,Complex.ofReal_mul,mul_assoc]

/-- Screened local energy on an annulus where the solution weight is
bounded from below. The source and nonlocal term carry the same weight. -/
theorem screening_localized_weighted_form_le
    {Ω : Type*} [MeasurableSpace Ω] {m r δ K C a : ℝ}
    (hm : 0 < m) (hr : 0 < r) (hδ : 0 < δ) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (U : ScreeningPotentialSection Ω) (sample : Ω)
    (hGap : physicalScreeningGapAt m hm hr δ (U.operator sample))
    (ψ : C(UnitTorus, ℝ)) (ζ : C(UnitTorus, ℂ))
    (hζ : ContDiff ℝ ∞ (fun x => ζ (torusProjection4 1 x)))
    (hReal : ∀ x, conj (ζ x) = ζ x)
    (hUnit : ∀ x, ‖ζ x‖ ≤ 1) (hJet : ∀ j x, ‖unitCutoffJet ζ j 1 x‖ ≤ K / r)
    {E : Set UnitTorus} (hE : MeasurableSet E)
    (hSep : ∀ x ∈ E, a ≤ ψ x)
    (hSupp : ∀ x ∉ E, ζ x = 0 ∧ ∀ j, unitCutoffJet ζ j 1 x = 0)
    (f : UnitTorusL2) (u : UnitTorusDomain)
    (hEq : screenedOperator m (r ^ 2) hm (pow_pos hr 2) (U.operator sample) u = f)
    (hCorrection :
      let W := torusMultiplication (unitTorusExponentialWeight ψ)
      ‖W (freeCorrection m (r ^ 2) hm (pow_pos hr 2) (u : UnitTorusL2))‖ ≤
        (C / r ^ 2) * ‖W (u : UnitTorusL2)‖) :
    let W := torusMultiplication (unitTorusExponentialWeight ψ)
    let A := boundedPerturbedDomainOperator m (screeningComparisonPotential U sample r)
    r * shiftedFormNorm A (unitDomainCutoff ζ hζ u) ≤
      Real.sqrt (3 + 4 * K ^ 2) * Real.exp (-a) *
        ((1 + C) * ‖W (u : UnitTorusL2)‖ + r ^ 2 * ‖W f‖) := by
  intro W A
  let d : C(UnitTorus, ℝ) := ⟨fun x => Real.exp (ψ x - a) ^ 2,
    (Real.continuous_exp.comp (ψ.continuous.sub continuous_const)).pow 2⟩
  let L := freeCorrection m (r ^ 2) hm (pow_pos hr 2)
  let V := -U.operator sample
  let w := (u : UnitTorusL2)
  have hRoot (x : UnitTorus) : Real.sqrt (d x) = Real.exp (ψ x - a) := Real.sqrt_sq (Real.exp_pos _).le
  have hSmall (x : UnitTorus) (hx : x ∈ E) : 1 ≤ Real.sqrt (d x) := by
    rw [hRoot]
    exact Real.one_le_exp_iff.mpr (sub_nonneg.mpr (hSep x hx))
  have hD (x : UnitTorus) : ‖ζ x‖ ≤ Real.sqrt (d x) := by
    by_cases hx : x ∈ E
    · exact (hUnit x).trans (hSmall x hx)
    · rw [(hSupp x hx).1,norm_zero]
      exact Real.sqrt_nonneg _
  have hD' (j : Fin 4) (x : UnitTorus) : ‖unitCutoffJet ζ j 1 x‖ ≤ (K / r) * Real.sqrt (d x) := by
    by_cases hx : x ∈ E
    · exact (hJet j x).trans (le_mul_of_one_le_right (div_nonneg hK hr.le) (hSmall x hx))
    · rw [(hSupp x hx).2 j,norm_zero]
      exact mul_nonneg (div_nonneg hK hr.le) (Real.sqrt_nonneg _)
  have hV (p q : UnitTorusL2) : ⟪V p,q⟫_ℂ = ⟪p,V q⟫_ℂ := by
    simp only [V,ContinuousLinearMap.neg_apply,inner_neg_left,inner_neg_right,U.operator_inner_symmetric]
  have hComm (p : UnitTorusL2) : V (torusMultiplication ζ p) = torusMultiplication ζ (V p) := by
    simp only [V,ContinuousLinearMap.neg_apply,map_neg,U.operator_commutes_cutoff]
  have hR : boundedPerturbedDomainOperator m (V - Complex.I • localDamping 0 0 (dampingSquareRoot d)) u = f - L w := by
    rw [← hEq]
    change bareDomainOperator m u + (-U.operator sample w - Complex.I • localDamping 0 0 (dampingSquareRoot d) w) =
      bareDomainOperator m u + L w - U.operator sample w - L w
    simp only [localDamping,Complex.ofReal_zero,zero_smul,add_zero,sub_zero,
      ContinuousLinearMap.zero_apply,smul_zero]
    abel
  have h := scaled_physical_localized_reference_form_le m V hV ζ hζ hReal hComm d 0 0 hr
    (show (0 : ℝ) ≤ 2 by norm_num) hK (screeningComparisonPotential_coercive hm hr hδ U sample hGap)
    hD hUnit hD' hE (fun x hx => (hSupp x hx).1) u (f - L w) hR
  rw [dampingSquareRoot_exponential_shift ψ a, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le] at h
  have hSource : ‖restrictedTorusL2 E hE (f - L w)‖ ≤
      Real.exp (-a) * (‖W f‖ + (C / r ^ 2) * ‖W w‖) := by
    refine (norm_restricted_le_of_exponentialWeight ψ hE hSep _).trans
      (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    change ‖W (f - L w)‖ ≤ _
    rw [map_sub]
    exact (norm_sub_le _ _).trans (add_le_add_left hCorrection _)
  refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_mul_of_nonneg_left hSource (sq_nonneg r)) _) (Real.sqrt_nonneg _)).trans_eq ?_)
  dsimp only [W,w]
  rw [show 1 + (2 : ℝ) + 4 * K ^ 2 = 3 + 4 * K ^ 2 by ring]
  field_simp [hr.ne']
  ring

end FixedMass
