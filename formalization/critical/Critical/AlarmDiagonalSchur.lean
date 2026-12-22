import Critical.DecayMatrixCost
import FixedMass.ScreeningCorrectionWeighted

/-! Matrix-frequency extension of FixedMass.ScreeningCorrectionSchur and
FixedMass.ScreeningCorrectionWeighted. The moment input is the physical
matrix convolution obtained by finite differences on the lattice. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ComplexConjugate ENNReal InnerProductSpace FixedMass

noncomputable section
namespace Critical.Shield.Alarm.Diag
open FixedMass Modes Decay.MatrixLine

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 750000

private theorem torus_integral_le_of_secondMoment {r B M : ℝ} (hr : 0 < r)
    (z : UnitTorus) (F : UnitTorus → ℝ) (hF : Continuous F)
    (hF₀ : ∀ x, 0 ≤ F x) (hB : 0 ≤ B)
    (hNear : ∀ x, F x ≤ B / r ^ 6)
    (hFar : (∫ x, F x * dist x z ^ 2) ≤ M) :
    (∫ x, F x) ≤ (16 * B + M) / r ^ 2 := by
  let μ : Measure UnitTorus := volume
  let E := Metric.closedBall z r
  have hE : MeasurableSet E := Metric.isClosed_closedBall.measurableSet
  have hFᵢ : Integrable F μ := hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hM : Continuous (fun x : UnitTorus => F x * dist x z ^ 2) :=
    hF.mul ((continuous_dist.comp (continuous_id.prodMk continuous_const)).pow 2)
  have hMᵢ : Integrable (fun x : UnitTorus => F x * dist x z ^ 2) μ :=
    hM.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hNear' : (∫ x in E, F x ∂μ) ≤ 16 * B / r ^ 2 := by
    have hVol : μ.real E ≤ (2 * r) ^ 4 := by
      rw [Measure.real_def]
      exact (ENNReal.toReal_le_of_le_ofReal (by positivity) (unitTorus_volume_closedBall_le z hr.le))
    have hLe : (∫ x in E, F x ∂μ) ≤ ∫ _ in E, B / r ^ 6 ∂μ :=
      integral_mono hFᵢ.integrableOn (integrable_const _) hNear
    rw [setIntegral_const, smul_eq_mul] at hLe
    refine (hLe.trans (mul_le_mul_of_nonneg_right hVol (by positivity))).trans_eq ?_
    field_simp [hr.ne']
    ring
  have hFar' : (∫ x in Eᶜ, F x ∂μ) ≤ M / r ^ 2 := by
    have hNorm : (∫ x in Eᶜ, F x ∂μ) ≤ ∫ x in Eᶜ, (F x * dist x z ^ 2) / r ^ 2 ∂μ := by
      apply setIntegral_mono_on hFᵢ.integrableOn (hMᵢ.div_const _).integrableOn hE.compl
      intro x hx
      have hR : r ≤ dist x z := le_of_lt (lt_of_not_ge (fun h => hx (Metric.mem_closedBall.mpr h)))
      exact (le_div_iff₀ (pow_pos hr 2)).2
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hR 2) (hF₀ x))
    rw [integral_div] at hNorm
    have hI : (∫ x in Eᶜ, F x * dist x z ^ 2 ∂μ) ≤ ∫ x, F x * dist x z ^ 2 ∂μ :=
      integral_mono_measure Measure.restrict_le_self
        (.of_forall fun x => mul_nonneg (hF₀ x) (sq_nonneg _)) hMᵢ
    exact hNorm.trans (div_le_div_of_nonneg_right (hI.trans hFar) (sq_nonneg r))
  rw [← integral_add_compl hE hFᵢ, add_div]
  exact add_le_add hNear' hFar'

/-- Row and column absolute integrals with a fixed exponential weight
are bounded by a constant times the inverse square of the radius. -/
theorem matrix_schur :
    ∃ β C : ℝ, 0 < β ∧ 0 ≤ C ∧ ∀ {g : KineticMatrix}, matrixCube g (1/8) → ∀ {r : ℝ}, 0 < r → r ≤ 1 → 2 * Real.pi * r ≤ 1 →
      (∀ x : UnitTorus, (∫ y : UnitTorus, ‖convolution g (r ^ 2) (x,y)‖ *
        Real.exp (β * (dist x y / r))) ≤ C / r ^ 2) ∧
      (∀ y : UnitTorus, (∫ x : UnitTorus, ‖convolution g (r ^ 2) (x,y)‖ *
        Real.exp (β * (dist x y / r))) ≤ C / r ^ 2) := by
  obtain ⟨B,γ,hB,hγ,hExp⟩ := exponential
  obtain ⟨η,M,hη,hM,hMoment⟩ := second_moment
  let β := min γ η
  refine ⟨β, 16 * B + M, lt_min hγ hη, by positivity, ?_⟩
  intro g hg r hr hr₁ hStep
  let K := convolution g (r ^ 2)
  let F (z : UnitTorus × UnitTorus) := ‖K z‖ * Real.exp (β * (dist z.1 z.2 / r))
  let G (z : UnitTorus × UnitTorus) := ‖K z‖ * dist z.1 z.2 ^ 2 *
    Real.exp (η * (dist z.1 z.2 / r))
  have hK : Continuous K := continuous_convolution hg (pow_pos hr 2)
  have hFc : Continuous F := hK.norm.mul
    (Real.continuous_exp.comp (continuous_const.mul (continuous_dist.div_const _)))
  have hGc : Continuous G := (hK.norm.mul (continuous_dist.pow 2)).mul
    (Real.continuous_exp.comp (continuous_const.mul (continuous_dist.div_const _)))
  have hF₀ (z : UnitTorus × UnitTorus) : 0 ≤ F z := mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  have hF' (x y : UnitTorus) : F (x,y) ≤ B / r ^ 6 := by
    refine (mul_le_mul_of_nonneg_right (hExp hg hr hr₁ hStep x y) (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, ← Real.exp_add, ← add_mul]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith only [min_le_left γ η]) (by positivity)))
  have hComp (x y : UnitTorus) : F (x,y) * dist x y ^ 2 ≤ G (x,y) := by
    dsimp only [F,G,Prod.fst,Prod.snd]
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (min_le_right γ η) (by positivity))) (by positivity)
  obtain ⟨hRow,hCol⟩ := hMoment hg hr hr₁ hStep
  constructor
  · intro x
    let e : UnitTorus → UnitTorus × UnitTorus := fun y => (x,y)
    have he : Continuous e := continuous_const.prodMk continuous_id
    refine torus_integral_le_of_secondMoment hr x (F ∘ e) (hFc.comp he)
      (fun y => hF₀ (e y)) hB (hF' x) ?_
    have hFc' : Continuous (fun y : UnitTorus => F (e y) * dist y x ^ 2) :=
      (hFc.comp he).mul ((continuous_dist.comp (continuous_id.prodMk continuous_const)).pow 2)
    have hFi' : Integrable (fun y : UnitTorus => F (e y) * dist y x ^ 2) volume :=
      hFc'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hGi : Integrable (G ∘ e) (volume : Measure UnitTorus) :=
      (hGc.comp he).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact (integral_mono hFi' hGi (fun y => by simpa only [e,Function.comp_apply,dist_comm y x] using hComp x y)).trans (hRow x)
  · intro y
    let e : UnitTorus → UnitTorus × UnitTorus := fun x => (x,y)
    have he : Continuous e := continuous_id.prodMk continuous_const
    refine torus_integral_le_of_secondMoment hr y (F ∘ e) (hFc.comp he)
      (fun x => hF₀ (e x)) hB (fun x => hF' x y) ?_
    have hFc' : Continuous (fun x : UnitTorus => F (e x) * dist x y ^ 2) :=
      (hFc.comp he).mul ((continuous_dist.comp (continuous_id.prodMk continuous_const)).pow 2)
    have hFi' : Integrable (fun x : UnitTorus => F (e x) * dist x y ^ 2) volume :=
      hFc'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hGi : Integrable (G ∘ e) (volume : Measure UnitTorus) :=
      (hGc.comp he).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact (integral_mono hFi' hGi (fun x => hComp x y)).trans (hCol y)


private theorem unitTorusExponentialWeight_neg_mul_self (ψ : C(UnitTorus, ℝ)) :
    unitTorusExponentialWeight (-ψ) * unitTorusExponentialWeight ψ = 1 := by
  ext x
  change (Real.exp (-ψ x) : ℂ) * (Real.exp (ψ x) : ℂ) = 1
  rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]

/-- A weight with sufficiently small metric variation preserves the
physical inverse-square scale of the free-correction operator. -/
theorem weighted :
    ∃ β C : ℝ, 0 < β ∧ 0 ≤ C ∧ ∀ {g : KineticMatrix} (hg : matrixCube g (1/8)), ∀ {r : ℝ} (_hr : 0 < r), r ≤ 1 → 2 * Real.pi * r ≤ 1 →
      ∀ ψ : C(UnitTorus, ℝ),
      (∀ x y, ψ x - ψ y ≤ β * (dist x y / r)) → ∀ u : UnitTorusL2,
      let W := torusMultiplication (unitTorusExponentialWeight ψ)
      ‖W (Screen.corr (matrixHeat g hg) (r^2) u)‖ ≤ (C / r ^ 2) * ‖W u‖ := by
  obtain ⟨β,C,hβ,hC,hSchur⟩ := matrix_schur
  refine ⟨β,C,hβ,hC,?_⟩
  intro g hg r hr hr₁ hStep ψ hψ u W
  let L := Screen.corr (matrixHeat g hg) (r^2)
  let v := W (L u)
  let K := convolution g (r ^ 2)
  let Q (z : UnitTorus × UnitTorus) := ‖K z‖ * Real.exp (β * (dist z.1 z.2 / r))
  have hK : Continuous K := continuous_convolution hg (pow_pos hr 2)
  have hQ : Continuous Q := hK.norm.mul
    (Real.continuous_exp.comp (continuous_const.mul (continuous_dist.div_const _)))
  obtain ⟨D,hD⟩ := isCompact_univ.exists_bound_of_continuousOn hQ.continuousOn
  have hDom (z : UnitTorus × UnitTorus) : ‖K z‖ * Real.exp (-((-ψ) z.1 + ψ z.2)) ≤ Q z := by
    have h := hψ z.1 z.2
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (norm_nonneg _)
    rw [ContinuousMap.neg_apply, neg_add_rev, neg_neg, add_comm, ← sub_eq_add_neg]
    exact h
  obtain ⟨hRow,hCol⟩ := hSchur hg hr hr₁ hStep
  have h := norm_integral_torusKernel_weighted_pair_le_of_schur hK.measurable hQ.measurable
    (div_nonneg hC (sq_nonneg r)) (fun z => (Real.le_norm_self _).trans (hD z (mem_univ _)))
    (-ψ) ψ hDom hRow hCol u (W v)
  rw [← boundedIntegralKernelOperator_inner hK.measurable
    (tsum_nonneg fun k => (correctionSymbol_pos (pow_pos hr 2) (positive hg k)).le)
    (convolution_norm_le hg (pow_pos hr 2)) u (W v),
    ← operator_eq hg (pow_pos hr 2)] at h
  have hW (a b : UnitTorusL2) : ⟪a,W b⟫_ℂ = ⟪W a,b⟫_ℂ :=
    torusMultiplication_symmetric _ (fun x => Complex.conj_ofReal (Real.exp (ψ x))) a b
  rw [← hW] at h
  have hInv : torusMultiplication (unitTorusExponentialWeight (-ψ)) (W v) = v := by
    change ((torusMultiplication (unitTorusExponentialWeight (-ψ))) *
      torusMultiplication (unitTorusExponentialWeight ψ)) v = v
    rw [torusMultiplication_mul_eq, unitTorusExponentialWeight_neg_mul_self]
    apply Lp.ext
    filter_upwards [torusMultiplication_coe (1 : C(UnitTorus, ℂ)) v] with x hx
    simpa only [ContinuousMap.one_apply, one_mul] using hx
  rw [hInv] at h
  change ‖⟪v,v⟫_ℂ‖ ≤ (C / r ^ 2) * ‖v‖ * ‖W u‖ at h
  rw [← inner_self_re_eq_norm, inner_self_eq_norm_sq, pow_two, mul_right_comm (C / r ^ 2)] at h
  change ‖v‖ ≤ (C / r ^ 2) * ‖W u‖
  by_cases hv : ‖v‖ = 0
  · rw [hv]
    positivity
  · exact le_of_mul_le_mul_right h (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv))

end Critical.Shield.Alarm.Diag
