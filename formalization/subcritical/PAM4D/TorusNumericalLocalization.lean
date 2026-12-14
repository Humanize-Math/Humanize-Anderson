import PAM4D.TorusNumericalParametrix
import PAM4D.SmoothCutoffFourier
import PAM4D.TorusResidualProbability
import PAM4D.BoundedKernelFamily

/-! Temporal localization of the finite numerical parametrix formed
from an actual Green line. -/

open Filter Function MeasureTheory Polynomial Set
open scoped BigOperators ENNReal Polynomial FourierTransform Topology

noncomputable section

namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]

def torusNumericalParametrixOnGreen (N : ℕ) (G : PhysicalTorusOperator L) (v : ℝ)
    (U : (PhysicalTorusOperator L)[X]) : PhysicalTorusOperator L :=
  let H := 1 + finiteVertex N (U * C G) 1
  G.comp (evalRealOperatorPolynomial v (retainedPolynomial N H))

@[simp] theorem torusNumericalParametrixOnGreen_freeResolvent (N : ℕ)
    (m : ℂ) (hm : 0 < m.re) (v : ℝ) (U : (PhysicalTorusOperator L)[X]) :
    torusNumericalParametrixOnGreen N (torusFreeResolvent m hm) v U =
      torusNumericalParametrix N m hm v U := rfl

theorem torusNumericalParametrixOnGreen_eq_sum (N : ℕ) (G : PhysicalTorusOperator L) (v : ℝ)
    (U : (PhysicalTorusOperator L)[X]) :
    torusNumericalParametrixOnGreen N G v U =
      G * ∑ j ∈ Finset.range (N+1), v^j • (1 + finiteVertex N (U * C G) 1).coeff j := by
  simp only [torusNumericalParametrixOnGreen, retainedPolynomial, map_sum,
    evalRealOperatorPolynomial_monomial]
  rfl

section Polynomial

variable {Ω R : Type*} [MeasurableSpace Ω] [NormedRing R]

private theorem coeff_mul_stronglyMeasurable'
    {U V : Ω → R[X]} (hU : ∀ j, StronglyMeasurable (fun ω => (U ω).coeff j))
    (hV : ∀ j, StronglyMeasurable (fun ω => (V ω).coeff j)) (j : ℕ) :
    StronglyMeasurable (fun ω => (U ω * V ω).coeff j) := by
  simp only [coeff_mul]
  exact (Finset.antidiagonal j).stronglyMeasurable_sum (fun p _ => (hU p.1).mul (hV p.2))

private theorem coeff_C_stronglyMeasurable' {G : Ω → R} (hG : StronglyMeasurable G) (j : ℕ) :
    StronglyMeasurable (fun ω => (C (G ω)).coeff j) := by
  by_cases hj : j = 0
  · simpa only [hj, coeff_C_zero] using hG
  · simp only [coeff_C, if_neg hj]
    exact stronglyMeasurable_const

private theorem coeff_geometric_stronglyMeasurable' (N : ℕ) {U : Ω → R[X]}
    (hU : ∀ j, StronglyMeasurable (fun ω => (U ω).coeff j)) (j : ℕ) :
    StronglyMeasurable (fun ω => (1 + finiteVertex N (U ω) 1).coeff j) := by
  have hPow (q d : ℕ) : StronglyMeasurable (fun ω => (U ω ^ q).coeff d) := by
    induction q generalizing d with
    | zero => simp only [pow_zero]; exact stronglyMeasurable_const
    | succ q ih =>
      simp only [pow_succ]
      exact coeff_mul_stronglyMeasurable' ih hU d
  simp only [finiteVertex_eq_sum, mul_one, coeff_add, finset_sum_coeff]
  exact stronglyMeasurable_const.add ((Finset.range N).stronglyMeasurable_sum
    fun q _ => coeff_mul_stronglyMeasurable' (hPow q) hU j)

private def BoundedCoefficients (U : Ω → R[X]) : Prop :=
  ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ ω, ‖(U ω).coeff j‖ ≤ B

omit [MeasurableSpace Ω] in
private theorem BoundedCoefficients.mul {U V : Ω → R[X]}
    (hU : BoundedCoefficients U) (hV : BoundedCoefficients V) :
    BoundedCoefficients (fun ω => U ω * V ω) := by
  intro j
  choose A hA hU' using hU
  choose B hB hV' using hV
  refine ⟨∑ p ∈ Finset.antidiagonal j, A p.1 * B p.2,
    Finset.sum_nonneg fun p _ => mul_nonneg (hA _) (hB _),fun ω => ?_⟩
  rw [coeff_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  exact (norm_mul_le _ _).trans (mul_le_mul (hU' _ _) (hV' _ _) (norm_nonneg _) (hA _))

omit [MeasurableSpace Ω] in
private theorem BoundedCoefficients.const (U : R[X]) :
    BoundedCoefficients (fun _ : Ω => U) :=
  fun j => ⟨‖U.coeff j‖,norm_nonneg _,fun _ => le_rfl⟩

omit [MeasurableSpace Ω] in
private theorem BoundedCoefficients.C {G : Ω → R} {A : ℝ} (hA : 0 ≤ A) (hG : ∀ ω, ‖G ω‖ ≤ A) :
    BoundedCoefficients (fun ω => C (G ω)) := by
  intro j
  refine ⟨A,hA,fun ω => ?_⟩
  by_cases hj : j = 0
  · simpa only [hj, coeff_C_zero] using hG ω
  · simpa only [coeff_C, if_neg hj, norm_zero] using hA

omit [MeasurableSpace Ω] in
private theorem BoundedCoefficients.geometric (N : ℕ) {U : Ω → R[X]}
    (hU : BoundedCoefficients U) : BoundedCoefficients (fun ω => 1 + finiteVertex N (U ω) 1) := by
  have hPow (q : ℕ) : BoundedCoefficients (fun ω => U ω ^ q) := by
    induction q with
    | zero => simp only [pow_zero]; exact BoundedCoefficients.const 1
    | succ q ih => simp only [pow_succ]; exact ih.mul hU
  intro j
  have hBound (q : ℕ) := (hPow q).mul hU j
  choose B hB hB' using hBound
  refine ⟨‖(1 : R[X]).coeff j‖ + ∑ q ∈ Finset.range N, B q,
    add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun q _ => hB q),fun ω => ?_⟩
  simp only [finiteVertex_eq_sum, mul_one, coeff_add, finset_sum_coeff]
  refine (norm_add_le _ _).trans (add_le_add_left ((norm_sum_le _ _).trans ?_) _)
  exact Finset.sum_le_sum fun q _ => hB' q ω

end Polynomial

theorem torusNumericalParametrixOnGreen_stronglyMeasurable {Ω : Type*} [MeasurableSpace Ω]
    (N : ℕ) (v : ℝ) {G : Ω → PhysicalTorusOperator L} (hG : StronglyMeasurable G)
    {U : Ω → (PhysicalTorusOperator L)[X]}
    (hU : ∀ j, StronglyMeasurable (fun ω => (U ω).coeff j)) :
    StronglyMeasurable (fun ω => torusNumericalParametrixOnGreen N (G ω) v (U ω)) := by
  simp_rw [torusNumericalParametrixOnGreen_eq_sum]
  exact hG.mul ((Finset.range (N+1)).stronglyMeasurable_sum fun j _ =>
    (coeff_geometric_stronglyMeasurable' N
      (coeff_mul_stronglyMeasurable' hU (coeff_C_stronglyMeasurable' hG)) j).const_smul (v^j))

private theorem torusNumericalAngularInvBracket_nonneg (τ : ℝ) : 0 ≤ angularTimeInvBracket τ :=
  inv_nonneg.mpr (Real.sqrt_nonneg _)

private theorem torusNumericalAngularInvBracket_le_one (τ : ℝ) : angularTimeInvBracket τ ≤ 1 := by
  apply inv_le_one_of_one_le₀
  unfold angularTimeBracket
  simpa only [Real.sqrt_one] using
    Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + τ ^ 2 by linarith [sq_nonneg τ])

/-- Uniform operator decay along any sector line whose genuine free
Green map has inverse-temporal-bracket decay. The polynomial
coefficients may vary with the mass along the line. -/
theorem torusNumericalParametrixOnGreen_norm_bound (N : ℕ) (v : ℝ)
    {G : ℝ → PhysicalTorusOperator L} {A : ℝ} (hA : 0 ≤ A)
    (hG : ∀ τ, ‖G τ‖ ≤ A * angularTimeInvBracket τ)
    {U : ℝ → (PhysicalTorusOperator L)[X]}
    (hU : ∀ j, ∃ B : ℝ, 0 ≤ B ∧ ∀ τ, ‖(U τ).coeff j‖ ≤ B) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ τ,
      ‖torusNumericalParametrixOnGreen N (G τ) v (U τ)‖ ≤ B * angularTimeInvBracket τ := by
  have hG₀ (τ : ℝ) : ‖G τ‖ ≤ A :=
    (hG τ).trans (mul_le_of_le_one_right hA (torusNumericalAngularInvBracket_le_one τ))
  have hU₀ : BoundedCoefficients U := hU
  have hH := (hU₀.mul (BoundedCoefficients.C hA hG₀)).geometric N
  choose B hB hCoeff using hH
  let D := ∑ j ∈ Finset.range (N+1), |v|^j * B j
  have hD : 0 ≤ D := Finset.sum_nonneg fun j _ => mul_nonneg (pow_nonneg (abs_nonneg _) _) (hB j)
  refine ⟨A*D,mul_nonneg hA hD,fun τ => ?_⟩
  rw [torusNumericalParametrixOnGreen_eq_sum]
  have hFinite : ‖∑ j ∈ Finset.range (N+1), v^j •
      (1 + finiteVertex N (U τ * C (G τ)) 1).coeff j‖ ≤ D := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    let V : PhysicalTorusOperator L := (1 + finiteVertex N (U τ * C (G τ)) 1).coeff j
    change ‖v^j • V‖ ≤ |v|^j * B j
    refine (norm_smul_le (v^j) V).trans ?_
    simp only [norm_pow, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hCoeff j τ) (pow_nonneg (abs_nonneg _) _)
  refine ((norm_mul_le _ _).trans
    (mul_le_mul (hG τ) hFinite (norm_nonneg _) (mul_nonneg hA (torusNumericalAngularInvBracket_nonneg τ)))).trans_eq ?_
  ring

def torusNumericalLaplaceCutoff (χ : ℝ → ℂ) (τ : ℝ) : ℂ :=
    angularFourier (fun t : ℝ => Complex.exp (t : ℂ) * χ t) τ

private theorem torusNumericalLaplaceCutoff_eq' (χ : ℝ → ℂ) :
    torusNumericalLaplaceCutoff χ = angularFourier (fun t : ℝ => χ t * Complex.exp (t : ℂ)) := by
  unfold torusNumericalLaplaceCutoff
  rw [show (fun t : ℝ => Complex.exp (t : ℂ) * χ t) =
    (fun t : ℝ => χ t * Complex.exp (t : ℂ)) from funext fun _ => mul_comm _ _]

def torusNumericalSpatialH5 (N : ℕ) (hL : 1 ≤ L) (v : ℝ)
    (G : ℝ → PhysicalTorusOperator L) (U : ℝ → (PhysicalTorusOperator L)[X]) (τ : ℝ) :
    TorusOperatorH5 :=
  torusOperatorKernelH5 hL (torusNumericalParametrixOnGreen N (G τ) v (U τ))

def torusNumericalLocalizedH7Coord (N : ℕ) (hL : 1 ≤ L) (v : ℝ) (χ : ℝ → ℂ)
    (G : ℝ → PhysicalTorusOperator L) (U : ℝ → (PhysicalTorusOperator L)[X])
    (z : TorusResidualFrequency) : ℂ :=
  torusLocalizedResidualH7Coord L (torusNumericalLaplaceCutoff χ) (torusNumericalSpatialH5 N hL v G U) z

private theorem torusNumericalAngularInvBracket_stronglyMeasurable :
    StronglyMeasurable angularTimeInvBracket := by
  have hC : Continuous angularTimeInvBracket := by
    unfold angularTimeInvBracket angularTimeBracket
    exact ((continuous_const.add (continuous_id.pow 2)).sqrt.inv₀
      fun τ => (Real.sqrt_pos.mpr (by positivity : 0 < 1 + τ ^ 2)).ne')
  exact hC.stronglyMeasurable

private theorem torusNumericalAngularInvBracket_sq_integrable :
    Integrable (fun τ => angularTimeInvBracket τ ^ 2) := by
  have h (τ : ℝ) : angularTimeInvBracket τ ^ 2 = (1 + τ ^ 2)⁻¹ := by
    rw [angularTimeInvBracket, angularTimeBracket, inv_pow, Real.sq_sqrt (by positivity)]
  simpa only [h] using integrable_inv_one_add_sq

theorem torusNumericalSpatialH5_weighted_integrable (N : ℕ) (hL : 1 ≤ L) (v : ℝ)
    {G : ℝ → PhysicalTorusOperator L} (hGs : StronglyMeasurable G) {A : ℝ}
    (hA : 0 ≤ A) (hG : ∀ τ, ‖G τ‖ ≤ A * angularTimeInvBracket τ)
    {U : ℝ → (PhysicalTorusOperator L)[X]} (hUs : ∀ j, StronglyMeasurable (fun τ => (U τ).coeff j))
    (hU : ∀ j, ∃ B : ℝ, 0 ≤ B ∧ ∀ τ, ‖(U τ).coeff j‖ ≤ B) :
    StronglyMeasurable (torusNumericalSpatialH5 N hL v G U) ∧
      Integrable (fun τ => angularTimeInvBracket τ * ‖torusNumericalSpatialH5 N hL v G U τ‖) := by
  let F := torusNumericalSpatialH5 N hL v G U
  have hF : StronglyMeasurable F := (continuous_torusOperatorKernelH5 hL).comp_stronglyMeasurable
    (torusNumericalParametrixOnGreen_stronglyMeasurable N v hGs hUs)
  refine ⟨hF,?_⟩
  obtain ⟨B,hB,hP⟩ := torusNumericalParametrixOnGreen_norm_bound N v hA hG hU
  obtain ⟨D,hD,hNorm⟩ := torusOperatorKernelH5_norm_le
  refine (torusNumericalAngularInvBracket_sq_integrable.const_mul (D * L^2 * B)).mono'
    (torusNumericalAngularInvBracket_stronglyMeasurable.mul hF.norm).aestronglyMeasurable
    (.of_forall fun τ => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (torusNumericalAngularInvBracket_nonneg τ) (norm_nonneg _))]
  refine (mul_le_mul_of_nonneg_left ((hNorm L hL _).trans
      (mul_le_mul_of_nonneg_left (hP τ) (mul_nonneg hD (sq_nonneg _))))
    (torusNumericalAngularInvBracket_nonneg τ)).trans_eq ?_
  ring

/-- The localized numerical distribution is an actual compact H⁻⁷
Fourier element for every fixed sample with these line bounds. -/
theorem torusNumericalLocalizedH7_memLp (N : ℕ) (hL : 1 ≤ L) (v : ℝ)
    {χ : ℝ → ℂ} (hχ : ContDiff ℝ 1 χ) (hχs : HasCompactSupport χ)
    {G : ℝ → PhysicalTorusOperator L} (hGs : StronglyMeasurable G) {A : ℝ}
    (hA : 0 ≤ A) (hG : ∀ τ, ‖G τ‖ ≤ A * angularTimeInvBracket τ)
    {U : ℝ → (PhysicalTorusOperator L)[X]} (hUs : ∀ j, StronglyMeasurable (fun τ => (U τ).coeff j))
    (hU : ∀ j, ∃ B : ℝ, 0 ≤ B ∧ ∀ τ, ‖(U τ).coeff j‖ ≤ B) :
    MemLp (torusNumericalLocalizedH7Coord N hL v χ G U) 2 torusResidualFrequencyMeasure := by
  obtain ⟨B,hB,_,ha,hSharp⟩ := angularFourier_laplaceTimeCutoff_bound hχ hχs
  obtain ⟨hF,hI⟩ := torusNumericalSpatialH5_weighted_integrable N hL v hGs hA hG hUs hU
  have hCut : ∀ τ, angularTimeBracket τ * ‖torusNumericalLaplaceCutoff χ τ‖ ≤ B := by
    simpa only [torusNumericalLaplaceCutoff_eq'] using hSharp
  have hMeas : StronglyMeasurable (torusNumericalLaplaceCutoff χ) := by
    simpa only [torusNumericalLaplaceCutoff_eq'] using ha
  exact torusLocalizedResidualH7_memLp L hMeas hF hB hCut hI

set_option maxHeartbeats 550000 in
theorem torusNumericalLocalizedH7_joint_measurable {Ω : Type*} [MeasurableSpace Ω]
    (N : ℕ) (hL : 1 ≤ L) (v : ℝ) {χ : ℝ → ℂ} (hχ : ContDiff ℝ 1 χ) (hχs : HasCompactSupport χ)
    {G : Ω × ℝ → PhysicalTorusOperator L} (hG : StronglyMeasurable G)
    {U : Ω × ℝ → (PhysicalTorusOperator L)[X]} (hU : ∀ j, StronglyMeasurable (fun z => (U z).coeff j)) :
    Measurable (fun z : Ω × TorusResidualFrequency =>
      torusNumericalLocalizedH7Coord N hL v χ (fun τ => G (z.1,τ)) (fun τ => U (z.1,τ)) z.2) := by
  obtain ⟨_,_,_,ha,_⟩ := angularFourier_laplaceTimeCutoff_bound hχ hχs
  have hMeas : StronglyMeasurable (torusNumericalLaplaceCutoff χ) := by
    simpa only [torusNumericalLaplaceCutoff_eq'] using ha
  let J (z : Ω × ℝ) := torusNumericalParametrixOnGreen N (G z) v (U z)
  let F (z : Ω × ℝ) := torusOperatorKernelH5 hL (J z)
  have hJ : StronglyMeasurable J := torusNumericalParametrixOnGreen_stronglyMeasurable N v hG hU
  have hF : StronglyMeasurable F := (continuous_torusOperatorKernelH5 hL).comp_stronglyMeasurable hJ
  change Measurable (fun z : Ω × TorusResidualFrequency =>
    torusLocalizedResidualH7Coord L (torusNumericalLaplaceCutoff χ) (fun τ => F (z.1,τ)) z.2)
  exact localizedRandomKernel_measurable L hMeas hF

theorem torusNumericalLocalizedH7Element_family_measurable {Ω : Type*} [MeasurableSpace Ω]
    (N : ℕ) (hL : 1 ≤ L) (v : ℝ) {χ : ℝ → ℂ} (hχ : ContDiff ℝ 1 χ) (hχs : HasCompactSupport χ)
    {G : Ω × ℝ → PhysicalTorusOperator L} (hG : StronglyMeasurable G)
    {U : Ω × ℝ → (PhysicalTorusOperator L)[X]} (hU : ∀ j, StronglyMeasurable (fun z => (U z).coeff j))
    (hMem : ∀ ω, MemLp (torusNumericalLocalizedH7Coord N hL v χ
      (fun τ => G (ω,τ)) (fun τ => U (ω,τ))) 2 torusResidualFrequencyMeasure) :
    @Measurable Ω (Lp ℂ 2 torusResidualFrequencyMeasure) _ (borel _)
      (fun ω => (hMem ω).toLp (torusNumericalLocalizedH7Coord N hL v χ
        (fun τ => G (ω,τ)) (fun τ => U (ω,τ)))) := by
  letI : MeasurableSpace (Lp ℂ 2 torusResidualFrequencyMeasure) := borel _
  letI : BorelSpace (Lp ℂ 2 torusResidualFrequencyMeasure) := ⟨rfl⟩
  letI : SFinite torusResidualFrequencyMeasure := by unfold torusResidualFrequencyMeasure; infer_instance
  exact complexKernelLp_measurable
    (torusNumericalLocalizedH7_joint_measurable N hL v hχ hχs hG hU) hMem

theorem torusPotentialPolynomial_coeff_stronglyMeasurable {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → PhysicalTorusOperator L} (hX : StronglyMeasurable X) (Q : Finset ℕ)
    {B : ℕ → Ω → PhysicalTorusOperator L} (hB : ∀ q ∈ Q, StronglyMeasurable (B q))
    (j : ℕ) :
    StronglyMeasurable (fun ω => (torusPotentialPolynomial (X ω) Q (fun q => B q ω)).coeff j) := by
  simp only [torusPotentialPolynomial, coeff_sub, finset_sum_coeff, coeff_monomial]
  apply StronglyMeasurable.sub
  · by_cases h : 1 = j
    · simpa only [if_pos h] using hX
    · simp only [if_neg h]
      exact stronglyMeasurable_const
  · apply Finset.stronglyMeasurable_sum
    intro q hq
    by_cases h : 2*q = j
    · simpa only [if_pos h] using hB q hq
    · simp only [if_neg h]
      exact stronglyMeasurable_const

theorem torusPotentialPolynomial_coeff_uniform_bound
    (X : PhysicalTorusOperator L) (Q : Finset ℕ)
    {B : ℕ → ℝ → PhysicalTorusOperator L} {M : ℕ → ℝ}
    (hM : ∀ q ∈ Q, 0 ≤ M q) (hB : ∀ q ∈ Q, ∀ τ, ‖B q τ‖ ≤ M q) :
    ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ τ, ‖(torusPotentialPolynomial X Q (fun q => B q τ)).coeff j‖ ≤ C := by
  intro j
  refine ⟨‖X‖ + ∑ q ∈ Q, M q,add_nonneg (norm_nonneg _) (Finset.sum_nonneg hM),fun τ => ?_⟩
  simp only [torusPotentialPolynomial, coeff_sub, finset_sum_coeff, coeff_monomial]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans ?_))
  · split_ifs
    · exact le_rfl
    · exact norm_zero.trans_le (norm_nonneg _)
  · apply Finset.sum_le_sum
    intro q hq
    split_ifs
    · exact hB q hq τ
    · exact norm_zero.trans_le (hM q hq)

def torusNumericalTestedDistribution (N : ℕ) (hL : 1 ≤ L) (v : ℝ) (χ : ℝ → ℂ)
    (G : ℝ → PhysicalTorusOperator L) (U : ℝ → (PhysicalTorusOperator L)[X]) : TorusOperatorH5 :=
  localizedAngularConvolution (torusNumericalLaplaceCutoff χ) (torusNumericalSpatialH5 N hL v G U) 0

/-- In the spatial H⁻⁵ space, testing the distribution agrees with the
limit of the ordinary inverse transforms truncated in temporal
frequency. This supplies the distributional time pairing without a
pointwise inverse Fourier integral on the full line. -/
theorem torusNumericalTestedDistribution_tendsto (N : ℕ) (hL : 1 ≤ L) (v : ℝ)
    {χ : ℝ → ℂ} (hχ : ContDiff ℝ 1 χ) (hχs : HasCompactSupport χ)
    {G : ℝ → PhysicalTorusOperator L} (hGs : StronglyMeasurable G) {A : ℝ}
    (hA : 0 ≤ A) (hG : ∀ τ, ‖G τ‖ ≤ A * angularTimeInvBracket τ)
    {U : ℝ → (PhysicalTorusOperator L)[X]} (hUs : ∀ j, StronglyMeasurable (fun τ => (U τ).coeff j))
    (hU : ∀ j, ∃ B : ℝ, 0 ≤ B ∧ ∀ τ, ‖(U τ).coeff j‖ ≤ B) :
    Tendsto (fun R : ℕ => ∫ t : ℝ, (Complex.exp (t : ℂ) * χ t) •
        inverseAngularKernel ((Icc (-(R : ℝ)) R).indicator (torusNumericalSpatialH5 N hL v G U)) t)
      atTop (𝓝 (torusNumericalTestedDistribution N hL v χ G U)) := by
  let F := torusNumericalSpatialH5 N hL v G U
  let ψ (t : ℝ) := Complex.exp (t : ℂ) * χ t
  let a := angularFourier ψ
  let S (R : ℕ) := Icc (-(R : ℝ)) R
  obtain ⟨hF,hI⟩ := torusNumericalSpatialH5_weighted_integrable N hL v hGs hA hG hUs hU
  obtain ⟨B,hB,hψ,ha,hCut⟩ := angularFourier_laplaceTimeCutoff_bound hχ hχs
  have hψ' : Integrable ψ := by simpa only [ψ, mul_comm] using hψ
  have ha' : StronglyMeasurable a := by simpa only [a, ψ, mul_comm] using ha
  have hCut' : ∀ τ, angularTimeBracket τ * ‖a τ‖ ≤ B := by
    simpa only [a, ψ, mul_comm] using hCut
  have hTest : Integrable (fun τ => a (0 - τ) • F τ) :=
    localizedAngularConvolution_integrable_section ha' hF hCut' hI 0
  have hS (R : ℕ) : MeasurableSet (S R) := measurableSet_Icc
  have hFS (R : ℕ) : IntegrableOn F (S R) := by
    refine ((hI.const_mul (angularTimeBracket R)).integrableOn).mono'
      (hF.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (hS R)] with τ hτ
    have hτ' : |τ| ≤ R := abs_le.mpr hτ
    have hBr : angularTimeBracket τ ≤ angularTimeBracket R := by
      unfold angularTimeBracket
      apply Real.sqrt_le_sqrt
      exact add_le_add_left (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg τ) hτ' 2) _
    have hPos : 0 < angularTimeBracket τ := by unfold angularTimeBracket; positivity
    exact le_of_eq_of_le (by rw [← mul_assoc, angularTimeInvBracket, mul_inv_cancel₀ hPos.ne', one_mul])
      (mul_le_mul_of_nonneg_right hBr
        (mul_nonneg (torusNumericalAngularInvBracket_nonneg τ) (norm_nonneg _)))
  have hEq (R : ℕ) : (∫ t, ψ t • inverseAngularKernel ((S R).indicator F) t) =
      ((2 * Real.pi)⁻¹ : ℂ) • ∫ τ in S R, a (0 - τ) • F τ := by
    have h := angularKernelFourier_localizedInverse_truncate (R : ℝ) (hFS R) hψ' 0
    change (∫ t : ℝ, Complex.exp (↑(-(0*t)) * Complex.I) •
        (ψ t • inverseAngularKernel ((S R).indicator F) t)) = _ at h
    simpa only [zero_mul, neg_zero, Complex.ofReal_zero, Complex.exp_zero, one_smul] using h
  change Tendsto (fun R : ℕ => ∫ t : ℝ, ψ t • inverseAngularKernel ((S R).indicator F) t)
    atTop (𝓝 (torusNumericalTestedDistribution N hL v χ G U))
  simp_rw [hEq]
  have hMono : Monotone S := by
    intro p q hpq
    have hh : (p : ℝ) ≤ q := by exact_mod_cast hpq
    exact Icc_subset_Icc (neg_le_neg hh) hh
  have hUniv : ⋃ R, S R = univ := eq_univ_of_forall fun τ => by
    obtain ⟨R,hR⟩ := exists_nat_ge |τ|
    exact mem_iUnion.mpr ⟨R, abs_le.mp hR⟩
  have hLim := tendsto_setIntegral_of_monotone hS hMono
    (f := fun τ => a (0-τ) • F τ) hTest.integrableOn
  rw [hUniv, setIntegral_univ] at hLim
  exact hLim.const_smul _

end PAM4D
