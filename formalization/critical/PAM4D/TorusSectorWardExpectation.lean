import PAM4D.TorusMassWardExpectation
import PAM4D.TorusSectorMassResolvent

/-!
# Finite mass Ward differentiation with the actual slit-sector resolvent
-/

open Filter Finset MeasureTheory Polynomial Set
open scoped BigOperators InnerProductSpace Polynomial Topology
noncomputable section
namespace PAM4D
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℝ} [Fact (0 < L)]

private theorem sectorScalarPolynomial_commutes {R : Type*} [Ring R] [Algebra ℂ R] (p : ℂ[X]) (A : R[X]) :
    Commute (p.map (algebraMap ℂ R)) A := by
  apply Polynomial.ext
  intro j
  simp only [coeff_mul, coeff_map]
  calc
    _ = ∑ i ∈ antidiagonal j, A.coeff i.2 * algebraMap ℂ R (p.coeff i.1) :=
      Finset.sum_congr rfl fun i _ ↦ Algebra.commutes _ _
    _ = _ := Finset.Nat.sum_antidiagonal_swap (f := fun i ↦ A.coeff i.1 * algebraMap ℂ R (p.coeff i.2))

/-- The polynomial finite parametrix with a mass-dependent scalar counterterm. -/
def torusSectorMassParametrix (N : ℕ) (X : PhysicalTorusOperator L) (Q : Finset ℕ)
    (B : ℕ → ℂ → ℂ) (m : ℂ) : (PhysicalTorusOperator L)[X] :=
  torusParametrixPolynomial N (torusSectorMassResolvent m)
    (torusPotentialPolynomial X Q (fun q ↦ algebraMap ℂ _ (B q m)))

theorem torusSectorMassParametrix_coeff_hasDerivAt (N j : ℕ) (hj : j ≤ N)
    (X : PhysicalTorusOperator L) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 0 < q)
    (B : ℕ → ℂ → ℂ) (B' : ℕ → ℂ) {m : ℂ} (hm : m ∈ torusAngledMassDomain)
    (hB : ∀ q ∈ Q, HasDerivAt (B q) (B' q) m) :
    let F (z : ℂ) := torusSectorMassParametrix N X Q B z
    let Z := torusMassWardFactor Q B'
    HasDerivAt (fun z ↦ (F z).coeff j)
      (-((Z.map (algebraMap ℂ (PhysicalTorusOperator L))) * (F m) ^ 2).coeff j) m := by
  intro F Z
  let R := PhysicalTorusOperator L
  let D : R[X] := -(∑ q ∈ Q, monomial (2 * q) (algebraMap ℂ R (B' q)))
  let U (z : ℂ) := torusPotentialPolynomial X Q (fun q ↦ algebraMap ℂ R (B q z))
  have hD : CoefficientDerivative U D m := by
    intro d
    simp only [U, D, torusPotentialPolynomial, coeff_sub, coeff_neg, finset_sum_coeff]
    rw [← zero_sub (∑ q ∈ Q, (monomial (2 * q) (algebraMap ℂ R (B' q))).coeff d)]
    refine (hasDerivAt_const m _).sub (HasDerivAt.sum fun q hq ↦ ?_)
    by_cases h : 2 * q = d
    · simpa only [coeff_monomial, if_pos h, Algebra.algebraMap_eq_smul_one] using (hB q hq).smul_const (1 : R)
    · simp only [coeff_monomial, if_neg h]
      exact hasDerivAt_const m 0
  have he (z : ℂ) : F z = C (torusSectorMassResolvent z) * neumann (N + 1) (U z * C (torusSectorMassResolvent z)) :=
    torusParametrixPolynomial_eq_neumann _ _ _
  have hg := torusSectorMassResolvent_hasDerivAt (L := L) hm
  have h := finiteParametrix_coefficient_hasDerivAt_mass (by omega : j < N + 1) (torusSectorMassResolvent (L := L))
    hg U D
    (fun z ↦ torusPotentialPolynomial_vanishesBelow X Q _ hQ) hD
  dsimp only at h
  simp_rw [← he] at h
  have hZ : D - 1 = -(Z.map (algebraMap ℂ R)) := by
    simp only [D, Z, torusMassWardFactor, Polynomial.map_add, Polynomial.map_one, Polynomial.map_sum,
      Polynomial.map_monomial]
    abel
  have hComm := sectorScalarPolynomial_commutes Z (F m)
  rw [hZ, mul_neg, neg_mul, coeff_neg, ← hComm.eq, mul_assoc, ← pow_two] at h
  exact h

private theorem torusSectorMassParametrix_coefficientEnvelope {m : ℂ} {ε K : ℝ} (N : ℕ) (Q : Finset ℕ)
    (B : ℕ → ℂ → ℂ) (hK : 1 ≤ K)
    (hG : ∀ z ∈ Metric.ball m ε, ‖torusSectorMassResolvent (L := L) z‖ ≤ K)
    (hB : ∀ q ∈ Q, ∀ z ∈ Metric.ball m ε, ‖(-B q z) • (1 : PhysicalTorusOperator L)‖ ≤ K) :
    CoefficientEnvelope (fun z X ↦ torusSectorMassParametrix (L := L) N X Q B z) N m ε
      (fun X ↦ 1 + ‖X‖) := by
  let R := PhysicalTorusOperator L
  let E (X : R) := 1 + ‖X‖
  have hE (X : R) : 1 ≤ E X := le_add_of_nonneg_right (norm_nonneg _)
  have hg : CoefficientEnvelope (fun z (_ : R) ↦ C (torusSectorMassResolvent (L := L) z)) N m ε E :=
    .C (fun _ ↦ continuous_const) hK 0 hE (fun z hz _ ↦ by simpa only [pow_zero, mul_one] using hG z hz)
  have hx : CoefficientEnvelope (fun (_ : ℂ) (X : R) ↦ monomial 1 X) N m ε E :=
    .monomial 1 (fun _ ↦ continuous_id) le_rfl 1 hE
      (fun _ _ X ↦ by simpa only [one_mul, pow_one] using (le_add_of_nonneg_left (zero_le_one : (0 : ℝ) ≤ 1) : ‖X‖ ≤ E X))
  have hb : CoefficientEnvelope (fun z (_ : R) ↦ ∑ q ∈ Q, monomial (2 * q) ((-B q z) • (1 : R))) N m ε E := by
    refine .finset_sum hE Q _ fun q hq ↦ .monomial (2 * q) (fun _ ↦ continuous_const) hK 0 hE ?_
    intro z hz _
    simpa only [pow_zero, mul_one] using hB q hq z hz
  have hu : CoefficientEnvelope (fun z X ↦ torusPotentialPolynomial X Q (fun q ↦ algebraMap ℂ R (B q z))) N m ε E := by
    simp only [torusPotentialPolynomial, sub_eq_add_neg, ← Finset.sum_neg_distrib,
      ← Polynomial.monomial_neg, Algebra.algebraMap_eq_smul_one, neg_smul]
    simpa only [neg_smul] using hx.add hE hb
  simp only [torusSectorMassParametrix, torusParametrixPolynomial_eq_neumann, neumann]
  exact hg.mul hE (.finset_sum hE _ _ (fun j _ ↦ (hu.mul hE hg).pow hE j))

private theorem torusSectorMassWardFactor_coefficientEnvelope {m : ℂ} {ε K : ℝ}
    (N : ℕ) (Q : Finset ℕ) (D : ℕ → ℂ → ℂ) (hK : 1 ≤ K)
    (hD : ∀ q ∈ Q, ∀ z ∈ Metric.ball m ε, ‖D q z • (1 : PhysicalTorusOperator L)‖ ≤ K) :
    CoefficientEnvelope (fun z (_ : PhysicalTorusOperator L) ↦
      (torusMassWardFactor Q (D · z)).map (algebraMap ℂ (PhysicalTorusOperator L))) N m ε
      (fun X ↦ 1 + ‖X‖) := by
  let R := PhysicalTorusOperator L
  let E (X : R) := 1 + ‖X‖
  have hE (X : R) : 1 ≤ E X := le_add_of_nonneg_right (norm_nonneg _)
  have hS : CoefficientEnvelope (fun z (_ : R) ↦ ∑ q ∈ Q, monomial (2 * q) (D q z • (1 : R))) N m ε E := by
    refine .finset_sum hE Q _ fun q hq ↦ .monomial (2 * q) (fun _ ↦ continuous_const) hK 0 hE ?_
    intro z hz _
    simpa only [pow_zero, mul_one] using hD q hq z hz
  simp only [torusMassWardFactor, Polynomial.map_add, Polynomial.map_one, Polynomial.map_sum,
    Polynomial.map_monomial, Algebra.algebraMap_eq_smul_one]
  exact (CoefficientEnvelope.const (1 : R[X])).add hE hS

/-- Bounded fixed-cutoff mass derivatives commute with probability
expectation for every continuous operator test. -/
theorem torusSectorMassParametrix_testedExpectation_hasDerivAt (N j : ℕ) (hj : j ≤ N)
    (X : Ω → PhysicalTorusOperator L) (hX : StronglyMeasurable X)
    (hInt : ∀ n : ℕ, Integrable (fun ω ↦ (1 + ‖X ω‖) ^ n) P)
    (T : PhysicalTorusOperator L →L[ℂ] ℂ) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 0 < q)
    (B D : ℕ → ℂ → ℂ) {m : ℂ} {ε K : ℝ} (hε : 0 < ε) (hK : 1 ≤ K)
    (hm : ∀ z ∈ Metric.ball m ε, z ∈ torusAngledMassDomain)
    (hG : ∀ z ∈ Metric.ball m ε, ‖torusSectorMassResolvent (L := L) z‖ ≤ K)
    (hB : ∀ q ∈ Q, ∀ z ∈ Metric.ball m ε, ‖(-B q z) • (1 : PhysicalTorusOperator L)‖ ≤ K)
    (hD : ∀ q ∈ Q, ∀ z ∈ Metric.ball m ε, ‖D q z • (1 : PhysicalTorusOperator L)‖ ≤ K)
    (hDeriv : ∀ q ∈ Q, ∀ z ∈ Metric.ball m ε, HasDerivAt (B q) (D q z) z) :
    let F (z : ℂ) (ω : Ω) := torusSectorMassParametrix N (X ω) Q B z
    let Z (z : ℂ) := (torusMassWardFactor Q (D · z)).map (algebraMap ℂ (PhysicalTorusOperator L))
    HasDerivAt (fun z ↦ ∫ ω, T ((F z ω).coeff j) ∂P)
      (-(∫ ω, T ((Z m * (F m ω) ^ 2).coeff j) ∂P)) m := by
  intro F Z
  let E (A : PhysicalTorusOperator L) := 1 + ‖A‖
  have hE (A : PhysicalTorusOperator L) : 1 ≤ E A := le_add_of_nonneg_right (norm_nonneg _)
  have hF := torusSectorMassParametrix_coefficientEnvelope N Q B hK hG hB
  have hZ := torusSectorMassWardFactor_coefficientEnvelope (L := L) N Q D hK hD
  have hW := hZ.mul hE (hF.pow hE 2)
  obtain ⟨hFc, c, hc, p, hbF⟩ := hF
  obtain ⟨hWc, d, hd, r, hbW⟩ := hW
  let f (z : ℂ) (ω : Ω) := T ((F z ω).coeff j)
  let f' (z : ℂ) (ω : Ω) := -T ((Z z * (F z ω) ^ 2).coeff j)
  have hfm (z : ℂ) : StronglyMeasurable (f z) := (T.continuous.comp (hFc z j)).comp_stronglyMeasurable hX
  have hdm (z : ℂ) : StronglyMeasurable (f' z) := (T.continuous.comp (hWc z j)).neg.comp_stronglyMeasurable hX
  have hFi : Integrable (f m) P := by
    refine ((hInt p).const_mul (‖T‖ * c)).mono' (hfm m).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    exact (T.le_opNorm _).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hbF m (Metric.mem_ball_self hε) (X ω) j hj) (norm_nonneg _))
  have hdb (ω : Ω) (z : ℂ) (hz : z ∈ Metric.ball m ε) : ‖f' z ω‖ ≤ (‖T‖ * d) * E (X ω) ^ r := by
    rw [show ‖f' z ω‖ = ‖T ((Z z * (F z ω) ^ 2).coeff j)‖ by simp [f'], mul_assoc]
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hbW z hz (X ω) j hj) (norm_nonneg _))
  have hdF (ω : Ω) (z : ℂ) (hz : z ∈ Metric.ball m ε) : HasDerivAt (fun t ↦ f t ω) (f' z ω) z := by
    have h := torusSectorMassParametrix_coeff_hasDerivAt N j hj (X ω) Q hQ B (D · z) (hm z hz)
      (fun q hq ↦ hDeriv q hq z hz)
    simpa only [f, f', F, Z, map_neg] using T.hasFDerivAt.comp_hasDerivAt z h
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hε
    (.of_forall fun z ↦ (hfm z).aestronglyMeasurable) hFi (hdm m).aestronglyMeasurable
    (.of_forall hdb) ((hInt r).const_mul (‖T‖ * d)) (.of_forall hdF)).2
  simpa only [f, f', integral_neg] using h

/-- Finite Ward convolution from exact terminal normalization on the
mass neighborhood. The tested expectation and its derivative use the
physical operator coefficients on each sample. -/
theorem torusSectorMassWard_coeff (N j : ℕ) (hj : j ≤ N) (X : Ω → PhysicalTorusOperator L)
    (hX : StronglyMeasurable X) (hInt : ∀ n : ℕ, Integrable (fun ω ↦ (1 + ‖X ω‖) ^ n) P)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 0 < q) (B D : ℕ → ℂ → ℂ) {m : ℂ} {ε K : ℝ}
    (hε : 0 < ε) (hK : 1 ≤ K) (hm : ∀ z ∈ Metric.ball m ε, z ∈ torusAngledMassDomain)
    (hG : ∀ z ∈ Metric.ball m ε, ‖torusSectorMassResolvent (L := L) z‖ ≤ K)
    (hB : ∀ q ∈ Q, ∀ z ∈ Metric.ball m ε, ‖(-B q z) • (1 : PhysicalTorusOperator L)‖ ≤ K)
    (hD : ∀ q ∈ Q, ∀ z ∈ Metric.ball m ε, ‖D q z • (1 : PhysicalTorusOperator L)‖ ≤ K)
    (hDeriv : ∀ q ∈ Q, ∀ z ∈ Metric.ball m ε, HasDerivAt (B q) (D q z) z)
    (hNorm : ∀ z ∈ Metric.ball m ε,
      (∫ ω, torusOperatorKernelCoeff ((torusSectorMassParametrix N (X ω) Q B z).coeff j) 0 0 ∂P) =
        if j = 0 then z⁻¹ else 0) :
    let F (ω : Ω) := torusSectorMassParametrix N (X ω) Q B m
    let Z := torusMassWardFactor Q (D · m)
    (Z * torusSusceptibilityPolynomial P N F m).coeff j = (1 : ℂ[X]).coeff j := by
  intro F Z
  let T := torusOperatorKernelCoeffCLM (L := L) 0 0
  let A (ω : Ω) := (F ω) ^ 2
  have hm₀ : m ≠ 0 := by
    intro h
    obtain ⟨u,_,_,hp⟩ := hm m (Metric.mem_ball_self hε)
    simp only [h,zero_mul,Complex.zero_re,lt_self_iff_false] at hp
  have h := torusSectorMassParametrix_testedExpectation_hasDerivAt N j hj X hX hInt T Q hQ B D hε hK hm hG hB hD hDeriv
  dsimp only at h
  have hd : HasDerivAt (fun z : ℂ ↦ if j = 0 then z⁻¹ else 0)
      (if j = 0 then -(m ^ 2)⁻¹ else 0) m := by
    by_cases hjz : j = 0
    · simpa only [if_pos hjz, div_eq_mul_inv, neg_one_mul, mul_one, id_eq] using (hasDerivAt_id m).inv hm₀
    · simpa only [if_neg hjz] using (hasDerivAt_const m (0 : ℂ))
  have hEq : (fun z ↦ ∫ ω, T ((torusSectorMassParametrix N (X ω) Q B z).coeff j) ∂P) =ᶠ[𝓝 m]
      fun z ↦ if j = 0 then z⁻¹ else 0 := by
    filter_upwards [Metric.ball_mem_nhds m hε] with z hz
    exact hNorm z hz
  have hDerivEq := h.unique (hd.congr_of_eventuallyEq hEq)
  have hMult (ω : Ω) :
      T ((Z.map (algebraMap ℂ (PhysicalTorusOperator L)) * A ω).coeff j) =
        ∑ p ∈ antidiagonal j, Z.coeff p.1 * T ((A ω).coeff p.2) := by
    simp only [coeff_mul, coeff_map, map_sum, Algebra.algebraMap_eq_smul_one, Algebra.smul_mul_assoc,
      one_mul, map_smul, smul_eq_mul]
  have hA := (torusSectorMassParametrix_coefficientEnvelope N Q B hK hG hB).pow
    (fun Y ↦ le_add_of_nonneg_right (norm_nonneg Y)) 2
  obtain ⟨hAc, c, _, d, hc⟩ := hA
  have hAI (k : ℕ) (hk : k ≤ N) : Integrable (fun ω ↦ T ((A ω).coeff k)) P := by
    refine ((hInt d).const_mul (‖T‖ * c)).mono'
      ((T.continuous.comp (hAc m k)).comp_stronglyMeasurable hX).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    refine (T.le_opNorm _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc m (Metric.mem_ball_self hε) (X ω) k hk) (norm_nonneg _)
  have hConv : (Z * torusSusceptibilityPolynomial P N F m).coeff j =
      m ^ 2 * ∫ ω, T ((Z.map (algebraMap ℂ (PhysicalTorusOperator L)) * A ω).coeff j) ∂P := by
    simp_rw [hMult]
    rw [coeff_mul, integral_finset_sum _ (fun p hp ↦ (hAI p.2 (by have := Finset.mem_antidiagonal.mp hp; omega)).const_mul _),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [torusSusceptibilityPolynomial_coeff N _ (by have := Finset.mem_antidiagonal.mp hp; omega), integral_const_mul]
    dsimp only [T, A, torusOperatorKernelCoeffCLM_apply]
    ring
  rw [hConv]
  have he : -(∫ ω, T ((Z.map (algebraMap ℂ (PhysicalTorusOperator L)) * A ω).coeff j) ∂P) =
      if j = 0 then -(m ^ 2)⁻¹ else 0 := hDerivEq
  by_cases hjz : j = 0
  · rw [if_pos hjz] at he
    rw [neg_inj.mp he, mul_inv_cancel₀ (pow_ne_zero _ hm₀), hjz, coeff_one_zero]
  · rw [if_neg hjz, neg_eq_zero] at he
    simp only [he, mul_zero, coeff_one, if_neg hjz]

theorem torusSectorMassParametrix_coefficient_memLp_two (N j : ℕ) (hj : j ≤ N)
    (X : Ω → PhysicalTorusOperator L) (hX : StronglyMeasurable X)
    (hInt : ∀ n : ℕ, Integrable (fun ω ↦ (1+‖X ω‖)^n) P)
    (Q : Finset ℕ) (B : ℕ → ℂ) (m : ℂ) :
    MemLp (fun ω ↦ (torusSectorMassParametrix N (X ω) Q (fun q _ ↦ B q) m).coeff j) 2 P := by
  let R := PhysicalTorusOperator L
  let K := 1 + ‖torusSectorMassResolvent (L := L) m‖ + ∑ q ∈ Q, ‖(-B q) • (1 : R)‖
  let J (z : ℂ) (Y : R) := torusSectorMassParametrix N Y Q (fun q _ ↦ B q) z
  have hSum : 0 ≤ ∑ q ∈ Q, ‖(-B q) • (1 : R)‖ := Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _)
  have hK : 1 ≤ K := by
    dsimp only [K]
    linarith [norm_nonneg (torusSectorMassResolvent (L := L) m)]
  suffices CoefficientEnvelope (fun (_ : ℂ) Y ↦ J m Y) N m 1 (fun Y ↦ 1+‖Y‖) by
    obtain ⟨hC,c,hc,d,hBd⟩ := this
    have hMeas : StronglyMeasurable (fun ω ↦ (J m (X ω)).coeff j) := (hC m j).comp_stronglyMeasurable hX
    refine (memLp_two_iff_integrable_sq_norm hMeas.aestronglyMeasurable).2 ?_
    refine ((hInt (d*2)).const_mul (c^2)).mono' (hMeas.norm.pow 2).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _),pow_mul]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hBd m (Metric.mem_ball_self zero_lt_one) (X ω) j hj) 2).trans_eq
      (by rw [mul_pow])
  let E (Y : R) := 1 + ‖Y‖
  have hE (Y : R) : 1 ≤ E Y := le_add_of_nonneg_right (norm_nonneg _)
  let G := torusSectorMassResolvent (L := L) m
  have hG : ‖G‖ ≤ K := by dsimp only [K,G]; linarith
  have hg : CoefficientEnvelope (fun (_ : ℂ) (_ : R) ↦ C G) N m 1 E :=
    .C (fun _ ↦ continuous_const) hK 0 hE (fun _ _ _ ↦ by simpa only [pow_zero,mul_one] using hG)
  have hx : CoefficientEnvelope (fun (_ : ℂ) (Y : R) ↦ monomial 1 Y) N m 1 E :=
    .monomial 1 (fun _ ↦ continuous_id) le_rfl 1 hE
      (fun _ _ Y ↦ by simpa only [one_mul,pow_one] using (le_add_of_nonneg_left (zero_le_one : (0:ℝ) ≤ 1) : ‖Y‖ ≤ E Y))
  have hb : CoefficientEnvelope (fun (_ : ℂ) (_ : R) ↦ ∑ q ∈ Q, monomial (2*q) ((-B q) • (1 : R))) N m 1 E :=
    .const _
  have hu : CoefficientEnvelope (fun (_ : ℂ) (Y : R) ↦ torusPotentialPolynomial Y Q
      (fun q ↦ algebraMap ℂ R (B q))) N m 1 E := by
    simp only [torusPotentialPolynomial,sub_eq_add_neg,← Finset.sum_neg_distrib,
      ← Polynomial.monomial_neg,Algebra.algebraMap_eq_smul_one,neg_smul]
    simpa only [neg_smul] using hx.add hE hb
  simp only [J,torusSectorMassParametrix,torusParametrixPolynomial_eq_neumann,neumann]
  exact hg.mul hE (.finset_sum hE _ _ (fun j _ ↦ (hu.mul hE hg).pow hE j))

end PAM4D
