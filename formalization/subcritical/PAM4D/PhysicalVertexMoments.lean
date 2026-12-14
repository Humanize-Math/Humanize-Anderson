import PAM4D.PhysicalConnectorPath

/-!
# Local polynomial envelopes for the physical vertex coefficients
-/

open Finset Filter MeasureTheory Polynomial
open scoped BigOperators Polynomial ContinuousMap Topology

noncomputable section
namespace PAM4D

section PolynomialEstimate

variable {T R A : Type*} [TopologicalSpace T] [NormedRing R] [PseudoMetricSpace A]
  {M : ℕ} {s : A} {ε : ℝ} {B : T → ℝ}

/-- Continuity in the sample and a uniform local polynomial coefficient bound. -/
def CoefficientEnvelope (P : A → T → R[X]) (M : ℕ) (s : A) (ε : ℝ) (B : T → ℝ) : Prop :=
  (∀ t n, Continuous (fun a ↦ (P t a).coeff n)) ∧
  ∃ c : ℝ, 1 ≤ c ∧ ∃ d : ℕ, ∀ t ∈ Metric.ball s ε, ∀ a n, n ≤ M →
    ‖(P t a).coeff n‖ ≤ c * B a ^ d

theorem CoefficientEnvelope.const (P : R[X]) :
    CoefficientEnvelope (fun (_ : A) (_ : T) ↦ P) M s ε B := by
  let c := ∑ k ∈ range (M + 1), ‖P.coeff k‖
  refine ⟨fun _ _ ↦ continuous_const, 1 + c, le_add_of_nonneg_right (by dsimp [c]; positivity), 0,
    fun _ _ _ n hn ↦ ?_⟩
  rw [pow_zero, mul_one]
  have h : ‖P.coeff n‖ ≤ c := Finset.single_le_sum (fun _ _ ↦ norm_nonneg _)
    (Finset.mem_range.mpr (by omega))
  exact h.trans (le_add_of_nonneg_left zero_le_one)

theorem CoefficientEnvelope.monomial (j : ℕ) {F : A → T → R}
    (hF : ∀ t, Continuous (F t)) {c : ℝ} (hc : 1 ≤ c) (d : ℕ) (hB : ∀ a, 1 ≤ B a)
    (hBound : ∀ t ∈ Metric.ball s ε, ∀ a, ‖F t a‖ ≤ c * B a ^ d) :
    CoefficientEnvelope (fun t a ↦ Polynomial.monomial j (F t a)) M s ε B := by
  refine ⟨?_, c, hc, d, fun t ht a n _ ↦ ?_⟩
  · intro t n
    by_cases hn : j = n
    · simpa only [coeff_monomial, if_pos hn] using hF t
    · simpa only [coeff_monomial, if_neg hn] using (continuous_const : Continuous (fun _ : T ↦ (0 : R)))
  · by_cases hn : j = n
    · simpa only [coeff_monomial, if_pos hn] using hBound t ht a
    · simp only [coeff_monomial, if_neg hn, norm_zero]
      exact mul_nonneg (zero_le_one.trans hc) (pow_nonneg (zero_le_one.trans (hB a)) _)

theorem CoefficientEnvelope.C {F : A → T → R}
    (hF : ∀ t, Continuous (F t)) {c : ℝ} (hc : 1 ≤ c) (d : ℕ) (hB : ∀ a, 1 ≤ B a)
    (hBound : ∀ t ∈ Metric.ball s ε, ∀ a, ‖F t a‖ ≤ c * B a ^ d) :
    CoefficientEnvelope (fun t a ↦ Polynomial.C (F t a)) M s ε B := by
  simpa only [monomial_zero_left] using CoefficientEnvelope.monomial (M := M) 0 hF hc d hB hBound

theorem CoefficientEnvelope.add {P Q : A → T → R[X]} (hB : ∀ a, 1 ≤ B a)
    (hP : CoefficientEnvelope P M s ε B) (hQ : CoefficientEnvelope Q M s ε B) :
    CoefficientEnvelope (fun t a ↦ P t a + Q t a) M s ε B := by
  obtain ⟨hP, c, hc, d, hPc⟩ := hP
  obtain ⟨hQ, e, he, f, hQe⟩ := hQ
  refine ⟨fun t n ↦ by simpa only [coeff_add] using (hP t n).add (hQ t n),
    c + e, by linarith, max d f, fun t ht a n hn ↦ ?_⟩
  rw [coeff_add, add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((hPc t ht a n hn).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (hB a) (le_max_left _ _)) (zero_le_one.trans hc)))
    ((hQe t ht a n hn).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (hB a) (le_max_right _ _)) (zero_le_one.trans he))))

theorem CoefficientEnvelope.mul {P Q : A → T → R[X]} (hB : ∀ a, 1 ≤ B a)
    (hP : CoefficientEnvelope P M s ε B) (hQ : CoefficientEnvelope Q M s ε B) :
    CoefficientEnvelope (fun t a ↦ P t a * Q t a) M s ε B := by
  obtain ⟨hP, c, hc, d, hPc⟩ := hP
  obtain ⟨hQ, e, he, f, hQe⟩ := hQ
  let C := ((M : ℝ) + 1) * (c * e)
  have hC : 1 ≤ C := by
    have hM : (1 : ℝ) ≤ (M : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    exact one_le_mul_of_one_le_of_one_le hM (one_le_mul_of_one_le_of_one_le hc he)
  refine ⟨?_, C, hC, d + f, fun t ht a n hn ↦ ?_⟩
  · intro t n
    simp only [coeff_mul]
    exact continuous_finset_sum _ (fun ij _ ↦ (hP t ij.1).mul (hQ t ij.2))
  · rw [coeff_mul]
    calc
      _ ≤ ∑ ij ∈ antidiagonal n, ‖(P t a).coeff ij.1 * (Q t a).coeff ij.2‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _ ∈ antidiagonal n, (c * B a ^ d) * (e * B a ^ f) := by
        refine Finset.sum_le_sum fun ij hij ↦ ?_
        have hPair := Finset.mem_antidiagonal.mp hij
        exact (norm_mul_le _ _).trans (mul_le_mul
          (hPc t ht a ij.1 (by omega)) (hQe t ht a ij.2 (by omega)) (norm_nonneg _)
          (mul_nonneg (zero_le_one.trans hc) (pow_nonneg (zero_le_one.trans (hB a)) _)))
      _ = ((n : ℝ) + 1) * ((c * e) * B a ^ (d + f)) := by
        simp only [Finset.sum_const, Finset.Nat.card_antidiagonal, Nat.cast_add, Nat.cast_one, nsmul_eq_mul, pow_add]
        ring
      _ ≤ ((M : ℝ) + 1) * ((c * e) * B a ^ (d + f)) :=
        mul_le_mul_of_nonneg_right (add_le_add_right (by exact_mod_cast hn) _)
          (mul_nonneg (mul_nonneg (zero_le_one.trans hc) (zero_le_one.trans he))
            (pow_nonneg (zero_le_one.trans (hB a)) _))
      _ = C * B a ^ (d + f) := by simp only [C, mul_assoc]

theorem CoefficientEnvelope.pow {P : A → T → R[X]} (hB : ∀ a, 1 ≤ B a)
    (hP : CoefficientEnvelope P M s ε B) (j : ℕ) :
    CoefficientEnvelope (fun t a ↦ (P t a) ^ j) M s ε B := by
  induction j with
  | zero => simpa only [pow_zero] using (CoefficientEnvelope.const (M := M) (s := s)
      (ε := ε) (B := B) (1 : R[X]))
  | succ j ih => simpa only [pow_succ] using ih.mul hB hP

theorem CoefficientEnvelope.finset_sum {ι : Type*} (hB : ∀ a, 1 ≤ B a)
    (S : Finset ι) (P : ι → A → T → R[X]) (hP : ∀ i ∈ S, CoefficientEnvelope (P i) M s ε B) :
    CoefficientEnvelope (fun t a ↦ ∑ i ∈ S, P i t a) M s ε B := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (CoefficientEnvelope.const (M := M) (s := s)
      (ε := ε) (B := B) (0 : R[X]))
  | @insert i S hi ih =>
      have hRest := ih (fun j hj ↦ hP j (Finset.mem_insert_of_mem hj))
      simpa only [Finset.sum_insert hi] using (hP i (Finset.mem_insert_self _ _)).add hB hRest

end PolynomialEstimate

section PhysicalVertex

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]

private abbrev BoundedOperator (T : Type*) [TopologicalSpace T] [CompactSpace T] :=
  C(T, ℂ) →L[ℂ] C(T, ℂ)

theorem uvBoundedMultiplication_norm_le (a : C(T, ℂ)) : ‖uvBoundedMultiplication a‖ ≤ ‖a‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun f ↦ norm_mul_le a f)

theorem uvBoundedMultiplication_continuous : Continuous (uvBoundedMultiplication (X := T)) := by
  have h : uvBoundedMultiplication (X := T) = ContinuousLinearMap.mul ℂ C(T, ℂ) := by
    funext a
    ext f x
    rfl
  rw [h]
  exact (ContinuousLinearMap.mul ℂ C(T, ℂ)).continuous

/-- Continuity as a function of the continuous sample and a uniform local
polynomial envelope, valid jointly for all retained coefficients of the
physical vertex and quadratic connector. -/
theorem uvBoundedVertexCoefficient_local_envelope
    (G Q : ℂ[X]) (M : ℕ) {s ε : ℝ} (K H : ℝ → BoundedOperator T)
    {k h : ℝ} (hk : 1 ≤ k) (hh : 1 ≤ h)
    (hK : ∀ t ∈ Metric.ball s ε, ‖K t‖ ≤ k) (hH : ∀ t ∈ Metric.ball s ε, ‖H t‖ ≤ h) :
    let V (t : ℝ) (A : C(T, ℂ)) := finiteVertex (M + 1) (uvBoundedPotential A G Q) (C (K t))
    let D (t : ℝ) (A : C(T, ℂ)) := V t A * C (H t) * V t A
    (∀ t n, Continuous (fun A ↦ (V t A).coeff n) ∧ Continuous (fun A ↦ (D t A).coeff n)) ∧
      ∃ c : ℝ, 1 ≤ c ∧ ∃ d : ℕ, ∀ t ∈ Metric.ball s ε, ∀ A n, n ≤ M →
        ‖(V t A).coeff n‖ ≤ c * (1 + ‖A‖) ^ d ∧ ‖(D t A).coeff n‖ ≤ c * (1 + ‖A‖) ^ d := by
  intro V D
  let B (A : C(T, ℂ)) := 1 + ‖A‖
  have hB (A : C(T, ℂ)) : 1 ≤ B A := le_add_of_nonneg_right (norm_nonneg _)
  have hA : CoefficientEnvelope (fun _ (A : C(T, ℂ)) ↦ C (uvBoundedMultiplication A)) M s ε B :=
    CoefficientEnvelope.C (fun _ ↦ uvBoundedMultiplication_continuous) le_rfl 1 hB
      (fun _ _ A ↦ by simpa only [pow_one, one_mul] using
        (uvBoundedMultiplication_norm_le A).trans (le_add_of_nonneg_left zero_le_one))
  have hKE : CoefficientEnvelope (fun t (_ : C(T, ℂ)) ↦ C (K t)) M s ε B :=
    CoefficientEnvelope.C (fun _ ↦ continuous_const) hk 0 hB
      (fun t ht _ ↦ by simpa only [pow_zero, mul_one] using hK t ht)
  have hHE : CoefficientEnvelope (fun t (_ : C(T, ℂ)) ↦ C (H t)) M s ε B :=
    CoefficientEnvelope.C (fun _ ↦ continuous_const) hh 0 hB
      (fun t ht _ ↦ by simpa only [pow_zero, mul_one] using hH t ht)
  let g : (BoundedOperator T)[X] := G.map (algebraMap ℂ (BoundedOperator T))
  let q : (BoundedOperator T)[X] := (-Q).map (algebraMap ℂ (BoundedOperator T))
  have hg := CoefficientEnvelope.const (T := C(T, ℂ)) (R := BoundedOperator T)
    (M := M) (s := s) (ε := ε) (B := B) g
  have hq := CoefficientEnvelope.const (T := C(T, ℂ)) (R := BoundedOperator T)
    (M := M) (s := s) (ε := ε) (B := B) q
  have hU : CoefficientEnvelope (R := BoundedOperator T)
      (fun _ (A : C(T, ℂ)) ↦ uvBoundedPotential A G Q) M s ε B := by
    change CoefficientEnvelope (fun _ A ↦ C (uvBoundedMultiplication A) * g + q) M s ε B
    exact (hA.mul hB hg).add hB hq
  have hV : CoefficientEnvelope (T := C(T, ℂ)) (R := BoundedOperator T) V M s ε B := by
    simp only [V, finiteVertex_eq_sum]
    exact CoefficientEnvelope.finset_sum (T := C(T, ℂ)) (R := BoundedOperator T) hB (range (M + 1))
      (fun j t A ↦ (uvBoundedPotential A G Q * C (K t)) ^ j * uvBoundedPotential A G Q)
      (fun j _ ↦ ((hU.mul hB hKE).pow hB j).mul hB hU)
  have hD : CoefficientEnvelope (T := C(T, ℂ)) (R := BoundedOperator T) D M s ε B :=
    (hV.mul hB hHE).mul hB hV
  obtain ⟨hVc, a, ha, e, hVb⟩ := hV
  obtain ⟨hDc, b, hb, f, hDb⟩ := hD
  refine ⟨fun t n ↦ ⟨hVc t n, hDc t n⟩, max a b, ha.trans (le_max_left _ _),
    max e f, fun t ht A n hn ↦ ⟨?_, ?_⟩⟩
  · exact (hVb t ht A n hn).trans (mul_le_mul (le_max_left _ _)
      (pow_le_pow_right₀ (hB A) (le_max_left _ _)) (pow_nonneg (zero_le_one.trans (hB A)) _)
      ((zero_le_one.trans ha).trans (le_max_left _ _)))
  · exact (hDb t ht A n hn).trans (mul_le_mul (le_max_right _ _)
      (pow_le_pow_right₀ (hB A) (le_max_right _ _)) (pow_nonneg (zero_le_one.trans (hB A)) _)
      ((zero_le_one.trans hb).trans (le_max_right _ _)))

end PhysicalVertex
end PAM4D
