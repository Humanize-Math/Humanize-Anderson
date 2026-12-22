import PAM4D.ComplexProbabilityAnalytic
import PAM4D.TorusContinuousMassDerivative
import PAM4D.StochasticTerminalBare
import PAM4D.TorusBareParity

/-!
# Holomorphy of the physical terminal coefficient expectation
-/

open Filter Finset Function MeasureTheory Metric Polynomial Set
open scoped BigOperators ContinuousMap Polynomial Topology

noncomputable section
namespace PAM4D

/-- The mass domain on which the Laplace representation uses real heat time. -/
def rightMassHalfPlane : Set ℂ := {z | 0 < z.re}

theorem isOpen_rightMassHalfPlane : IsOpen rightMassHalfPlane :=
  isOpen_Ioi.preimage Complex.continuous_re

section Coefficients

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] {s : Set ℂ}

private def CoefficientDifferentiableOn (p : ℂ → R[X]) (s : Set ℂ) : Prop :=
  ∀ j, DifferentiableOn ℂ (fun z ↦ (p z).coeff j) s

private theorem CoefficientDifferentiableOn.const (p : R[X]) :
    CoefficientDifferentiableOn (fun _ ↦ p) s := fun _ ↦ differentiableOn_const _

private theorem CoefficientDifferentiableOn.monomial (j : ℕ) {f : ℂ → R} (hf : DifferentiableOn ℂ f s) :
    CoefficientDifferentiableOn (fun z ↦ monomial j (f z)) s := by
  intro k
  by_cases hk : j = k
  · simpa only [coeff_monomial, if_pos hk] using hf
  · simpa only [coeff_monomial, if_neg hk] using (differentiableOn_const (0 : R) : DifferentiableOn ℂ _ s)

private theorem CoefficientDifferentiableOn.add {p q : ℂ → R[X]}
    (hp : CoefficientDifferentiableOn p s) (hq : CoefficientDifferentiableOn q s) :
    CoefficientDifferentiableOn (fun z ↦ p z + q z) s := by
  intro j
  simpa only [coeff_add] using (hp j).add (hq j)

private theorem CoefficientDifferentiableOn.mul {p q : ℂ → R[X]}
    (hp : CoefficientDifferentiableOn p s) (hq : CoefficientDifferentiableOn q s) :
    CoefficientDifferentiableOn (fun z ↦ p z * q z) s := by
  intro j
  simp only [coeff_mul]
  exact DifferentiableOn.sum fun p _ ↦ (hp p.1).mul (hq p.2)

private theorem CoefficientDifferentiableOn.pow {p : ℂ → R[X]}
    (hp : CoefficientDifferentiableOn p s) (n : ℕ) : CoefficientDifferentiableOn (fun z ↦ p z ^ n) s := by
  induction n with
  | zero => simpa only [pow_zero] using CoefficientDifferentiableOn.const (s := s) (1 : R[X])
  | succ n ih => simpa only [pow_succ] using ih.mul hp

private theorem CoefficientDifferentiableOn.sum {J : Type*} (S : Finset J) (p : J → ℂ → R[X])
    (hp : ∀ i ∈ S, CoefficientDifferentiableOn (p i) s) :
    CoefficientDifferentiableOn (fun z ↦ ∑ i ∈ S, p i z) s := by
  intro n
  simp only [finset_sum_coeff]
  exact DifferentiableOn.sum fun i hi ↦ hp i hi n

end Coefficients

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local notation "Op" => C(T, ℂ) →L[ℂ] C(T, ℂ)

set_option maxHeartbeats 650000 in
private theorem uvMassPotential_differentiableOn {s : Set ℂ} (A : C(T, ℂ)) (G : ℂ[X]) (Q : ℂ → ℂ[X])
    (hQ : CoefficientDifferentiableOn Q s) :
    CoefficientDifferentiableOn (R := Op) (fun z ↦ uvBoundedPotential (X := T) A G (Q z)) s := by
  let g : Op[X] := C (uvBoundedMultiplication A) * G.map (algebraMap ℂ Op)
  have hP : CoefficientDifferentiableOn (R := Op) (fun z ↦ (-Q z).map (algebraMap ℂ Op)) s := by
    intro j
    simp only [coeff_map, coeff_neg, Algebra.algebraMap_eq_smul_one]
    exact ((hQ j).neg).smul (differentiableOn_const (1 : Op))
  change CoefficientDifferentiableOn (R := Op) (fun z ↦ g + (-Q z).map (algebraMap ℂ Op)) s
  exact (CoefficientDifferentiableOn.const g).add hP

set_option maxHeartbeats 650000 in
private theorem uvMassVertex_differentiableOn {s : Set ℂ} (K : ℂ → Op) (hK : DifferentiableOn ℂ K s)
    (A : C(T, ℂ)) (G : ℂ[X]) (Q : ℂ → ℂ[X]) (hQ : CoefficientDifferentiableOn Q s) (N : ℕ) :
    CoefficientDifferentiableOn (R := Op) (fun z ↦ finiteVertex (N + 1) (uvBoundedPotential (X := T) A G (Q z))
      (C (K z))) s := by
  have hU := uvMassPotential_differentiableOn A G Q hQ
  have hG : CoefficientDifferentiableOn (R := Op) (fun z ↦ C (K z)) s := by
    rw [← show (fun z ↦ monomial 0 (K z)) = _ from funext fun _ ↦ monomial_zero_left _]
    exact CoefficientDifferentiableOn.monomial 0 hK
  simp only [finiteVertex_eq_sum]
  exact CoefficientDifferentiableOn.sum _ _ fun n _ ↦ ((hU.mul hG).pow n).mul hU

set_option maxHeartbeats 850000 in
private theorem uvMassVertex_coefficientEnvelope {s : Set ℂ} {m : ℂ} {r : ℝ} (hDomain : closedBall m r ⊆ s)
    (K : ℂ → Op) (hK : ContinuousOn K s) (G : ℂ[X]) (Q : ℂ → ℂ[X])
    (hQ : CoefficientDifferentiableOn Q s) (N S : ℕ) (hS : ∀ z j, S < j → (Q z).coeff j = 0) :
    CoefficientEnvelope (fun z (A : C(T, ℂ)) ↦ finiteVertex (N + 1) (uvBoundedPotential A G (Q z))
      (C (K z))) N m r (fun A ↦ 1 + ‖A‖) := by
  let E (A : C(T, ℂ)) := 1 + ‖A‖
  have hE (A : C(T, ℂ)) : 1 ≤ E A := le_add_of_nonneg_right (norm_nonneg _)
  obtain ⟨b, hb⟩ := (isCompact_closedBall m r).exists_bound_of_continuousOn (hK.mono hDomain)
  have hGreen : CoefficientEnvelope (fun z (_ : C(T, ℂ)) ↦ C (K z)) N m r E :=
    .C (fun _ ↦ continuous_const) (le_max_left 1 b) 0 hE
      (fun z hz _ ↦ by
        simpa only [pow_zero, mul_one] using (hb z (ball_subset_closedBall hz)).trans (le_max_right 1 b))
  have hA : CoefficientEnvelope (fun (_ : ℂ) (A : C(T, ℂ)) ↦ C (uvBoundedMultiplication A)) N m r E :=
    .C (fun _ ↦ uvBoundedMultiplication_continuous) le_rfl 1 hE
      (fun _ _ A ↦ by simpa only [one_mul, pow_one] using
        (uvBoundedMultiplication_norm_le A).trans (le_add_of_nonneg_left zero_le_one))
  have hQsum (z : ℂ) : Q z = ∑ j ∈ range (S + 1), monomial j ((Q z).coeff j) := by
    ext j
    rw [finset_sum_coeff]
    by_cases hj : j ≤ S
    · rw [sum_eq_single_of_mem j (mem_range.mpr (by omega))]
      · simp
      · intro p _ hp
        rw [coeff_monomial_of_ne _ hp]
    · rw [hS z j (Nat.lt_of_not_ge hj)]
      exact (sum_eq_zero (fun k hk ↦ coeff_monomial_of_ne _ (by have := mem_range.mp hk; omega))).symm
  have hQB : CoefficientEnvelope (R := Op) (fun z (_ : C(T, ℂ)) ↦ (-Q z).map (algebraMap ℂ Op)) N m r E := by
    have hMap (z : ℂ) : (-Q z).map (algebraMap ℂ Op) =
        ∑ j ∈ range (S + 1), monomial j (algebraMap ℂ Op (-((Q z).coeff j))) := by
      calc
        _ = (-(∑ j ∈ range (S + 1), monomial j ((Q z).coeff j))).map (algebraMap ℂ Op) :=
          congrArg (fun p : ℂ[X] ↦ (-p).map (algebraMap ℂ Op)) (hQsum z)
        _ = _ := by
          rw [← Finset.sum_neg_distrib, Polynomial.map_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [← Polynomial.monomial_neg, Polynomial.map_monomial]
    simp only [hMap]
    refine CoefficientEnvelope.finset_sum hE _ _ fun j hj ↦ ?_
    have hc : ContinuousOn (fun z ↦ algebraMap ℂ Op (-((Q z).coeff j))) (closedBall m r) := by
      simp only [Algebra.algebraMap_eq_smul_one]
      exact ((hQ j).continuousOn.mono hDomain).neg.smul continuousOn_const
    obtain ⟨B, hB⟩ := (isCompact_closedBall m r).exists_bound_of_continuousOn hc
    refine CoefficientEnvelope.monomial j (fun _ ↦ continuous_const) (le_max_left 1 B) 0 hE (fun z hz _ ↦ ?_)
    simpa only [pow_zero, mul_one] using (hB z (ball_subset_closedBall hz)).trans (le_max_right 1 B)
  have hU : CoefficientEnvelope (R := Op) (fun z (A : C(T, ℂ)) ↦ uvBoundedPotential (X := T) A G (Q z)) N m r E := by
    unfold uvBoundedPotential
    exact (hA.mul hE (CoefficientEnvelope.const (G.map (algebraMap ℂ Op)))).add hE hQB
  simp only [finiteVertex_eq_sum]
  exact CoefficientEnvelope.finset_sum (R := Op) hE (range (N + 1))
    (fun j z A ↦ (uvBoundedPotential (X := T) A G (Q z) * C (K z)) ^ j *
      uvBoundedPotential (X := T) A G (Q z)) (fun j _ ↦ ((hU.mul hE hGreen).pow hE j).mul hE hU)

set_option maxHeartbeats 850000 in
/-- The mean finite vertex coefficient remains holomorphic when the
retained scalar bare coefficients are holomorphic. No uniformity in the
cutoff is needed for this analytic statement. -/
theorem uvMassVertex_expectation_differentiableOn_withGreen {s : Set ℂ} (hs : IsOpen s)
    (K : ℂ → Op) (hK : DifferentiableOn ℂ K s) (A : Ω → C(T, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ p : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ p) P)
    (G : ℂ[X]) (Q : ℂ → ℂ[X]) (hQ : ∀ j, DifferentiableOn ℂ (fun z ↦ (Q z).coeff j) s)
    (N d S : ℕ) (hd : d ≤ N) (hS : ∀ z j, S < j → (Q z).coeff j = 0)
    (T₀ : Op →L[ℂ] ℂ) :
    DifferentiableOn ℂ (fun z ↦ ∫ ω, T₀ ((finiteVertex (N + 1) (uvBoundedPotential (A ω) G (Q z))
      (C (K z))).coeff d) ∂P) s := by
  intro m hm
  obtain ⟨R, hR, hNear⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hm)
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hDomain : closedBall m r ⊆ s := (closedBall_subset_ball (half_lt_self hR)).trans hNear
  let f (z : ℂ) (ω : Ω) := T₀ ((finiteVertex (N + 1) (uvBoundedPotential (A ω) G (Q z))
    (C (K z))).coeff d)
  have hKcont : ContinuousOn K s := @DifferentiableOn.continuousOn ℂ _ ℂ _ _ Op _ _ K s hK
  obtain ⟨hc, b, _, p, hB⟩ := uvMassVertex_coefficientEnvelope hDomain K hKcont G Q hQ N S hS
  have hF (z : ℂ) : AEStronglyMeasurable (f z) P :=
    (T₀.continuous.comp (hc z d) |>.comp_stronglyMeasurable hA).aestronglyMeasurable
  have hBound (ω : Ω) (z : ℂ) (hz : z ∈ ball m r) :
      ‖f z ω‖ ≤ (‖T₀‖ * b) * (1 + ‖A ω‖) ^ p := by
    refine (T₀.le_opNorm _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hB z hz (A ω) d hd) (norm_nonneg _)
  have hD (ω : Ω) (z : ℂ) (hz : z ∈ ball m r) : DifferentiableAt ℂ (fun t ↦ f t ω) z := by
    have hp : z ∈ s := hDomain (ball_subset_closedBall hz)
    exact T₀.differentiableAt.comp z ((uvMassVertex_differentiableOn K hK (A ω) G Q hQ N d) z hp
      |>.differentiableAt (hs.mem_nhds hp))
  exact (differentiableAt_integral_of_local_complex_envelope f hr
    ((hMom p).const_mul _) hF hD hBound).differentiableAt.differentiableWithinAt

set_option maxHeartbeats 850000 in
theorem uvMassVertex_expectation_differentiableOn (A : Ω → C(T, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ p : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ p) P)
    (G : ℂ[X]) (Q : ℂ → ℂ[X]) (hQ : ∀ j, DifferentiableOn ℂ (fun z ↦ (Q z).coeff j) rightMassHalfPlane)
    (N d S : ℕ) (hd : d ≤ N) (hS : ∀ z j, S < j → (Q z).coeff j = 0)
    (T₀ : Op →L[ℂ] ℂ) :
    DifferentiableOn ℂ (fun z ↦ ∫ ω, T₀ ((finiteVertex (N + 1) (uvBoundedPotential (A ω) G (Q z))
      (C (torusContinuousMassResolvent (L := L) z))).coeff d) ∂P) rightMassHalfPlane := by
  have hK : DifferentiableOn ℂ (torusContinuousMassResolvent (L := L)) rightMassHalfPlane := by
    intro z hz
    have h := torusContinuousMassResolvent_hasDerivAt (L := L) (m := z) hz
    exact @DifferentiableAt.differentiableWithinAt ℂ _ ℂ _ _ Op _ _
      (torusContinuousMassResolvent (L := L)) z rightMassHalfPlane
      (@HasDerivAt.differentiableAt ℂ _ Op _ _ _ _ z h)
  exact uvMassVertex_expectation_differentiableOn_withGreen isOpen_rightMassHalfPlane
    (torusContinuousMassResolvent (L := L)) hK A hA hMom G Q hQ N d S hd hS T₀

variable [IsProbabilityMeasure P]

/-- The microscopic terminal counterterm as a mass-dependent polynomial
using the genuine continuous-space Green operator. -/
def torusNormalizedBareMassPolynomial (A : Ω → C(T, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ p : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ p) P)
    (N : ℕ) (g : ℝ) (m : ℂ) : ℂ[X] :=
  stochasticNormalizedBarePolynomial A hA hMom (0 : T) N (torusContinuousMassResolvent (L := L) m) g

set_option maxHeartbeats 850000 in
/-- Each actual microscopic bare coefficient is holomorphic throughout
the right half-plane. The induction uses only the genuine lower-degree
scalar recursion and domination of the finite sample moments. -/
theorem torusNormalizedBareMassPolynomial_differentiableOn_withGreen {s : Set ℂ} (hs : IsOpen s)
    (K : ℂ → Op) (hK : DifferentiableOn ℂ K s) (A : Ω → C(T, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ p : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ p) P) (g : ℝ) (d : ℕ) :
    ∀ N, DifferentiableOn ℂ (fun m ↦ (stochasticNormalizedBarePolynomial A hA hMom (0 : T) N (K m) g).coeff d) s := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro N
    by_cases hN : N < d
    · refine (differentiableOn_const (0 : ℂ)).congr ?_
      intro z _
      exact stochasticNormalizedBarePolynomial_coeff_above A hA hMom _ N d g hN
    cases d with
    | zero =>
      refine (differentiableOn_const (0 : ℂ)).congr ?_
      intro z _
      exact stochasticNormalizedBarePolynomial_coeff_zero A hA hMom _ N g
    | succ d =>
      let Q (z : ℂ) := stochasticNormalizedBarePolynomial A hA hMom (0 : T) d (K z) g
      have hQ (j : ℕ) : DifferentiableOn ℂ (fun z ↦ (Q z).coeff j) s := by
        by_cases hj : j < d + 1
        · exact ih j hj d
        · refine (differentiableOn_const (0 : ℂ)).congr ?_
          intro z _
          exact stochasticNormalizedBarePolynomial_coeff_above A hA hMom _ d j g (by omega)
      have hSup (z : ℂ) (j : ℕ) (hj : d < j) : (Q z).coeff j = 0 :=
        stochasticNormalizedBarePolynomial_coeff_above A hA hMom _ d j g hj
      let T₀ : Op →L[ℂ] ℂ := (ContinuousMap.evalCLM ℂ (0 : T)).comp
        (ContinuousLinearMap.apply ℂ C(T, ℂ) (1 : C(T, ℂ)))
      refine (uvMassVertex_expectation_differentiableOn_withGreen hs K hK A hA hMom (monomial 1 (g : ℂ)) Q hQ
        (d + 1) (d + 1) d le_rfl hSup T₀).congr ?_
      intro z _
      exact stochasticNormalizedBarePolynomial_succ_coeff A hA hMom (0 : T) N
        (K z) g (Nat.le_of_not_gt hN)

set_option maxHeartbeats 850000 in
theorem torusNormalizedBareMassPolynomial_differentiableOn (A : Ω → C(T, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ p : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ p) P) (g : ℝ) (d : ℕ) :
    ∀ N, DifferentiableOn ℂ (fun m ↦ (torusNormalizedBareMassPolynomial A hA hMom N g m).coeff d) rightMassHalfPlane := by
  have hK : DifferentiableOn ℂ (torusContinuousMassResolvent (L := L)) rightMassHalfPlane := by
    intro z hz
    have h := torusContinuousMassResolvent_hasDerivAt (L := L) (m := z) hz
    exact @DifferentiableAt.differentiableWithinAt ℂ _ ℂ _ _ Op _ _
      (torusContinuousMassResolvent (L := L)) z rightMassHalfPlane
      (@HasDerivAt.differentiableAt ℂ _ Op _ _ _ _ z h)
  exact torusNormalizedBareMassPolynomial_differentiableOn_withGreen isOpen_rightMassHalfPlane
    (torusContinuousMassResolvent (L := L)) hK A hA hMom g d

end PAM4D
