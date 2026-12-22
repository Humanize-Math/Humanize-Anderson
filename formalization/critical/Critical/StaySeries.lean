import Critical.Fourier
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Centered quadratic series in the first-contact estimate

For a finite set the squared norm is the exact covariance double sum.
Fatou's lemma passes a uniform bound to the limit without summability
of the absolute values of the covariances. Dominated convergence for
the partial sums justifies subtraction of their expectations.
-/
noncomputable section
namespace Critical.Stay
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal
set_option maxHeartbeats 850000

variable {Ω : Type*} [MeasurableSpace Ω]

def centeredPair (Q : ProbabilityMeasure Ω) (F : Grid 4 → Ω → ℂ) (j : Grid 4) (x : Ω) :=
  F j x - ∫ w, F j w ∂(Q : Measure Ω)

private theorem covariance_square (t : Finset (Grid 4)) (J : Grid 4 → ℝ)
    (u : Grid 4 → ℂ) :
    ‖∑ j ∈ t, (J j:ℂ)*u j‖^2 =
      ∑ i ∈ t, ∑ j ∈ t, J i * J j * (conj (u i)*u j).re := by
  let z := ∑ j ∈ t, (J j:ℂ)*u j
  have he : ‖z‖^2 = (conj z*z).re := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re]
  rw [he]
  unfold z
  rw [map_sum,Finset.sum_mul,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul,Complex.conj_ofReal,mul_mul_mul_comm,← Complex.ofReal_mul,Complex.re_ofReal_mul]

theorem covariance_integral (Q : ProbabilityMeasure Ω) (U : Grid 4 → Ω → ℂ)
    (J : Grid 4 → ℝ) (t : Finset (Grid 4))
    (hi : ∀ i j, Integrable (fun x => conj (U i x)*U j x) (Q : Measure Ω)) :
    Integrable (fun x => ‖∑ j ∈ t, (J j:ℂ)*U j x‖^2) (Q : Measure Ω) ∧
      (∫ x, ‖∑ j ∈ t, (J j:ℂ)*U j x‖^2 ∂(Q : Measure Ω)) =
        ∑ i ∈ t, ∑ j ∈ t, J i * J j *
          (∫ x, conj (U i x)*U j x ∂(Q : Measure Ω)).re := by
  let f (i j : Grid 4) (x : Ω) := J i * J j * (conj (U i x)*U j x).re
  have he (x : Ω) : ‖∑ j ∈ t, (J j:ℂ)*U j x‖^2 =
      ∑ i ∈ t, ∑ j ∈ t, f i j x := covariance_square t J fun j => U j x
  have hm (i j) : Integrable (f i j) (Q : Measure Ω) := (hi i j).re.const_mul _
  have ht (i) : Integrable (fun x => ∑ j ∈ t, f i j x) (Q : Measure Ω) :=
    integrable_finset_sum t fun j _ => hm i j
  simp_rw [he]
  refine ⟨integrable_finset_sum t (fun i _ => ht i),?_⟩
  rw [integral_finset_sum t (fun i _ => ht i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum t (fun j _ => hm i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold f
  rw [integral_const_mul]
  exact congrArg (J i * J j * ·) (integral_re (hi i j))

private theorem bounded_second {μ : Measure Ω} {A : ℝ} {Y : ℕ → Ω → ℂ} {Z : Ω → ℂ}
    (hi : ∀ n, Integrable (fun x => ‖Y n x‖^2) μ)
    (hs : ∀ x, Tendsto (fun n => Y n x) atTop (𝓝 (Z x)))
    (hb : ∀ n, (∫ x, ‖Y n x‖^2 ∂μ) ≤ A) :
    Integrable (fun x => ‖Z x‖^2) μ ∧ (∫ x, ‖Z x‖^2 ∂μ) ≤ A := by
  have ha : 0 ≤ A := (integral_nonneg (fun _ => sq_nonneg _)).trans (hb 0)
  have ht (x) : Tendsto (fun n => ‖Y n x‖^2) atTop (𝓝 (‖Z x‖^2)) :=
    (hs x).norm.pow 2
  have hm : AEStronglyMeasurable (fun x => ‖Z x‖^2) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hi n).aestronglyMeasurable)
      (.of_forall ht)
  have hu : (∫⁻ x, ENNReal.ofReal (‖Z x‖^2) ∂μ) ≤ ENNReal.ofReal A := by
    have he (x) : liminf (fun n => ENNReal.ofReal (‖Y n x‖^2)) atTop =
        ENNReal.ofReal (‖Z x‖^2) := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (ht x)).liminf_eq
    simp_rw [← he]
    refine (lintegral_liminf_le' (fun n => (hi n).aemeasurable.ennreal_ofReal)).trans ?_
    rw [liminf_eq_iSup_iInf_of_nat]
    refine iSup_le fun n => iInf₂_le_of_le n le_rfl ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hb n)
  have hz : Integrable (fun x => ‖Z x‖^2) μ :=
    ⟨hm,(hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg _)).mpr
      (hu.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hz,(ENNReal.ofReal_le_ofReal_iff ha).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hz (.of_forall fun _ => sq_nonneg _)]
  exact hu

theorem centered_series (Q : ProbabilityMeasure Ω) (F : Grid 4 → Ω → ℂ)
    (J : Grid 4 → ℝ) (Z : Ω → ℂ) {A : ℝ}
    (hi : ∀ i j, Integrable (fun x => conj (centeredPair Q F i x)*centeredPair Q F j x)
      (Q : Measure Ω))
    (hs : ∀ x, HasSum (fun j => (J j:ℂ)*centeredPair Q F j x) (Z x))
    (hb : ∀ t : Finset (Grid 4), (∑ i ∈ t, ∑ j ∈ t, J i * J j *
      (∫ x, conj (centeredPair Q F i x)*centeredPair Q F j x ∂(Q : Measure Ω)).re) ≤ A) :
    Integrable (fun x => ‖Z x‖^2) (Q : Measure Ω) ∧
      (∫ x, ‖Z x‖^2 ∂(Q : Measure Ω)) ≤ A := by
  obtain ⟨v,hv⟩ := (atTop : Filter (Finset (Grid 4))).exists_seq_tendsto
  have hc (n) := covariance_integral Q (centeredPair Q F) J (v n) hi
  refine bounded_second (Y := fun n x => ∑ j ∈ v n, (J j:ℂ)*centeredPair Q F j x)
    (fun n => (hc n).1) (fun x => ?_) (fun n => (hc n).2.trans_le (hb (v n)))
  exact (show Tendsto (fun t : Finset (Grid 4) => ∑ j ∈ t, (J j:ℂ)*centeredPair Q F j x)
    atTop (𝓝 (Z x)) from hs x).comp hv

theorem centered_sum (Q : ProbabilityMeasure Ω) (F : Grid 4 → Ω → ℂ) (J : Grid 4 → ℝ)
    (X : Ω → ℂ) {D : Ω → ℝ}
    (hi : ∀ j, Integrable (F j) (Q : Measure Ω))
    (hs : ∀ x, HasSum (fun j => (J j:ℂ)*F j x) (X x))
    (hD : Integrable D (Q : Measure Ω))
    (hb : ∀ x (t : Finset (Grid 4)), ‖∑ j ∈ t, (J j:ℂ)*F j x‖ ≤ D x) :
    ∀ x, HasSum (fun j => (J j:ℂ)*centeredPair Q F j x)
      (X x - ∫ w, X w ∂(Q : Measure Ω)) := by
  let U (t : Finset (Grid 4)) (x : Ω) := ∑ j ∈ t, (J j:ℂ)*F j x
  have hu (t) : Integrable (U t) (Q : Measure Ω) :=
    integrable_finset_sum t fun j _ => (hi j).const_mul _
  have ht : Tendsto (fun t => ∫ x, U t x ∂(Q : Measure Ω)) atTop
      (𝓝 (∫ x, X x ∂(Q : Measure Ω))) :=
    tendsto_integral_filter_of_dominated_convergence D
      (.of_forall fun t => (hu t).aestronglyMeasurable)
      (.of_forall fun t => .of_forall fun x => hb x t) hD (.of_forall hs)
  have hsum : HasSum (fun j => (J j:ℂ) * ∫ w, F j w ∂(Q : Measure Ω))
      (∫ x, X x ∂(Q : Measure Ω)) := by
    have he (t : Finset (Grid 4)) : (∫ x, U t x ∂(Q : Measure Ω)) =
        ∑ j ∈ t, (J j:ℂ) * ∫ w, F j w ∂(Q : Measure Ω) := by
      unfold U
      rw [integral_finset_sum t (fun j _ => (hi j).const_mul (J j : ℂ))]
      exact Finset.sum_congr rfl fun _ _ => integral_const_mul _ _
    simp_rw [he] at ht
    exact ht
  intro x
  simpa only [centeredPair,mul_sub] using (hs x).sub hsum

end Critical.Stay
