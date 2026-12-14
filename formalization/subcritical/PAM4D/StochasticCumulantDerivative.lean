import PAM4D.MomentEnvelope
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Stochastic differentiation of finite cumulants

Every moment block is differentiated under the probability integral using
a uniform polynomial moment envelope.
-/

open Finset Function MeasureTheory Filter
open scoped BigOperators Classical

noncomputable section
namespace PAM4D

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem product_update_single {V S : Type*} [Fintype V] [CommMonoid S]
    (f : V → S) (i : V) (x : S) :
    (∏ j, update f i x j) = (∏ j ∈ Finset.univ.erase i, f j) * x := by
  rw [Finset.prod_update_of_mem (Finset.mem_univ _), Finset.erase_eq, mul_comm]

/-- Local differentiation under a finite sample product, with one common
integrable power dominating each derivative summand. -/
theorem dominated_sample_product_hasDerivAt {W : Type*} [Fintype W]
    (X Y : W → ℝ → Ω → ℂ) {t ε : ℝ} (hε : 0 < ε) {B : Ω → ℝ}
    (hPow : ∀ n : ℕ, Integrable (fun ω ↦ B ω ^ n) P)
    (hX : ∀ i r, Measurable (X i r)) (hY : ∀ i, Measurable (Y i t))
    (hBound : ∀ ω r, r ∈ Metric.ball t ε → ∀ i, ‖X i r ω‖ ≤ B ω ∧ ‖Y i r ω‖ ≤ B ω)
    (hd : ∀ ω r, r ∈ Metric.ball t ε → ∀ i, HasDerivAt (fun s ↦ X i s ω) (Y i r ω) r) :
    HasDerivAt (fun r ↦ ∫ ω, ∏ i, X i r ω ∂P)
      (∫ ω, ∑ i, ∏ j, update (fun k ↦ X k t ω) i (Y i t ω) j ∂P) t := by
  let F (r : ℝ) (ω : Ω) := ∏ i, X i r ω
  let D (r : ℝ) (ω : Ω) := ∑ i, ∏ j, update (fun k ↦ X k r ω) i (Y i r ω) j
  have hF (r : ℝ) : Measurable (F r) := Finset.measurable_prod _ fun i _ ↦ hX i r
  have hD : Measurable (D t) := by
    refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_prod _ fun j _ ↦ ?_
    by_cases h : j = i
    · subst j
      simpa only [update_self] using hY i
    · simpa only [update_of_ne h] using hX j t
  have hFint : Integrable (F t) P := by
    refine (hPow (Fintype.card W)).mono' (hF t).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [show ‖F t ω‖ = ∏ i, ‖X i t ω‖ by simp only [F, norm_prod]]
    exact (Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _)
      (fun i _ ↦ (hBound ω t (Metric.mem_ball_self hε) i).1)).trans_eq (by simp)
  have hDiff (ω : Ω) (r : ℝ) (hr : r ∈ Metric.ball t ε) : HasDerivAt (fun s ↦ F s ω) (D r ω) r := by
    have h : HasDerivAt (fun s ↦ F s ω)
        (∑ i, (∏ j ∈ Finset.univ.erase i, X j r ω) * Y i r ω) r :=
      HasDerivAt.finset_prod (fun i _ ↦ hd ω r hr i)
    apply h.congr_deriv
    exact Finset.sum_congr rfl fun i _ ↦ (product_update_single (fun k ↦ X k r ω) i (Y i r ω)).symm
  have hDom (ω : Ω) (r : ℝ) (hr : r ∈ Metric.ball t ε) :
      ‖D r ω‖ ≤ (Fintype.card W : ℝ) * B ω ^ Fintype.card W := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : W, B ω ^ Fintype.card W := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_prod]
        calc
          _ ≤ ∏ _ : W, B ω := by
            refine Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ ?_)
            by_cases h : j = i
            · subst j
              simpa only [update_self] using (hBound ω r hr i).2
            · simpa only [update_of_ne h] using (hBound ω r hr j).1
          _ = _ := by simp
      _ = _ := by simp [nsmul_eq_mul]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hε
    (.of_forall fun r ↦ (hF r).aestronglyMeasurable) hFint hD.aestronglyMeasurable
    (.of_forall hDom) ((hPow _).const_mul _) (.of_forall hDiff)).2

variable {V : Type*} [Fintype V]

noncomputable local instance stochasticPartitions : Fintype (Setoid V) := diagramPartitionsFintype V

noncomputable local instance stochasticPartitionBlocks (p : Setoid V) : Fintype (Quotient p) :=
  Fintype.ofFinite (Quotient p)

private abbrev StochasticBlock (p : Setoid V) (b : Quotient p) := {v : V // Quotient.mk p v = b}

/-- Differentiation of the actual probability cumulant amounts to
insertion of the sample tangent in each slot. -/
theorem uvOrderedCumulant_hasDerivAt_dominated
    (X Y : V → ℝ → Ω → ℂ) {t ε : ℝ} (hε : 0 < ε) {B : Ω → ℝ}
    (hPow : ∀ n : ℕ, Integrable (fun ω ↦ B ω ^ n) P)
    (hX : ∀ i r, Measurable (X i r)) (hY : ∀ i, Measurable (Y i t))
    (hBound : ∀ ω r, r ∈ Metric.ball t ε → ∀ i, ‖X i r ω‖ ≤ B ω ∧ ‖Y i r ω‖ ≤ B ω)
    (hd : ∀ ω r, r ∈ Metric.ball t ε → ∀ i, HasDerivAt (fun s ↦ X i s ω) (Y i r ω) r) :
    HasDerivAt (fun r ↦ uvOrderedCumulant P (fun i ↦ X i r))
      (∑ i, uvOrderedCumulant P (update (fun j ↦ X j t) i (Y i t))) t := by
  let M (p : Setoid V) (b : Quotient p) (e : V → Ω → ℂ) :=
    ∫ ω, ∏ j : StochasticBlock p b, e j.1 ω ∂P
  let F (p : Setoid V) (e : V → Ω → ℂ) := ∏ b : Quotient p, M p b e
  let U (i : V) := update (fun j ↦ X j t) i (Y i t)
  have hBlock (p : Setoid V) (b : Quotient p) :
      HasDerivAt (fun r ↦ M p b (fun j ↦ X j r)) (∑ i : StochasticBlock p b, M p b (U i.1)) t := by
    letI : DecidableEq (StochasticBlock p b) := fun a b ↦ Classical.propDecidable (a = b)
    have h := dominated_sample_product_hasDerivAt (P := P)
      (fun i : StochasticBlock p b ↦ X i.1) (fun i : StochasticBlock p b ↦ Y i.1)
      hε hPow (fun i r ↦ hX i.1 r) (fun i ↦ hY i.1)
      (fun ω r hr i ↦ hBound ω r hr i.1) (fun ω r hr i ↦ hd ω r hr i.1)
    have hFun (i : StochasticBlock p b) (ω : Ω) (j : StochasticBlock p b) :
        update (fun k : StochasticBlock p b ↦ X k.1 t ω) i (Y i.1 t ω) j = U i.1 j.1 ω := by
      by_cases he : j = i
      · subst j
        simp [U]
      · have hv : j.1 ≠ i.1 := fun e ↦ he (Subtype.ext e)
        simp [U, he, hv]
    apply h.congr_deriv
    have hEq :
        (∫ ω, ∑ i : StochasticBlock p b, ∏ j : StochasticBlock p b,
          update (fun k : StochasticBlock p b ↦ X k.1 t ω) i (Y i.1 t ω) j ∂P) =
        ∫ ω, ∑ i : StochasticBlock p b, ∏ j : StochasticBlock p b, U i.1 j.1 ω ∂P := by
      apply integral_congr_ae
      exact .of_forall fun ω ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.prod_congr rfl fun j _ ↦ hFun i ω j
    refine hEq.trans ?_
    rw [integral_finset_sum]
    intro i _
    have hMeas : Measurable (fun ω ↦ ∏ j : StochasticBlock p b, U i.1 j.1 ω) := by
      refine Finset.measurable_prod _ fun j _ ↦ ?_
      by_cases hj : j.1 = i.1
      · simpa only [U, hj, update_self] using hY i.1
      · simpa only [U, update_of_ne hj] using hX j.1 t
    refine (hPow (Fintype.card (StochasticBlock p b))).mono' hMeas.aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    rw [norm_prod]
    calc
      _ ≤ ∏ _ : StochasticBlock p b, B ω := by
        refine Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ ?_)
        by_cases hj : j.1 = i.1
        · simpa only [U, hj, update_self] using (hBound ω t (Metric.mem_ball_self hε) i.1).2
        · simpa only [U, update_of_ne hj] using (hBound ω t (Metric.mem_ball_self hε) j.1).1
      _ = _ := by simp
  have hFactor (p : Setoid V) (b : Quotient p) (i : StochasticBlock p b) :
      F p (U i.1) =
        (∏ c ∈ Finset.univ.erase b, M p c (fun j ↦ X j t)) * M p b (U i.1) := by
    have hOther (c : Quotient p) (hc : c ∈ Finset.univ.erase b) : M p c (U i.1) = M p c (fun j ↦ X j t) := by
      apply integral_congr_ae
      refine .of_forall fun ω ↦ Finset.prod_congr rfl fun j _ ↦ ?_
      have hne : j.1 ≠ i.1 := by
        intro he
        exact (Finset.ne_of_mem_erase hc) (j.2.symm.trans ((congrArg (Quotient.mk p) he).trans i.2))
      exact congrFun (update_of_ne hne (Y i.1 t) (fun j ↦ X j t)) ω
    change (∏ c : Quotient p, M p c (U i.1)) = _
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ b)]
    exact congrArg (· * M p b (U i.1)) (Finset.prod_congr rfl hOther)
  have hPart (p : Setoid V) : HasDerivAt (fun r ↦ F p (fun j ↦ X j r)) (∑ i, F p (U i)) t := by
    have h : HasDerivAt (fun r ↦ F p (fun j ↦ X j r))
        (∑ b : Quotient p, (∏ c ∈ Finset.univ.erase b, M p c (fun j ↦ X j t)) *
          (∑ i : StochasticBlock p b, M p b (U i.1))) t :=
      HasDerivAt.finset_prod (fun b _ ↦ hBlock p b)
    apply h.congr_deriv
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_sigma']
    exact (Finset.sum_congr rfl fun i _ ↦ (hFactor p i.1 i.2).symm).trans
      ((Equiv.sigmaFiberEquiv (Quotient.mk p)).sum_comp (fun i ↦ F p (U i)))
  have h : HasDerivAt (fun r ↦ ∑ p : Setoid V, (diagramPartitionWeight p : ℂ) * F p (fun j ↦ X j r))
      (∑ p : Setoid V, (diagramPartitionWeight p : ℂ) * ∑ i, F p (U i)) t :=
    HasDerivAt.sum (fun p _ ↦ (hPart p).const_mul (diagramPartitionWeight p : ℂ))
  apply h.congr_deriv
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

end PAM4D
