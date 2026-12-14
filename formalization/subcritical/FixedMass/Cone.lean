import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.CharacteristicFunction
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Identifying laws from positive directions

The comparison in Sections 10–11 tests resolvents against positive
semidefinite directions. Once real analyticity of the candidate and
limiting characteristic functions has been established, equality on an
open cone determines the full finite-dimensional law.
-/

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace FixedMass

theorem measure_eq_of_charFun_eqOn_open {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : AnalyticOnNhd ℝ (charFun μ) univ) (hν : AnalyticOnNhd ℝ (charFun ν) univ)
    {U : Set E} (hU : IsOpen U) (hne : U.Nonempty) (hagree : EqOn (charFun μ) (charFun ν) U) :
    μ = ν := by
  obtain ⟨z, hz⟩ := hne
  apply Measure.ext_of_charFun
  have hevent : ∀ᶠ t in 𝓝 z, t ∈ U := hU.mem_nhds hz
  exact hμ.eq_of_eventuallyEq hν (hevent.mono fun _ ht => hagree ht)

private theorem affine_charFun_analytic {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    (hμ : ∀ a > (0 : ℝ), Integrable (fun x => Real.exp (a * ‖x‖)) μ) (u v : E) :
    AnalyticOnNhd ℝ (fun t : ℝ => charFun μ (u + t • v)) univ := by
  let F (z : ℂ) (x : E) :=
    Complex.exp (((@inner ℝ E _ x u : ℝ) + z * (@inner ℝ E _ x v : ℝ)) * Complex.I)
  let F' (z : ℂ) (x : E) := F z x * ((@inner ℝ E _ x v : ℝ) * Complex.I)
  have hnorm (z : ℂ) (x : E) : ‖F z x‖ ≤ Real.exp (‖z‖ * ‖v‖ * ‖x‖) := by
    unfold F
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im, mul_one, zero_sub,
      Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_add]
    calc
      -(z.im * @inner ℝ E _ x v) ≤ |z.im * @inner ℝ E _ x v| := neg_le_abs _
      _ ≤ ‖z‖ * (‖x‖ * ‖v‖) := by
        rw [abs_mul]
        exact mul_le_mul (Complex.abs_im_le_norm z) (abs_real_inner_le_norm x v)
          (abs_nonneg _) (norm_nonneg _)
      _ = _ := by ring
  have hd : Differentiable ℂ (fun z => ∫ x, F z x ∂μ) := by
    intro z
    let c : ℝ := (‖z‖ + 1) * ‖v‖ + 1
    have hc : 0 < c := by dsimp [c]; positivity
    have hF (w : ℂ) : AEStronglyMeasurable (F w) μ := by
      apply Continuous.aestronglyMeasurable
      unfold F
      fun_prop
    have hz : Integrable (F z) μ := by
      refine (hμ c hc).mono' (hF z) (Eventually.of_forall fun x => (hnorm z x).trans ?_)
      apply Real.exp_le_exp.mpr
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      dsimp [c]
      nlinarith [norm_nonneg v]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
      (bound := fun x => ‖v‖ * Real.exp (c * ‖x‖)) (by norm_num : (0 : ℝ) < 1)
      (Eventually.of_forall hF) hz ?_ ?_ ((hμ c hc).const_mul _) ?_).2.differentiableAt
    · apply Continuous.aestronglyMeasurable
      unfold F' F
      fun_prop
    · refine Eventually.of_forall fun x w hw => ?_
      have hball : ‖w‖ ≤ ‖z‖ + 1 := by
        have hdist : ‖w - z‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        calc
          ‖w‖ = ‖w - z + z‖ := by rw [sub_add_cancel]
          _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
          _ ≤ _ := by linarith
      have hnorm' : ‖F w x‖ ≤ Real.exp (((‖z‖ + 1) * ‖v‖) * ‖x‖) :=
        (hnorm w x).trans (Real.exp_le_exp.mpr <|
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hball (norm_nonneg _))
            (norm_nonneg _))
      have hplane : ‖(@inner ℝ E _ x v : ℂ) * Complex.I‖ ≤ ‖x‖ * ‖v‖ := by
        simpa [norm_mul, Real.norm_eq_abs] using abs_real_inner_le_norm x v
      unfold F'
      rw [norm_mul]
      calc
        _ ≤ Real.exp (((‖z‖ + 1) * ‖v‖) * ‖x‖) * (‖x‖ * ‖v‖) :=
          mul_le_mul hnorm' hplane (norm_nonneg _) (Real.exp_pos _).le
        _ ≤ Real.exp (((‖z‖ + 1) * ‖v‖) * ‖x‖) * (Real.exp ‖x‖ * ‖v‖) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp ‖x‖]) (norm_nonneg v))
            (Real.exp_pos _).le
        _ = _ := by
          change _ = ‖v‖ * Real.exp (c * ‖x‖)
          rw [show c * ‖x‖ = ((‖z‖ + 1) * ‖v‖) * ‖x‖ + ‖x‖ by dsimp [c]; ring,
            Real.exp_add]
          ring
    · refine Eventually.of_forall fun x w _ => ?_
      have hd' := ((hasDerivAt_const w (@inner ℝ E _ x u : ℂ)).add
        ((hasDerivAt_id w).mul_const (@inner ℝ E _ x v : ℂ))).mul_const Complex.I
      simpa [F, F', mul_comm] using hd'.cexp
  intro t _
  have h := ((hd.analyticAt (t : ℂ)).restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt t)
  have hfun : (fun t : ℝ => ∫ x, F (t : ℂ) x ∂μ) = fun t : ℝ => charFun μ (u + t • v) := by
    funext t
    simp [F, charFun_apply, inner_add_right, real_inner_smul_right, Complex.ofReal_add, Complex.ofReal_mul]
  rw [← hfun]
  simpa only [Function.comp_def, Complex.ofRealCLM_apply] using h

/-- Exponential moments of the norm give the required uniqueness along
every affine line, using differentiation under the integral. -/
theorem measure_eq_of_charFun_exp_moments_eqOn_open {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ a > (0 : ℝ), Integrable (fun x => Real.exp (a * ‖x‖)) μ)
    (hν : ∀ a > (0 : ℝ), Integrable (fun x => Real.exp (a * ‖x‖)) ν)
    {U : Set E} (hU : IsOpen U) (hne : U.Nonempty) (hagree : EqOn (charFun μ) (charFun ν) U) :
    μ = ν := by
  obtain ⟨u, hu⟩ := hne
  apply Measure.ext_of_charFun
  funext x
  let v := x - u
  have hzero : (fun t : ℝ => u + t • v) 0 ∈ U := by simpa using hu
  have hcont : Continuous (fun t : ℝ => u + t • v) := by fun_prop
  have hevent : ∀ᶠ t in 𝓝 (0 : ℝ), (fun t : ℝ => u + t • v) t ∈ U :=
    ((hU.preimage hcont).mem_nhds hzero : (fun t : ℝ => u + t • v) ⁻¹' U ∈ 𝓝 0)
  have hline := (affine_charFun_analytic hμ u v).eq_of_eventuallyEq (affine_charFun_analytic hν u v)
    (hevent.mono fun _ ht => hagree ht)
  simpa [v] using congrFun hline 1

private theorem nonneg_basis_has_open_subset {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (basis : EuclideanSpace ℝ (Fin n) ≃L[ℝ] E)
    : ∃ U : Set E, IsOpen U ∧ U.Nonempty ∧ ∀ t ∈ U, ∀ i, 0 ≤ (basis.symm t) i := by
  let U : Set E := {t | ∀ i, 0 < (basis.symm t) i}
  have hU : IsOpen U := by
    rw [show U = ⋂ i : Fin n, {t : E | 0 < EuclideanSpace.proj i (basis.symm t)} by
      ext t
      simp [U]]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
      ((EuclideanSpace.proj i).continuous.comp basis.symm.continuous)
  let ones : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm fun _ => 1
  have hne : U.Nonempty := by
    refine ⟨basis ones, ?_⟩
    intro i
    rw [basis.symm_apply_apply]
    exact zero_lt_one
  refine ⟨U, hU, hne, fun t ht i => ?_⟩
  have hpos : ∀ i, 0 < (basis.symm t) i := ht
  exact (hpos i).le

/-- Positive coefficients in any finite basis suffice. In the resolvent
application the basis vectors are chosen to be positive semidefinite. -/
theorem measure_eq_of_charFun_nonneg_basis {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (basis : EuclideanSpace ℝ (Fin n) ≃L[ℝ] E)
    (hμ : AnalyticOnNhd ℝ (charFun μ) univ) (hν : AnalyticOnNhd ℝ (charFun ν) univ)
    (hagree : ∀ t : EuclideanSpace ℝ (Fin n), (∀ i, 0 ≤ t i) →
      charFun μ (basis t) = charFun ν (basis t)) : μ = ν := by
  obtain ⟨U, hU, hne, hpos⟩ := nonneg_basis_has_open_subset basis
  refine measure_eq_of_charFun_eqOn_open hμ hν hU hne ?_
  intro t ht
  simpa only [basis.apply_symm_apply] using hagree (basis.symm t) (hpos t ht)

theorem measure_eq_of_charFun_nonneg_coordinates {n : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : AnalyticOnNhd ℝ (charFun μ) univ) (hν : AnalyticOnNhd ℝ (charFun ν) univ)
    (hagree : ∀ t : EuclideanSpace ℝ (Fin n), (∀ i, 0 ≤ t i) → charFun μ t = charFun ν t) :
    μ = ν :=
  measure_eq_of_charFun_nonneg_basis (ContinuousLinearEquiv.refl ℝ _) hμ hν hagree

private theorem euclidean_norm_le_sum_abs {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ≤ ∑ i, |x i| := by
  have hx : ∑ i, EuclideanSpace.single i (x i) = x := by
    ext j
    have h := map_sum (EuclideanSpace.proj j) (fun i => EuclideanSpace.single i (x i)) Finset.univ
    change (∑ i, EuclideanSpace.single i (x i)) j = _ at h
    rw [h]
    simp [Fintype.sum_ite_eq']
  calc
    ‖x‖ = ‖∑ i, EuclideanSpace.single i (x i)‖ := by rw [hx]
    _ ≤ ∑ i, ‖EuclideanSpace.single i (x i)‖ := norm_sum_le _ _
    _ = _ := by simp [Real.norm_eq_abs]

/-- Exponential moments in every coordinate give the exponential moments
of the Euclidean norm used in the characteristic-function argument. -/
theorem integrable_exp_norm_of_coordinate {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure μ]
    (hμ : ∀ (i : Fin n) (a : ℝ), 0 < a → Integrable (fun x => Real.exp (a * |x i|)) μ) :
    ∀ a > (0 : ℝ), Integrable (fun x => Real.exp (a * ‖x‖)) μ := by
  intro a ha
  by_cases hn : n = 0
  · subst n
    have hx : ∀ x : EuclideanSpace ℝ (Fin 0), x = 0 := by
      intro x
      ext i
      exact Fin.elim0 i
    simp [hx]
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hint : Integrable (fun x => ∑ i : Fin n, Real.exp ((a * n) * |x i|)) μ :=
    integrable_finset_sum _ (fun i _ => hμ i _ (mul_pos ha hn'))
  refine hint.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
  haveI : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  obtain ⟨i, hi, himax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n)) (fun j => |x j|)
    Finset.univ_nonempty
  have hnorm : ‖x‖ ≤ (n : ℝ) * |x i| := (euclidean_norm_le_sum_abs x).trans <| by
    simpa using Finset.sum_le_sum (g := fun _ => |x i|) (fun j hj => himax j hj)
  exact (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hnorm ha.le])).trans
    (Finset.single_le_sum (fun j _ => (Real.exp_pos ((a * n) * |x j|)).le) hi)

theorem measure_eq_of_charFun_nonneg_coordinates_of_exp_moments {n : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ (i : Fin n) (a : ℝ), 0 < a → Integrable (fun x => Real.exp (a * |x i|)) μ)
    (hν : ∀ (i : Fin n) (a : ℝ), 0 < a → Integrable (fun x => Real.exp (a * |x i|)) ν)
    (hagree : ∀ t : EuclideanSpace ℝ (Fin n), (∀ i, 0 ≤ t i) → charFun μ t = charFun ν t) :
    μ = ν := by
  obtain ⟨U, hU, hne, hpos⟩ := nonneg_basis_has_open_subset
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)))
  refine measure_eq_of_charFun_exp_moments_eqOn_open (integrable_exp_norm_of_coordinate hμ)
    (integrable_exp_norm_of_coordinate hν) hU hne fun t ht => ?_
  exact hagree t (hpos t ht)

/-- Nonnegative directions already determine every coordinate marginal.
Conjugation supplies negative frequencies for each real marginal. -/
theorem coordinate_marginal_eq_of_charFun_nonneg {n : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hagree : ∀ t : EuclideanSpace ℝ (Fin n), (∀ i, 0 ≤ t i) → charFun μ t = charFun ν t)
    (i : Fin n) : μ.map (fun x => x i) = ν.map (fun x => x i) := by
  let π (x : EuclideanSpace ℝ (Fin n)) : ℝ := x i
  have hπ : Measurable π := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.measurable
  have hchar (η : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ) :
      charFun (η.map π) t = charFun η (EuclideanSpace.single i t) := by
    have hf : Continuous (fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) := by fun_prop
    rw [charFun_apply_real, charFun_apply, integral_map hπ.aemeasurable hf.aestronglyMeasurable]
    simp [π, EuclideanSpace.inner_single_right, mul_comm (t : ℂ)]
  have hnonneg (t : ℝ) (ht : 0 ≤ t) : charFun (μ.map π) t = charFun (ν.map π) t := by
    rw [hchar, hchar]
    exact hagree _ fun j => by
      rw [EuclideanSpace.single_apply]
      split <;> simp [ht]
  letI : IsFiniteMeasure (μ.map π) := μ.isFiniteMeasure_map π
  letI : IsFiniteMeasure (ν.map π) := ν.isFiniteMeasure_map π
  change μ.map π = ν.map π
  apply Measure.ext_of_charFun
  funext t
  by_cases ht : 0 ≤ t
  · exact hnonneg t ht
  · have heq := hnonneg (-t) (neg_nonneg.mpr (le_of_not_ge ht))
    simpa using congrArg (starRingEnd ℂ) heq

/-- It suffices that the target has coordinate exponential moments.
All candidate moments follow from equality of coordinate marginals. -/
theorem measure_eq_of_charFun_nonneg_coordinates_of_target_exp_moments {n : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hν : ∀ (i : Fin n) (a : ℝ), 0 < a → Integrable (fun x => Real.exp (a * |x i|)) ν)
    (hagree : ∀ t : EuclideanSpace ℝ (Fin n), (∀ i, 0 ≤ t i) → charFun μ t = charFun ν t) :
    μ = ν := by
  refine measure_eq_of_charFun_nonneg_coordinates_of_exp_moments (fun i a ha => ?_) hν hagree
  let π (x : EuclideanSpace ℝ (Fin n)) : ℝ := x i
  have hπ : Measurable π := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.measurable
  let f (z : ℝ) := Real.exp (a * |z|)
  have hf : Continuous f := by unfold f; fun_prop
  have h₁ : Integrable f (ν.map π) :=
    (integrable_map_measure hf.aestronglyMeasurable hπ.aemeasurable).2 (hν i a ha)
  have h₂ : Integrable f (μ.map π) := by
    rw [coordinate_marginal_eq_of_charFun_nonneg hagree i]
    exact h₁
  exact h₂.comp_aemeasurable hπ.aemeasurable

/-- Weak convergence implies convergence of characteristic functions in
each direction, because their complex-valued integrands are bounded by one. -/
theorem tendsto_charFun_of_probabilityMeasure_tendsto {ι E : Type*} {l : Filter ι}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : ι → ProbabilityMeasure E} {ν : ProbabilityMeasure E}
    (h : Tendsto μ l (𝓝 ν)) (t : E) :
    Tendsto (fun i => charFun (μ i : Measure E) t) l (𝓝 (charFun (ν : Measure E) t)) := by
  let f (x : E) := Complex.exp ((@inner ℝ E _ x t : ℂ) * Complex.I)
  have hnorm (x : E) : ‖f x‖ = 1 := by
    simp [f, Complex.norm_exp, Complex.mul_re]
  let fB : BoundedContinuousFunction E ℂ :=
    BoundedContinuousFunction.mkOfBound ⟨f, by unfold f; fun_prop⟩ 2
    (fun x y => by
      change ‖f x - f y‖ ≤ 2
      exact (norm_sub_le _ _).trans (by rw [hnorm x, hnorm y]; norm_num))
  simpa only [charFun_apply] using
    (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp h fB

private theorem probabilityMeasure_tendsto_of_nonneg_coordinates_of_identification {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {n : ℕ}
    {μ : ι → ProbabilityMeasure (EuclideanSpace ℝ (Fin n))}
    {ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))}
    (hcompact : ∀ s : ℕ → ι, Tendsto s atTop l →
      ∃ (k : ℕ → ℕ) (η : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))),
        StrictMono k ∧ Tendsto (fun j => μ (s (k j))) atTop (𝓝 η))
    (hidentify : ∀ (s : ℕ → ι) (η : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))),
      Tendsto s atTop l → Tendsto (fun j => μ (s j)) atTop (𝓝 η) →
      (∀ t : EuclideanSpace ℝ (Fin n), (∀ i, 0 ≤ t i) →
        charFun (η : Measure (EuclideanSpace ℝ (Fin n))) t =
          charFun (ν : Measure (EuclideanSpace ℝ (Fin n))) t) → η = ν)
    (hchar : ∀ t : EuclideanSpace ℝ (Fin n), (∀ i, 0 ≤ t i) →
      Tendsto (fun i => charFun (μ i : Measure (EuclideanSpace ℝ (Fin n))) t) l
        (𝓝 (charFun (ν : Measure (EuclideanSpace ℝ (Fin n))) t))) :
    Tendsto μ l (𝓝 ν) := by
  apply Filter.tendsto_of_subseq_tendsto
  intro s hs
  obtain ⟨k, η, hk, hη⟩ := hcompact s hs
  have hs' := hs.comp hk.tendsto_atTop
  have heq : η = ν := by
    refine hidentify (s ∘ k) η hs' hη fun t ht => ?_
    exact tendsto_nhds_unique (tendsto_charFun_of_probabilityMeasure_tendsto hη t)
      ((hchar t ht).comp hs')
  exact ⟨k, heq ▸ hη⟩

/-- The finite-dimensional subsequence argument from the real-axis
comparison. `hcompact` supplies Prokhorov for the tested finite-dimensional
laws, and `hanalytic` concerns only their weak subsequential limits. -/
theorem probabilityMeasure_tendsto_of_nonneg_coordinates {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {n : ℕ}
    {μ : ι → ProbabilityMeasure (EuclideanSpace ℝ (Fin n))}
    {ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))}
    (hcompact : ∀ s : ℕ → ι, Tendsto s atTop l →
      ∃ (k : ℕ → ℕ) (η : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))),
        StrictMono k ∧ Tendsto (fun j => μ (s (k j))) atTop (𝓝 η))
    (hanalytic : ∀ (s : ℕ → ι) (η : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))),
      Tendsto s atTop l → Tendsto (fun j => μ (s j)) atTop (𝓝 η) →
        AnalyticOnNhd ℝ (charFun (η : Measure (EuclideanSpace ℝ (Fin n)))) univ)
    (hν : AnalyticOnNhd ℝ (charFun (ν : Measure (EuclideanSpace ℝ (Fin n)))) univ)
    (hchar : ∀ t : EuclideanSpace ℝ (Fin n), (∀ i, 0 ≤ t i) →
      Tendsto (fun i => charFun (μ i : Measure (EuclideanSpace ℝ (Fin n))) t) l
        (𝓝 (charFun (ν : Measure (EuclideanSpace ℝ (Fin n))) t))) :
    Tendsto μ l (𝓝 ν) :=
  probabilityMeasure_tendsto_of_nonneg_coordinates_of_identification hcompact
    (fun s η hs hη heq => ProbabilityMeasure.toMeasure_injective <|
      measure_eq_of_charFun_nonneg_coordinates (hanalytic s η hs hη) hν heq) hchar

/-- The same argument with coordinate exponential moments of the weak
limits. The approximating real resolvents need no moment bound. -/
theorem probabilityMeasure_tendsto_of_nonneg_coordinates_of_exp_moments {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {n : ℕ}
    {μ : ι → ProbabilityMeasure (EuclideanSpace ℝ (Fin n))}
    {ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))}
    (hcompact : ∀ s : ℕ → ι, Tendsto s atTop l →
      ∃ (k : ℕ → ℕ) (η : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))),
        StrictMono k ∧ Tendsto (fun j => μ (s (k j))) atTop (𝓝 η))
    (hmoment : ∀ (s : ℕ → ι) (η : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))),
      Tendsto s atTop l → Tendsto (fun j => μ (s j)) atTop (𝓝 η) →
        ∀ (i : Fin n) (a : ℝ), 0 < a →
          Integrable (fun x : EuclideanSpace ℝ (Fin n) => Real.exp (a * |x i|)) (η : Measure _))
    (hν : ∀ (i : Fin n) (a : ℝ), 0 < a →
      Integrable (fun x : EuclideanSpace ℝ (Fin n) => Real.exp (a * |x i|)) (ν : Measure _))
    (hchar : ∀ t : EuclideanSpace ℝ (Fin n), (∀ i, 0 ≤ t i) →
      Tendsto (fun i => charFun (μ i : Measure (EuclideanSpace ℝ (Fin n))) t) l
        (𝓝 (charFun (ν : Measure (EuclideanSpace ℝ (Fin n))) t))) :
    Tendsto μ l (𝓝 ν) :=
  probabilityMeasure_tendsto_of_nonneg_coordinates_of_identification hcompact
    (fun s η hs hη heq => ProbabilityMeasure.toMeasure_injective <|
      measure_eq_of_charFun_nonneg_coordinates_of_exp_moments (hmoment s η hs hη) hν heq) hchar

/-- Sequential tightness and convergence in nonnegative directions are
enough when the limiting law has coordinate exponential moments. -/
theorem probabilityMeasure_tendsto_of_nonneg_coordinates_of_target_exp_moments
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {n : ℕ}
    {μ : ι → ProbabilityMeasure (EuclideanSpace ℝ (Fin n))}
    {ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))}
    (hcompact : ∀ s : ℕ → ι, Tendsto s atTop l →
      ∃ (k : ℕ → ℕ) (η : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))),
        StrictMono k ∧ Tendsto (fun j => μ (s (k j))) atTop (𝓝 η))
    (hν : ∀ (i : Fin n) (a : ℝ), 0 < a →
      Integrable (fun x : EuclideanSpace ℝ (Fin n) => Real.exp (a * |x i|)) (ν : Measure _))
    (hchar : ∀ t : EuclideanSpace ℝ (Fin n), (∀ i, 0 ≤ t i) →
      Tendsto (fun i => charFun (μ i : Measure (EuclideanSpace ℝ (Fin n))) t) l
        (𝓝 (charFun (ν : Measure (EuclideanSpace ℝ (Fin n))) t))) :
    Tendsto μ l (𝓝 ν) :=
  probabilityMeasure_tendsto_of_nonneg_coordinates_of_identification hcompact
    (fun _ _ _ _ heq => ProbabilityMeasure.toMeasure_injective <|
      measure_eq_of_charFun_nonneg_coordinates_of_target_exp_moments hν heq) hchar

end FixedMass
