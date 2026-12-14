import FixedMass.ActivationDecisionDensity
import Mathlib.Analysis.BoundedVariation

/-! Score of the actual smooth activation applied to a Rayleigh test. -/

open MeasureTheory Set
open scoped NNReal

noncomputable section
namespace FixedMass

/-- A uniform perturbation estimate on unit tests gives a Lipschitz
Rayleigh infimum along the Gaussian coordinate. -/
theorem lipschitzWith_rayleighInf {S : Type*} [Nonempty S]
    (f : ℝ → S → ℝ) (K : ℝ≥0)
    (hBound : ∀ t, BddBelow (Set.range (f t)))
    (hLip : ∀ s t u, |f s u - f t u| ≤ K * |s - t|) :
    LipschitzWith K (fun t ↦ sInf (Set.range (f t))) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  simpa only [Real.dist_eq] using rayleighInf_sub_le (f s) (f t) (hBound s) (hBound t)
    (hLip s t)

namespace ActivationDecision

private theorem activationProfile_differentiable : Differentiable ℝ activationProfile :=
  (activationProfile_contDiff (n := 1)).differentiable (by norm_num)

/-- A decision using the manuscript's rescaled Rayleigh parameter
`z=(e-4δ)/δ`. The spectral event `D` contains the transition region. -/
def ofRayleigh (A L : ℝ) (K : ℝ≥0) (z : ℝ → ℝ) (D : Set ℝ) : ActivationDecision :=
  ⟨fun t ↦ activationProfile (z t),
    fun t ↦ deriv activationProfile (z t) * deriv z t,
    fun t ↦ D.indicator (fun _ ↦ K * (8 * (A * L) ^ 2)) t⟩

theorem hasDerivAt_ofRayleigh (A L : ℝ) (K : ℝ≥0) (z : ℝ → ℝ) (D : Set ℝ)
    (t : ℝ) (h : DifferentiableAt ℝ z t) :
    HasDerivAt (ofRayleigh A L K z D).probability
      ((ofRayleigh A L K z D).probabilityDeriv t) t :=
  (activationProfile_differentiable (z t)).hasDerivAt.comp t h.hasDerivAt

theorem ae_hasDerivAt_ofRayleigh (A L : ℝ) (K : ℝ≥0) (z : ℝ → ℝ) (D : Set ℝ)
    (h : LipschitzWith K z) :
    ∀ᵐ t : ℝ, HasDerivAt (ofRayleigh A L K z D).probability
      ((ofRayleigh A L K z D).probabilityDeriv t) t := by
  filter_upwards [h.ae_differentiableAt_real] with t ht
  exact hasDerivAt_ofRayleigh A L K z D t ht

theorem ofRayleigh_probability_nonneg (A L : ℝ) (K : ℝ≥0) (z : ℝ → ℝ) (D : Set ℝ)
    (t : ℝ) : 0 ≤ (ofRayleigh A L K z D).probability t :=
  activationProfile_nonneg _

theorem ofRayleigh_probability_le_one (A L : ℝ) (K : ℝ≥0) (z : ℝ → ℝ) (D : Set ℝ)
    (t : ℝ) : (ofRayleigh A L K z D).probability t ≤ 1 :=
  activationProfile_le_one _

theorem ofRayleigh_score_nonneg (A L : ℝ) (K : ℝ≥0) (z : ℝ → ℝ) (D : Set ℝ)
    (t : ℝ) : 0 ≤ (ofRayleigh A L K z D).relativeScore t := by
  simp only [ofRayleigh]
  by_cases ht : t ∈ D
  · rw [indicator_of_mem ht]
    positivity
  · rw [indicator_of_not_mem ht]

theorem ofRayleigh_probability_le_indicator (A L : ℝ) (K : ℝ≥0)
    (z : ℝ → ℝ) (D : Set ℝ) (t : ℝ) (hSupport : z t < 1 → t ∈ D) :
    (ofRayleigh A L K z D).probability t ≤ D.indicator (fun _ ↦ (1 : ℝ)) t := by
  by_cases ht : t ∈ D
  · rw [indicator_of_mem ht]
    exact ofRayleigh_probability_le_one A L K z D t
  · rw [indicator_of_not_mem ht]
    exact (activationProfile_eq_zero (le_of_not_gt fun hlt ↦ ht (hSupport hlt))).le

/-- The derivative of either conditional outcome has a relative term
on the spectral event and an exponentially small additive term. -/
theorem abs_ofRayleigh_probabilityDeriv_le {A L : ℝ} (hA : 0 < A) (hL : 0 < L)
    (hAL : 1 ≤ A * L) (K : ℝ≥0) (z : ℝ → ℝ) (D : Set ℝ)
    (hLip : LipschitzWith K z) (t : ℝ) (hD : z t ∈ Ioo (0 : ℝ) 1 → t ∈ D) :
    |(ofRayleigh A L K z D).probabilityDeriv t| ≤
      (ofRayleigh A L K z D).relativeScore t *
        ((ofRayleigh A L K z D).probability t *
          (1 - (ofRayleigh A L K z D).probability t)) +
      D.indicator (fun _ ↦ K * (32 * Real.exp 2 * Real.exp (-(A * L)))) t := by
  simp only [ofRayleigh, abs_mul]
  by_cases ht : t ∈ D
  · rw [indicator_of_mem ht, indicator_of_mem ht]
    have hDz : |deriv z t| ≤ K := by
      simpa only [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz (x₀ := t) hLip
    calc
      _ ≤ |deriv activationProfile (z t)| * K :=
        mul_le_mul_of_nonneg_left hDz (abs_nonneg _)
      _ ≤ (8 * (A * L) ^ 2 * (activationProfile (z t) * (1 - activationProfile (z t))) +
          32 * Real.exp 2 * Real.exp (-(A * L))) * K :=
        mul_le_mul_of_nonneg_right (activationScore_bound hA hL hAL (z t)) K.coe_nonneg
      _ = _ := by ring
  · rw [indicator_of_not_mem ht, indicator_of_not_mem ht,
      activationProfile_deriv_zero_of_not_mem (fun hz ↦ ht (hD hz))]
    simp

/-- A coarse companion bound for the separately averaged decision of
the inserted point. -/
theorem abs_ofRayleigh_probabilityDeriv_le_indicator (K : ℝ≥0)
    (z : ℝ → ℝ) (D : Set ℝ) (hLip : LipschitzWith K z) (t : ℝ)
    (hD : z t ∈ Ioo (0 : ℝ) 1 → t ∈ D) :
    |(ofRayleigh 1 1 K z D).probabilityDeriv t| ≤
      (K : ℝ) * (8 + 32 * Real.exp 2) * D.indicator (fun _ ↦ (1 : ℝ)) t := by
  have h := abs_ofRayleigh_probabilityDeriv_le (A := 1) (L := 1)
    (by norm_num) (by norm_num) (by norm_num) K z D hLip t hD
  apply h.trans
  simp only [ofRayleigh]
  by_cases ht : t ∈ D
  · simp only [indicator_of_mem ht, one_mul, one_pow, mul_one]
    have h₀ := activationProfile_nonneg (z t)
    have h₁ := activationProfile_le_one (z t)
    have hp : activationProfile (z t) * (1 - activationProfile (z t)) ≤ 1 :=
      (mul_le_of_le_one_left (sub_nonneg.mpr h₁) h₁).trans (by linarith)
    have he : Real.exp (-(1 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    calc
      _ ≤ ((K : ℝ) * 8) * 1 + K * (32 * Real.exp 2 * 1) :=
        add_le_add (mul_le_mul_of_nonneg_left hp (by positivity))
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by positivity)) K.coe_nonneg)
      _ = _ := by ring
  · simp [indicator_of_not_mem ht]

end ActivationDecision

namespace ActivationDecisionTree

/-- Quantification over every node, with its remaining number of
later decisions. -/
def AllNodes (P : ℕ → ActivationDecision → Prop) : {n : ℕ} → ActivationDecisionTree n → Prop
  | _, .empty => True
  | _, .split (n := n) d next => P n d ∧ ∀ b, (next b).AllNodes P

theorem ae_hasDerivs_of_allNodes {n : ℕ} (tree : ActivationDecisionTree n)
    {P : ℕ → ActivationDecision → Prop} (h : tree.AllNodes P)
    (hDeriv : ∀ i d, P i d → ∀ᵐ t : ℝ, HasDerivAt d.probability (d.probabilityDeriv t) t) :
    ∀ᵐ t : ℝ, tree.HasDerivs t := by
  induction tree with
  | empty => exact Filter.Eventually.of_forall fun _ ↦ trivial
  | split d next ih =>
    filter_upwards [hDeriv _ d h.1, ih false (h.2 false), ih true (h.2 true)] with t hd h₀ h₁
    change HasDerivAt d.probability (d.probabilityDeriv t) t ∧ _
    exact ⟨hd, fun b ↦ by cases b <;> assumption⟩

theorem scoreBound_of_allNodes {n : ℕ} (tree : ActivationDecisionTree n) (err : ℕ → ℝ)
    (t : ℝ) {P : ℕ → ActivationDecision → Prop} (h : tree.AllNodes P)
    (hNode : ∀ i d, P i d → 0 ≤ d.probability t ∧ d.probability t ≤ 1 ∧
      0 ≤ d.relativeScore t ∧ |d.probabilityDeriv t| ≤
        d.relativeScore t * (d.probability t * (1 - d.probability t)) + err i) :
    tree.ScoreBound err t := by
  induction tree with
  | empty => trivial
  | split d next ih =>
    obtain ⟨hp₀, hp₁, hs, hd⟩ := hNode _ d h.1
    exact ⟨hp₀, hp₁, hs, hd, fun b ↦ ih b (h.2 b)⟩

/-- Every fixed history differentiates almost everywhere whenever its
conditional Bernoulli factors are formed from Lipschitz Rayleigh
parameters using the smooth activation probability. -/
theorem ae_hasDerivs_of_rayleigh {n : ℕ} (tree : ActivationDecisionTree n) (A L : ℝ)
    (K : ℕ → ℝ≥0)
    (h : tree.AllNodes fun i d ↦ ∃ z D,
      d = ActivationDecision.ofRayleigh A L (K i) z D ∧ LipschitzWith (K i) z) :
    ∀ᵐ t : ℝ, tree.HasDerivs t := by
  apply tree.ae_hasDerivs_of_allNodes h
  rintro i d ⟨z, D, rfl, hLip⟩
  exact ActivationDecision.ae_hasDerivAt_ofRayleigh A L (K i) z D hLip

/-- The nodewise activation bound controls the derivative of the
entire conditional density, with the exponential error summed over
the candidate list. -/
theorem scoreBound_of_rayleigh {n : ℕ} (tree : ActivationDecisionTree n)
    {A L : ℝ} (hA : 0 < A) (hL : 0 < L) (hAL : 1 ≤ A * L)
    (K : ℕ → ℝ≥0) (t : ℝ)
    (h : tree.AllNodes fun i d ↦ ∃ z D,
      d = ActivationDecision.ofRayleigh A L (K i) z D ∧ LipschitzWith (K i) z ∧
        (z t ∈ Ioo (0 : ℝ) 1 → t ∈ D)) :
    tree.ScoreBound (fun i ↦ K i * (32 * Real.exp 2 * Real.exp (-(A * L)))) t := by
  apply tree.scoreBound_of_allNodes _ t h
  rintro i d ⟨z, D, rfl, hLip, hSupport⟩
  refine ⟨ActivationDecision.ofRayleigh_probability_nonneg A L (K i) z D t,
    ActivationDecision.ofRayleigh_probability_le_one A L (K i) z D t,
    ActivationDecision.ofRayleigh_score_nonneg A L (K i) z D t, ?_⟩
  apply (ActivationDecision.abs_ofRayleigh_probabilityDeriv_le hA hL hAL
    (K i) z D hLip t hSupport).trans
  apply add_le_add_left
  by_cases ht : t ∈ D
  · rw [indicator_of_mem ht]
  · rw [indicator_of_not_mem ht]
    positivity

end ActivationDecisionTree
end FixedMass
