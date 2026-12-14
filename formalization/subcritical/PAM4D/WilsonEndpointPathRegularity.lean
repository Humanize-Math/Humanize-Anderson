import PAM4D.WilsonMovingCumulantHeat
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Joint time-endpoint regularity of physical cumulant paths
-/

open Function Filter MeasureTheory Finset Polynomial Set
open scoped BigOperators Classical ContinuousMap Polynomial Topology

noncomputable section
namespace PAM4D

section PolynomialCoefficients

variable {X R : Type*} [TopologicalSpace X] [NormedRing R]

def coefficientContinuousOn (P : X → R[X]) (s : Set X) : Prop :=
  ∀ n : ℕ, ContinuousOn (fun x ↦ (P x).coeff n) s

theorem coefficientContinuousOn.const (P : R[X]) (s : Set X) :
    coefficientContinuousOn (fun _ : X ↦ P) s :=
  fun _ ↦ continuousOn_const

theorem coefficientContinuousOn.C {K : X → R} {s : Set X} (hK : ContinuousOn K s) :
    coefficientContinuousOn (fun x ↦ C (K x)) s := by
  intro n
  by_cases hn : n = 0
  · simpa only [hn, coeff_C_zero] using hK
  · simp only [coeff_C, if_neg hn]
    exact continuousOn_const

theorem coefficientContinuousOn.mul {P Q : X → R[X]} {s : Set X}
    (hP : coefficientContinuousOn P s) (hQ : coefficientContinuousOn Q s) :
    coefficientContinuousOn (fun x ↦ P x * Q x) s := by
  intro n
  simp_rw [coeff_mul]
  exact continuousOn_finset_sum _ (fun j _ ↦ (hP j.1).mul (hQ j.2))

theorem coefficientContinuousOn.pow {P : X → R[X]} {s : Set X}
    (hP : coefficientContinuousOn P s) (n : ℕ) :
    coefficientContinuousOn (fun x ↦ P x ^ n) s := by
  induction n with
  | zero => simpa only [pow_zero] using coefficientContinuousOn.const (X := X) (1 : R[X]) s
  | succ n ih => simpa only [pow_succ] using ih.mul hP

theorem coefficientContinuousOn.finset_sum {J : Type*} (A : Finset J) {P : J → X → R[X]} {s : Set X}
    (hP : ∀ j ∈ A, coefficientContinuousOn (P j) s) :
    coefficientContinuousOn (fun x ↦ ∑ j ∈ A, P j x) s := by
  intro n
  simp_rw [finset_sum_coeff]
  exact continuousOn_finset_sum _ fun j hj ↦ hP j hj n

theorem coefficientContinuousOn.finiteVertex {K : X → R} {s : Set X} (hK : ContinuousOn K s)
    (N : ℕ) (U : R[X]) :
    coefficientContinuousOn (fun x ↦ finiteVertex N U (Polynomial.C (K x))) s := by
  simp_rw [finiteVertex_eq_sum]
  exact coefficientContinuousOn.finset_sum _ (fun j _ ↦
    (((coefficientContinuousOn.const U s).mul (coefficientContinuousOn.C hK)).pow j).mul
      (coefficientContinuousOn.const U s))

end PolynomialCoefficients

section OrderedCumulant

variable {Ω V X : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype V]
  [TopologicalSpace X] [FirstCountableTopology X]

noncomputable local instance wilsonPathPartitions : Fintype (Setoid V) := diagramPartitionsFintype V

noncomputable local instance wilsonPathBlocks (p : Setoid V) : Fintype (Quotient p) :=
  Fintype.ofFinite (Quotient p)

/-- Continuity of finite cumulants in arbitrary first-countable parameters
under a single integrable family of sample moment bounds. -/
theorem uvOrderedCumulant_continuousOn_of_sample_envelope (F : V → X → Ω → ℂ) {s : Set X}
    {B : Ω → ℝ} (hPow : ∀ n : ℕ, Integrable (fun ω ↦ B ω ^ n) P)
    (hCont : ∀ i ω, ContinuousOn (fun x ↦ F i x ω) s)
    (hMeas : ∀ i x, Measurable (F i x))
    (hBound : ∀ i x, x ∈ s → ∀ ω, ‖F i x ω‖ ≤ B ω) :
    ContinuousOn (fun x ↦ uvOrderedCumulant P (fun i ↦ F i x)) s := by
  unfold uvOrderedCumulant
  apply continuousOn_finset_sum
  intro p _
  apply ContinuousOn.mul continuousOn_const
  apply continuousOn_finset_prod
  intro b _
  let W := UVDependentBlock p b
  let D (x : X) (ω : Ω) := ∏ v : W, F v.1 x ω
  intro x hx
  exact tendsto_integral_filter_of_dominated_convergence (fun ω ↦ B ω ^ Fintype.card W)
    (.of_forall fun y ↦ (Finset.measurable_prod _ fun j _ ↦ hMeas j.1 y).aestronglyMeasurable)
    ((show ∀ᶠ y in 𝓝[s] x, y ∈ s from self_mem_nhdsWithin).mono fun y hy ↦ .of_forall fun ω ↦ by
      change ‖D y ω‖ ≤ _
      simp only [D, norm_prod]
      exact (Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ hBound j.1 y hy ω)).trans_eq (by simp))
    (hPow _) (.of_forall fun ω ↦ (continuousOn_finset_prod _ (fun j _ ↦ hCont j.1 ω)) x hx)

end OrderedCumulant

section TimeIntegration

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasure μ]

set_option maxHeartbeats 600000 in
theorem hasDerivAt_integral_of_jointContinuousOn {F G : ℝ × X → ℂ}
    (hF : ContinuousOn F (Set.Ioi 0 ×ˢ Set.univ)) (hG : ContinuousOn G (Set.Ioi 0 ×ˢ Set.univ))
    (hD : ∀ t > 0, ∀ x, HasDerivAt (fun r ↦ F (r, x)) (G (t, x)) t)
    {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t ↦ ∫ x, F (t, x) ∂μ) (∫ x, G (s, x) ∂μ) s := by
  let D : Set (ℝ × X) := Icc (s / 2) (s + s / 2) ×ˢ Set.univ
  have hC (U : ℝ × X → ℂ) (hU : ContinuousOn U (Set.Ioi 0 ×ˢ Set.univ)) (t : ℝ) (ht : 0 < t) :
      Continuous (fun x : X ↦ U (t, x)) :=
    continuous_iff_continuousOn_univ.mpr (hU.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun z hz ↦ ⟨ht, hz⟩))
  have hCompact : IsCompact D := isCompact_Icc.prod isCompact_univ
  have hSub : D ⊆ Set.Ioi 0 ×ˢ Set.univ := by
    intro q hq
    exact ⟨(half_pos hs).trans_le hq.1.1, hq.2⟩
  obtain ⟨B, hB⟩ := hCompact.bddAbove_image (hG.mono hSub).norm
  have hBall (t : ℝ) (ht : t ∈ Metric.ball s (s / 2)) : t ∈ Icc (s / 2) (s + s / 2) := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hPositive (t : ℝ) (ht : t ∈ Metric.ball s (s / 2)) : 0 < t :=
    (half_pos hs).trans_le (hBall t ht).1
  have hM : ∀ᶠ t in 𝓝 s, AEStronglyMeasurable (fun x ↦ F (t, x)) μ :=
    (show ∀ᶠ t : ℝ in 𝓝 s, 0 < t from Ioi_mem_nhds hs).mono fun t ht ↦ (hC F hF t ht).aestronglyMeasurable
  have hI : Integrable (fun x ↦ F (s, x)) μ :=
    (hC F hF s hs).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hGM : AEStronglyMeasurable (fun x ↦ G (s, x)) μ := (hC G hG s hs).aestronglyMeasurable
  have hBound : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball s (s / 2), ‖G (t, x)‖ ≤ B :=
    .of_forall fun x t ht ↦ hB (mem_image_of_mem _ ⟨hBall t ht, mem_univ x⟩)
  have hD' : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball s (s / 2),
      HasDerivAt (fun r ↦ F (r, x)) (G (t, x)) t :=
    .of_forall fun x t ht ↦ hD t (hPositive t ht) x
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun t x ↦ F (t, x)) (F' := fun t x ↦ G (t, x)) (bound := fun _ : X ↦ B)
    (half_pos hs) hM hI hGM hBound (integrable_const B) hD').2

end TimeIntegration

end PAM4D
