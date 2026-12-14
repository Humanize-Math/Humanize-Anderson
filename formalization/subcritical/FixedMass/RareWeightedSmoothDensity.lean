import FixedMass.RareWeightedTestDensity
import FixedMass.RareSmoothApproximation

/-! The exceptional events can be enumerated on smooth tests. For a
continuous test, all approximants can be taken from a fixed enlargement
of its support, with convergence in the polynomially weighted bound. -/

open Function Metric PAM4D Set
open scoped ContDiff NNReal Topology

noncomputable section
namespace FixedMass

theorem exists_lipschitzWith_of_rareSmooth_compact {f : Coordinates 4 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hFc : HasCompactSupport f) :
    ∃ B : ℝ≥0, LipschitzWith B f := by
  have hD := hf.continuous_fderiv (by norm_num)
  obtain ⟨C,hC⟩ := hFc.exists_bound_of_continuousOn hD.continuousOn
  refine ⟨⟨max C 0,le_max_right _ _⟩,
    lipschitzWith_of_nnnorm_fderiv_le (hf.differentiable (by norm_num)) (fun x ↦ ?_)⟩
  change ‖fderiv ℝ f x‖ ≤ max C 0
  by_cases hx : x ∈ tsupport f
  · exact (hC x hx).trans (le_max_left _ _)
  · have hZero : fderiv ℝ f x = 0 :=
      not_ne_iff.mp (fun hn ↦ hx (support_fderiv_subset ℝ hn))
    rw [hZero,norm_zero]
    exact le_max_right _ _

theorem exists_rareWeightedSmooth_dense_on_enlargement (R : ℝ) (hR : 0 ≤ R) :
    ∃ seq : ℕ → C(Coordinates 4, ℝ),
      (∀ n, ContDiff ℝ ∞ (seq n : Coordinates 4 → ℝ) ∧
        tsupport (seq n : Coordinates 4 → ℝ) ⊆ closedBall 0 (R+1)) ∧
      ∀ f : C(Coordinates 4, ℝ), HasCompactSupport (f : Coordinates 4 → ℝ) →
        tsupport (f : Coordinates 4 → ℝ) ⊆ closedBall 0 R →
        ∀ ε > (0 : ℝ), ∃ n, ∀ x, (1+‖x‖)^12*‖seq n x-f x‖ < ε := by
  let K := closedBall (0 : Coordinates 4) (R+1)
  let E : Set C(Coordinates 4, ℝ) := {g | ContDiff ℝ ∞ (g : Coordinates 4 → ℝ) ∧
    tsupport (g : Coordinates 4 → ℝ) ⊆ K}
  have hE : E.Nonempty := by
    refine ⟨0,contDiff_const,?_⟩
    simp [ContinuousMap.coe_zero,tsupport]
  have hOutside (g : C(Coordinates 4, ℝ)) (hg : g ∈ E) {x : Coordinates 4} (hx : x ∉ K) : g x = 0 := by
    exact not_ne_iff.mp (fun hn ↦ hx (hg.2 (subset_tsupport _ hn)))
  obtain ⟨seq,hseq,hDense⟩ := exists_rareWeightedTest_dense_on_ball (R+1) E hE
    (fun g hg x hx ↦ hOutside g hg hx)
  refine ⟨seq,hseq,?_⟩
  intro f hFc hFs ε hε
  let B := (1+(R+1))^12
  have hB : 0 < B := by dsimp only [B]; positivity
  obtain ⟨g,hg,hGc,hGs,hClose⟩ := exists_rareSmooth_uniform_approximation f.continuous hFc hFs
    (div_pos (half_pos hε) hB)
  let G : C(Coordinates 4, ℝ) := ⟨g,hg.continuous⟩
  have hG : G ∈ E := ⟨hg,hGs⟩
  obtain ⟨n,hn⟩ := hDense G hG (ε/2) (half_pos hε)
  refine ⟨n,fun x ↦ ?_⟩
  have hDiff : (1+‖x‖)^12*‖G x-f x‖ ≤ ε/2 := by
    by_cases hx : x ∈ K
    · have hN : ‖x‖ ≤ R+1 := by simpa only [K,mem_closedBall,dist_zero_right] using hx
      have hW : (1+‖x‖)^12 ≤ B := pow_le_pow_left₀ (by positivity) (add_le_add_left hN _) _
      have hc : ‖G x-f x‖ ≤ (ε/2)/B := by
        rw [← dist_eq_norm]
        exact hClose x
      exact (mul_le_mul hW hc (norm_nonneg _) hB.le).trans_eq (mul_div_cancel₀ _ hB.ne')
    · have hF0 : f x = 0 := not_ne_iff.mp (fun hF ↦
        hx (closedBall_subset_closedBall (le_add_of_nonneg_right zero_le_one) (hFs (subset_tsupport _ hF))))
      rw [hOutside G hG hx,hF0,sub_self,norm_zero,mul_zero]
      exact (half_pos hε).le
  calc
    _ = (1+‖x‖)^12*‖(seq n x-G x)+(G x-f x)‖ := by rw [sub_add_sub_cancel]
    _ ≤ (1+‖x‖)^12*(‖seq n x-G x‖+‖G x-f x‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ < ε := by rw [mul_add]; linarith only [hn x,hDiff]

end FixedMass
