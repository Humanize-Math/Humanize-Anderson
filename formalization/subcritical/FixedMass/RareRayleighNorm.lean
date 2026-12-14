import FixedMass.RareRayleighComparison
import FixedMass.RareProfilePhysicalPassage

/-! Norm recovery for the normalized Rayleigh test from the retained
square and the marked second response. -/

open Filter Function PAM4D
open scoped InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000

theorem screenedInverse_mul_freeCorrection_marked {m α τ : ℝ} (hm : 0 < m) (hα₀ : 0 ≤ α)
    (hα : α < 1) (hτ : 0 < τ) {U : UnitTorusOperator}
    (hInv : IsUnit (1 - U * cutoffGreen m τ hm hτ)) :
    let K := cutoffGreen m τ hm hτ
    let S := terminalSmoothing α τ hα₀ hτ
    let W := (1+K*effectivePotential K U)*S
    screenedInverse m τ hm hτ U * freeCorrection m τ hm hτ =
      W * rareCompensatedHeat α m τ hα hτ := by
  intro K S W
  let V := effectivePotential K U
  let P := massiveHeat m τ hτ
  have hK : K*freeCorrection m τ hm hτ = P := cutoffGreen_comp_correction hm hτ
  have hS : S*rareCompensatedHeat α m τ hα hτ = P := terminalSmoothing_mul_rareCompensatedHeat hα₀ hα hτ
  have hR : screenedInverse m τ hm hτ U = K+K*V*K :=
    screenedInverse_eq_cutoff_add_effective hm hτ hInv
  change screenedInverse m τ hm hτ U * freeCorrection m τ hm hτ =
    ((1+K*V)*S)*rareCompensatedHeat α m τ hα hτ
  rw [hR,add_mul,mul_assoc (K*V),hK,mul_assoc (1+K*V),hS,add_mul,one_mul,mul_assoc]

theorem norm_sq_response_difference_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (W : H →L[ℂ] H) {C : ℝ} (hC : 0 ≤ C) (hW : ‖W‖ ≤ C) (x y : H) :
    |‖W x‖ ^ (2 : ℕ) - ‖W y‖ ^ (2 : ℕ)| ≤ C^2 * (‖x‖+‖y‖) * ‖x-y‖ := by
  have hBound (v : H) : ‖W v‖ ≤ C*‖v‖ :=
    (W.le_opNorm _).trans (mul_le_mul_of_nonneg_right hW (norm_nonneg _))
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hReverse : |‖W x‖-‖W y‖| ≤ C*‖x-y‖ := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← map_sub]
    exact hBound (x-y)
  refine (mul_le_mul (add_le_add (hBound x) (hBound y)) hReverse
    (abs_nonneg _) (add_nonneg (mul_nonneg hC (norm_nonneg _)) (mul_nonneg hC (norm_nonneg _)))).trans_eq ?_
  ring

theorem tendsto_rareMarkedResponse_norm_sq
    {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)] [∀ n, NormedSpace ℂ (H n)]
    (W : ∀ _ n : ℕ, H n →L[ℂ] H n) (x : ∀ n : ℕ, H n) (z : ∀ _ n : ℕ, H n)
    {C B a : ℝ} (hC : 0 ≤ C)
    (hW : ∀ᶠ p in rareIteratedLimit, ‖W p.1 p.2‖ ≤ C)
    (hB : ∀ᶠ p in rareIteratedLimit, ‖z p.1 p.2‖+‖x p.2‖ ≤ B)
    (hNear : Tendsto (fun p : ℕ × ℕ => ‖z p.1 p.2-x p.2‖) rareIteratedLimit (𝓝 0))
    (hMarked : Tendsto (fun p : ℕ × ℕ => ‖W p.1 p.2 (x p.2)‖ ^ (2 : ℕ)) rareIteratedLimit (𝓝 a)) :
    Tendsto (fun p : ℕ × ℕ => ‖W p.1 p.2 (z p.1 p.2)‖ ^ (2 : ℕ)) rareIteratedLimit (𝓝 a) := by
  refine hMarked.congr_dist ?_
  have h := hNear.const_mul (C^2*B)
  rw [mul_zero] at h
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ h
  filter_upwards [hW,hB] with p hp hp'
  rw [dist_comm,Real.dist_eq]
  exact (norm_sq_response_difference_le _ hC hp _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp' (sq_nonneg _)) (norm_nonneg _))

/-- The retained square and the nonnegative limit of the other terms
force the finite comparison vectors to approach the normalized test. -/
theorem tendsto_rareRayleigh_distance_of_retained_square
    {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)]
    (e : ∀ n : ℕ, H n) (v : ∀ _ n : ℕ, H n)
    (s : ℕ → ℕ → ℝ) (s₀ : ℕ → ℝ) (hs : ∀ j n, 0 < s j n)
    (hS : ∀ j, Tendsto (s j) atTop (𝓝 (s₀ j))) (hS₀ : Tendsto s₀ atTop (𝓝 0))
    (a : ℕ → ℕ → ℝ) (a₀ : ℕ → ℝ) (hA : ∀ j, Tendsto (a j) atTop (𝓝 (a₀ j)))
    (hA₀ : ∀ j, 0 ≤ a₀ j) {δ : ℝ} (hδ : 0 < δ)
    (hSquare : ∀ j, ∀ᶠ n in atTop,
      a j n + (δ/(s j n))*‖e n-v j n‖ ^ (2 : ℕ) ≤ 6*δ) :
    Tendsto (fun p : ℕ × ℕ => ‖e p.2-v p.1 p.2‖) rareIteratedLimit (𝓝 0) := by
  have hScale : Tendsto (fun p : ℕ × ℕ => s p.1 p.2) rareIteratedLimit (𝓝 0) :=
    tendsto_rareIterated_of_two_limits (a := s) (b := s₀) hS hS₀
  have hA' : ∀ᶠ p in rareIteratedLimit, -δ < a p.1 p.2 := by
    apply Filter.eventually_curry_iff.2
    exact .of_forall fun j => (hA j).eventually (lt_mem_nhds
      ((neg_lt_zero.mpr hδ).trans_le (hA₀ j)))
  have hSquare' : ∀ᶠ p in rareIteratedLimit,
      a p.1 p.2 + (δ/(s p.1 p.2))*‖e p.2-v p.1 p.2‖ ^ (2 : ℕ) ≤ 6*δ :=
    Filter.eventually_curry_iff.2 (.of_forall hSquare)
  have hScale' : Tendsto (fun p : ℕ × ℕ => 7*s p.1 p.2) rareIteratedLimit (𝓝 0) := by
    simpa only [mul_zero] using hScale.const_mul 7
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
    (show Tendsto (fun p : ℕ × ℕ => Real.sqrt (7*s p.1 p.2)) rareIteratedLimit (𝓝 0) by
      simpa only [Function.comp_def,mul_zero,Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hScale')
  filter_upwards [hA',hSquare'] with p hp hp'
  let t := s p.1 p.2
  have ht : 0 < t := hs _ _
  have he : ‖e p.2-v p.1 p.2‖ ^ (2 : ℕ) ≤ 7*t := by
    have h := mul_le_mul_of_nonneg_left (show (δ/t)*‖e p.2-v p.1 p.2‖ ^ (2 : ℕ) ≤ 7*δ by
      linarith only [hp,hp']) ht.le
    rw [← mul_assoc,show t*(δ/t) = δ by field_simp [ht.ne']] at h
    exact le_of_mul_le_mul_left ((show δ*‖e p.2-v p.1 p.2‖ ^ (2 : ℕ) ≤ δ*(7*t) by
      simpa only [mul_assoc,mul_left_comm,mul_comm] using h)) hδ
  exact le_of_not_gt fun h => by
    have h' := pow_lt_pow_left₀ h (Real.sqrt_nonneg _) (by decide : (2 : ℕ) ≠ 0)
    rw [Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 7) ht.le)] at h'
    exact (not_lt_of_ge he) h'

theorem rareRayleigh_norm_recovery
    {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)]
    (e : ∀ n : ℕ, H n) (v : ∀ _ n : ℕ, H n) {a : ℝ}
    (hNorm : ∀ n, ‖e n‖ = 1)
    (hDistance : Tendsto (fun p : ℕ × ℕ => ‖e p.2-v p.1 p.2‖) rareIteratedLimit (𝓝 0))
    (hMarked : Tendsto (fun p : ℕ × ℕ => ‖v p.1 p.2‖ ^ (2 : ℕ)) rareIteratedLimit (𝓝 a)) :
    1 = a := by
  have hOne : Tendsto (fun p : ℕ × ℕ => ‖v p.1 p.2‖) rareIteratedLimit (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (.of_forall fun p => ?_) hDistance
    rw [Real.norm_eq_abs,← hNorm p.2,norm_sub_rev (e p.2)]
    exact abs_norm_sub_norm_le _ _
  have h := hOne.pow 2
  rw [one_pow] at h
  exact tendsto_nhds_unique h hMarked

end FixedMass
