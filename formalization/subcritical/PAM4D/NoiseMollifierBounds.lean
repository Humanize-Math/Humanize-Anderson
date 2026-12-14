import PAM4D.NoiseCoupling

/-! Uniform variance and increment scales of physical mollified white noise. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace

noncomputable section

namespace PAM4D

private theorem realLp2_norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : Lp ℝ 2 μ) : ‖f‖ ^ 2 = ∫ y, (f y) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards with y
  simp [pow_two]

private theorem realLp2_norm_sq_of_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : Lp ℝ 2 μ) (g : X → ℝ) (hf : ⇑f =ᵐ[μ] g) : ‖f‖ ^ 2 = ∫ y, (g y) ^ 2 ∂μ :=
  (realLp2_norm_sq f).trans (integral_congr_ae (hf.fun_comp (· ^ 2)))

private theorem volume_coordinateCube4 (x : Coordinates 4) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (Coordinates 4)) (pi univ (fun i => Icc (x i - r) (x i + r))) =
      ENNReal.ofReal ((2 * r) ^ 4) := by
  rw [volume_pi_pi]
  simp only [Real.volume_Icc, show ∀ i : Fin 4, (x i + r) - (x i - r) = 2 * r from fun i => by ring,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * r)]

private theorem realLp2_norm_le_of_cube_support {f : Lp ℝ 2 (volume : Measure (Coordinates 4))}
    (g : Coordinates 4 → ℝ) (hf : ⇑f =ᵐ[volume] g) (x : Coordinates 4)
    {r M : ℝ} (hr : 0 ≤ r) (hM : 0 ≤ M) (hBound : ∀ y, |g y| ≤ M)
    (hSupport : ∀ y, r < ‖x - y‖ → g y = 0) : ‖f‖ ≤ (2 * r) ^ 2 * M := by
  let D := pi univ (fun i => Icc (x i - r) (x i + r))
  have hD : MeasurableSet D := MeasurableSet.pi (to_countable _) (fun _ _ => measurableSet_Icc)
  have hvol : volume D = ENNReal.ofReal ((2 * r) ^ 4) := volume_coordinateCube4 x hr
  have hC : Integrable (D.indicator (fun _ => M ^ 2)) volume :=
    (integrable_indicator_iff hD).mpr (integrableOn_const.mpr (.inr (hvol ▸ ENNReal.ofReal_lt_top)))
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [realLp2_norm_sq_of_ae f g hf]
  calc
    _ ≤ ∫ y, D.indicator (fun _ => M ^ 2) y := by
      refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hC (.of_forall fun y => ?_)
      change g y ^ 2 ≤ D.indicator (fun _ => M ^ 2) y
      by_cases hy : y ∈ D
      · rw [indicator_of_mem hy, ← sq_abs (g y)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hBound y) _
      · rw [indicator_of_not_mem hy, hSupport y ?_, zero_pow (by decide : (2 : ℕ) ≠ 0)]
        apply lt_of_not_ge
        intro h
        apply hy
        refine mem_pi.mpr fun i _ => ?_
        have hCoord : |x i - y i| ≤ r := (pi_norm_le_iff_of_nonneg hr).mp h i
        rw [abs_le] at hCoord
        constructor <;> linarith [hCoord.1, hCoord.2]
    _ = _ := by
      rw [integral_indicator_const _ hD, Measure.real, hvol, ENNReal.toReal_ofReal (by positivity)]
      simp only [smul_eq_mul]
      ring

theorem euclideanMollifierNoiseTest_norm_le {R B : ℝ} {φ : Coordinates 4 → ℝ}
    (hφ : Measurable φ) (hR : 0 ≤ R) (hB₀ : 0 ≤ B)
    (hSupport : ∀ z, R < ‖z‖ → φ z = 0) (hB : ∀ z, |φ z| ≤ B) (x : Coordinates 4) :
    ‖euclideanMollifierNoiseTest hφ hSupport hB x‖ ≤ (2 * R) ^ 2 * B :=
  realLp2_norm_le_of_cube_support _ (euclideanMollifierNoiseTest_coe hφ hSupport hB x) x hR hB₀
    (fun y => hB (x - y)) (fun y => hSupport (x - y))

theorem euclideanMollifierNoiseTest_sub_norm_le {R B d K : ℝ} {φ : Coordinates 4 → ℝ}
    (hφ : Measurable φ) (hR : 0 ≤ R) (hd : 0 ≤ d) (hK₀ : 0 ≤ K)
    (hSupport : ∀ z, R < ‖z‖ → φ z = 0) (hB : ∀ z, |φ z| ≤ B)
    (hK : ∀ z w, |φ z - φ w| ≤ K * dist z w) (x y : Coordinates 4) (hxy : dist x y ≤ d) :
    ‖euclideanMollifierNoiseTest hφ hSupport hB x - euclideanMollifierNoiseTest hφ hSupport hB y‖ ≤
      (2 * (R + d)) ^ 2 * (K * dist x y) := by
  let f := euclideanMollifierNoiseTest hφ hSupport hB x
  let g := euclideanMollifierNoiseTest hφ hSupport hB y
  have hAE : ⇑(f - g) =ᵐ[volume] fun z => φ (x - z) - φ (y - z) := by
    filter_upwards [Lp.coeFn_sub f g, euclideanMollifierNoiseTest_coe hφ hSupport hB x,
      euclideanMollifierNoiseTest_coe hφ hSupport hB y] with z hsub hx hy
    simp only [hsub, Pi.sub_apply, show f z = _ from hx, show g z = _ from hy]
  refine realLp2_norm_le_of_cube_support _ hAE x (add_nonneg hR hd) (by positivity) ?_ ?_
  · intro z
    simpa only [dist_sub_right] using hK (x - z) (y - z)
  · intro z hz
    have h₁ : R < ‖x - z‖ := (le_add_of_nonneg_right hd).trans_lt hz
    have h₂ : R < ‖y - z‖ := by
      have h := dist_triangle x y z
      rw [dist_eq_norm x z, dist_eq_norm y z] at h
      linarith
    rw [hSupport _ h₁, hSupport _ h₂, sub_zero]

private theorem mollifierNoiseTest_sub_norm_translate {L B : ℝ} [Fact (0 < L)]
    {φ : PAMTorus L → ℝ} (hφ : Measurable φ) (hB : ∀ q, |φ q| ≤ B)
    (x y v : PAMTorus L) :
    ‖mollifierNoiseTest hφ hB x - mollifierNoiseTest hφ hB y‖ =
      ‖mollifierNoiseTest hφ hB (x - v) - mollifierNoiseTest hφ hB (y - v)‖ := by
  have hNorm (p q : PAMTorus L) :
      ‖mollifierNoiseTest hφ hB p - mollifierNoiseTest hφ hB q‖ ^ 2 =
        ∫ u, (φ (p - u) - φ (q - u)) ^ 2 := by
    apply realLp2_norm_sq_of_ae
    filter_upwards [Lp.coeFn_sub (mollifierNoiseTest hφ hB p) (mollifierNoiseTest hφ hB q),
      mollifierNoiseTest_coeFn hφ hB p, mollifierNoiseTest_coeFn hφ hB q] with z hsub hp hq
    simp only [hsub, Pi.sub_apply, hp, hq]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [hNorm, hNorm, ← integral_add_right_eq_self (μ := (volume : Measure (PAMTorus L)))
    (fun u => (φ (x - u) - φ (y - u)) ^ 2) v]
  congr 1
  ext u
  simp only [sub_sub, add_comm u v]

private theorem mollifierNoiseTest_norm_translate {L B : ℝ} [Fact (0 < L)] {φ : PAMTorus L → ℝ}
    (hφ : Measurable φ) (hB : ∀ q, |φ q| ≤ B) (x : PAMTorus L) :
    ‖mollifierNoiseTest hφ hB x‖ = ‖mollifierNoiseTest hφ hB (0 : PAMTorus L)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [realLp2_norm_sq_of_ae _ _ (mollifierNoiseTest_coeFn hφ hB x),
    realLp2_norm_sq_of_ae _ _ (mollifierNoiseTest_coeFn hφ hB (0 : PAMTorus L)),
    ← integral_add_right_eq_self (μ := (volume : Measure (PAMTorus L))) (fun u => φ (x - u) ^ 2) x]
  simp only [sub_add_cancel_left, zero_sub, add_comm]

/-- Local increments of the periodized field have exactly the Euclidean
test norm when the two supports fit inside a translated fundamental cell. -/
theorem periodicMollifierNoiseTest_sub_norm_eq {L R B : ℝ} [Fact (0 < L)]
    (hL : 1 ≤ L) (hR : 0 ≤ R) {φ : Coordinates 4 → ℝ} (hφ : Measurable φ)
    (hSupport : ∀ z, R < ‖z‖ → φ z = 0) (hB : ∀ z, |φ z| ≤ B)
    (x y : Coordinates 4) (hxy : ‖x - y‖ + R < L / 2) :
    ‖mollifierNoiseTest (torusRealMollifier_measurable hL hR hφ hSupport)
      (torusRealMollifier_abs_le hL hR hSupport hB) (torusProjection4 L x) -
        mollifierNoiseTest (torusRealMollifier_measurable hL hR hφ hSupport)
          (torusRealMollifier_abs_le hL hR hSupport hB) (torusProjection4 L y)‖ =
      ‖euclideanMollifierNoiseTest hφ hSupport hB (x - y) -
        euclideanMollifierNoiseTest hφ hSupport hB 0‖ := by
  rw [mollifierNoiseTest_sub_norm_translate _ _ _ _ (torusProjection4 L y),
    ← torusProjection4_sub, ← torusProjection4_sub, sub_self,
    ← (centeredTorusL2Embedding L).norm_map, map_sub,
    centeredTorusL2Embedding_mollifierNoiseTest hL hR hφ hSupport hB _ hxy,
    centeredTorusL2Embedding_mollifierNoiseTest hL hR hφ hSupport hB 0
      (by simpa using (le_add_of_nonneg_left (norm_nonneg (x - y))).trans_lt hxy)]

theorem periodicMollifierNoiseTest_norm_eq {L R B : ℝ} [Fact (0 < L)]
    (hL : 1 ≤ L) (hR : 0 ≤ R) {φ : Coordinates 4 → ℝ} (hφ : Measurable φ)
    (hSupport : ∀ z, R < ‖z‖ → φ z = 0) (hB : ∀ z, |φ z| ≤ B)
    (hRL : R < L / 2) (x : PAMTorus L) :
    ‖mollifierNoiseTest (torusRealMollifier_measurable hL hR hφ hSupport)
      (torusRealMollifier_abs_le hL hR hSupport hB) x‖ =
      ‖euclideanMollifierNoiseTest hφ hSupport hB 0‖ := by
  have hzero : (0 : PAMTorus L) = torusProjection4 L 0 := by
    ext i
    rfl
  rw [mollifierNoiseTest_norm_translate, hzero, ← (centeredTorusL2Embedding L).norm_map,
    centeredTorusL2Embedding_mollifierNoiseTest hL hR hφ hSupport hB 0 (by simpa using hRL)]

end PAM4D
