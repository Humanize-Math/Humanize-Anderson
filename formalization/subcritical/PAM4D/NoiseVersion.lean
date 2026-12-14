import PAM4D.DiagramFubini
import PAM4D.JointVersion
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Calculus.ContDiff.RCLike

open Filter MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

namespace PAM4D

section Increments

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {ρ : Measure X} {P : Measure Ω}

set_option maxHeartbeats 1500000 in
private theorem wick_two (c : Fin 2 → Fin 2 → ℝ) :
    uvRealWickSum c Finset.univ = c 0 1 := by
  have h : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [h, uvRealWickSum]
  have hn : ({0, 1} : Finset (Fin 2)).Nonempty := by decide
  rw [dif_pos hn]
  dsimp only
  let i := ({0, 1} : Finset (Fin 2)).min' hn
  let s := ({0, 1} : Finset (Fin 2)).erase i
  have hm : ({0, 1} : Finset (Fin 2)).min' hn = 0 := by
    exact le_antisymm (Finset.min'_le _ 0 (by simp)) (Fin.zero_le _)
  have he : ({0, 1} : Finset (Fin 2)).erase 0 = {1} := by decide
  calc
    _ = ∑ j ∈ s, c i j * uvRealWickSum c (s.erase j) :=
      Finset.sum_attach s (fun j => c i j * uvRealWickSum c (s.erase j))
    _ = _ := by
      dsimp only [s, i]
      rw [hm, he, Finset.sum_singleton, Finset.erase_singleton, uvRealWickSum]
      simp

theorem WhiteNoiseLaw.integral_noise_product (W : WhiteNoiseLaw ρ P) (f g : Lp ℝ 2 ρ) :
    (∫ ω, W.evaluate f ω * W.evaluate g ω ∂P) = ⟪f, g⟫_ℝ := by
  let F : Fin 2 → Lp ℝ 2 ρ := ![f, g]
  have h := W.integral_Wick F Finset.univ
  rw [wick_two] at h
  simpa [Fin.prod_univ_two, F] using h

/-- White-noise test functions have the exact Gaussian second moment for
    increments, including when linearity was specified only in finite law. -/
theorem WhiteNoiseLaw.square_increment (W : WhiteNoiseLaw ρ P) (f g : Lp ℝ 2 ρ) :
    Integrable (fun ω => (W.evaluate f ω - W.evaluate g ω) ^ 2) P ∧
    (∫ ω, (W.evaluate f ω - W.evaluate g ω) ^ 2 ∂P) = ‖f - g‖ ^ 2 := by
  have h₂ (u : Lp ℝ 2 ρ) : MemLp (W.evaluate u) 2 P := by
    apply (memLp_two_iff_integrable_sq (W.measurable_evaluate u).aestronglyMeasurable).2
    convert W.integrable_even_abs u 1 using 1
    ext ω
    simp [sq_abs]
  have hfg : Integrable (fun ω => W.evaluate f ω * W.evaluate g ω) P :=
    (h₂ f).integrable_mul (h₂ g)
  have hs (u : Lp ℝ 2 ρ) : Integrable (fun ω => W.evaluate u ω ^ 2) P :=
    (memLp_two_iff_integrable_sq (W.measurable_evaluate u).aestronglyMeasurable).1 (h₂ u)
  refine ⟨(memLp_two_iff_integrable_sq
    ((W.measurable_evaluate f).sub (W.measurable_evaluate g)).aestronglyMeasurable).1
      ((h₂ f).sub (h₂ g)), ?_⟩
  have hint (u : Lp ℝ 2 ρ) : (∫ ω, W.evaluate u ω ^ 2 ∂P) = ⟪u, u⟫_ℝ := by
    simpa [pow_two] using W.integral_noise_product u u
  simp_rw [sub_sq, mul_assoc]
  have hg : Integrable
      (fun ω => W.evaluate f ω ^ 2 - 2 * (W.evaluate f ω * W.evaluate g ω)) P :=
    (hs f).sub (hfg.const_mul 2)
  calc
    _ = (∫ ω, W.evaluate f ω ^ 2 - 2 * (W.evaluate f ω * W.evaluate g ω) ∂P) +
        ∫ ω, W.evaluate g ω ^ 2 ∂P := integral_add hg (hs g)
    _ = _ := by
      have h := integral_sub (hs f) (hfg.const_mul 2)
      simp only [Pi.sub_apply] at h
      rw [h, integral_const_mul, W.integral_noise_product, hint, hint,
        ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_comm g f]
      ring

end Increments

section TorusNoise

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {L B : ℝ} [Fact (0 < L)] {φ : PAMTorus L → ℝ}

private theorem torus_noise_test_norm_sq (hφ : Measurable φ) (hB : ∀ u, |φ u| ≤ B)
    (x z : PAMTorus L) :
    ‖mollifierNoiseTest hφ hB x - mollifierNoiseTest hφ hB z‖ ^ 2 =
      ∫ y, (φ (x - y) - φ (z - y)) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (mollifierNoiseTest hφ hB x) (mollifierNoiseTest hφ hB z),
    (mollifierNoiseTest_coeFn hφ hB x), (mollifierNoiseTest_coeFn hφ hB z)] with y hsub hx hz
  simp only [hsub, Pi.sub_apply, hx, hz, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- Translation gives a Lipschitz map from the compact torus to its
real (L^2) white-noise test space. -/
theorem mollifierNoiseTest_lipschitz_bound (hφ : Measurable φ) (hB : ∀ u, |φ u| ≤ B)
    {K : ℝ≥0} (hK : LipschitzWith K φ) (x z : PAMTorus L) :
    ‖mollifierNoiseTest hφ hB x - mollifierNoiseTest hφ hB z‖ ≤ (K : ℝ) * L ^ 2 * dist x z := by
  have hm (p : PAMTorus L) : Measurable (fun y ↦ φ (p - y)) :=
    hφ.comp (measurable_const.sub measurable_id)
  have hi : Integrable (fun y : PAMTorus L ↦ (φ (x - y) - φ (z - y)) ^ 2) := by
    refine memLp_one_iff_integrable.mp
      (MemLp.of_bound (((hm x).sub (hm z)).pow_const 2).aestronglyMeasurable ((2 * B) ^ 2) ?_)
    refine .of_forall fun y ↦ ?_
    have h := abs_sub (φ (x - y)) (φ (z - y))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (φ (x - y) - φ (z - y))]
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [hB (x - y), hB (z - y)]) 2
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [torus_noise_test_norm_sq hφ hB]
  calc
    _ ≤ (∫ _y : PAMTorus L, ((K : ℝ) * dist x z) ^ 2) := by
      apply integral_mono hi (integrable_const _)
      intro y
      change (φ (x - y) - φ (z - y)) ^ 2 ≤ ((K : ℝ) * dist x z) ^ 2
      rw [← sq_abs (φ (x - y) - φ (z - y))]
      apply pow_le_pow_left₀ (abs_nonneg _) _
      simpa only [Real.dist_eq, dist_sub_right] using hK.dist_le_mul (x - y) (z - y)
    _ = _ := by
      rw [integral_const, Measure.real, torusVolume4, ENNReal.toReal_ofReal (by positivity)]
      simp only [smul_eq_mul]
      ring

/-- A Lipschitz mollifier on the compact Haar torus has a jointly measurable
    version when smoothed against a given Gaussian white-noise law. -/
theorem exists_jointlyMeasurable_mollifiedNoiseVersion
    (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
    (hφ : Measurable φ) (hB : ∀ u, |φ u| ≤ B) {K : ℝ≥0} (hK : LipschitzWith K φ) :
    ∃ ξ : PAMTorus L → Ω → ℝ, Measurable (Function.uncurry ξ) ∧
      ∀ x, ξ x =ᵐ[P] W.evaluate (mollifierNoiseTest hφ hB x) := by
  let X (x : PAMTorus L) := W.evaluate (mollifierNoiseTest hφ hB x)
  have hsq (x z : PAMTorus L) := W.square_increment (mollifierNoiseTest hφ hB z)
    (mollifierNoiseTest hφ hB x)
  have hab (x z : PAMTorus L) (ω : Ω) :
      dist (X z ω) (X x ω) ^ 2 = (X z ω - X x ω) ^ 2 := by rw [Real.dist_eq, sq_abs]
  obtain ⟨Z, hZ, hv⟩ := exists_jointlyMeasurable_version_of_integral_increments P
    (X := X) (C := (K : ℝ) ^ 2 * L ^ 4)
    (fun x => W.measurable_evaluate _) (by positivity)
    (fun x z => by simpa only [hab] using (hsq x z).1) (by
      intro x z
      simp_rw [hab]
      change (∫ ω, (W.evaluate (mollifierNoiseTest hφ hB z) ω -
        W.evaluate (mollifierNoiseTest hφ hB x) ω) ^ 2 ∂P) ≤ _
      rw [(hsq x z).2, torus_noise_test_norm_sq]
      have hI : Integrable (fun y : PAMTorus L => (φ (z - y) - φ (x - y)) ^ 2) := by
        have hm (p : PAMTorus L) : Measurable (fun y => φ (p - y)) :=
          hφ.comp (measurable_const.sub measurable_id)
        refine memLp_one_iff_integrable.mp
          (MemLp.of_bound (((hm z).sub (hm x)).pow_const 2).aestronglyMeasurable ((2 * B) ^ 2) ?_)
        exact .of_forall fun y => by
          have h := abs_sub (φ (z - y)) (φ (x - y))
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (φ (z - y) - φ (x - y))]
          exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [hB (z - y), hB (x - y)]) 2
      calc
        _ ≤ ∫ _y : PAMTorus L, ((K : ℝ) * dist x z) ^ 2 := by
          apply integral_mono hI (integrable_const _)
          intro y
          change (φ (z - y) - φ (x - y)) ^ 2 ≤ ((K : ℝ) * dist x z) ^ 2
          rw [← sq_abs (φ (z - y) - φ (x - y))]
          apply pow_le_pow_left₀ (abs_nonneg _) _ 2
          simpa only [Real.dist_eq, dist_sub_right, dist_comm z x] using hK.dist_le_mul (z - y) (x - y)
        _ = _ := by
          rw [integral_const, Measure.real, torusVolume4, ENNReal.toReal_ofReal (by positivity)]
          simp only [smul_eq_mul]
          ring)
  exact ⟨Function.curry Z, hZ, hv⟩

end TorusNoise

section PeriodizedNoise

open scoped BigOperators

private theorem mollifierPeriodize_lipschitz {L R : ℝ} (hL : 1 ≤ L) (hR : 0 ≤ R)
    {φ : Coordinates 4 → ℂ} {K : ℝ≥0} (hφ : LipschitzWith K φ)
    (hSupport : ∀ x, R < ‖x‖ → φ x = 0) :
    LipschitzWith (2 * (mollifierStencil 4 R).card * K) (mollifierPeriodize L φ) := by
  classical
  let T (x : Coordinates 4) : Finset (Grid 4) :=
    (mollifierStencil 4 R).map (Equiv.addLeft (-(fun j => ⌊x j / L⌋) : Grid 4)).toEmbedding
  have hterm (x : Coordinates 4) (k : Grid 4) (hk : k ∉ T x) : φ (x + gridPoint L k) = 0 := by
    let b : Grid 4 := fun j => ⌊x j / L⌋
    have hb : centerPeriod 4 L x + gridPoint L b = x := sub_add_cancel _ _
    rw [← hb, add_assoc, ← gridPoint_add]
    apply hSupport
    by_contra! hnorm
    have hmem := support_translate_mem_stencil hL hR
      (centerPeriod_mem_periodCell (zero_lt_one.trans_le hL) x) hnorm
    exact hk (Finset.mem_map.mpr ⟨b + k, hmem, by change -b + (b + k) = k; abel⟩)
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  let U := T x ∪ T y
  have hx : mollifierPeriodize L φ x = ∑ k ∈ U, φ (x + gridPoint L k) :=
    tsum_eq_sum (fun k hk => hterm x k fun h => hk (Finset.mem_union_left _ h))
  have hy : mollifierPeriodize L φ y = ∑ k ∈ U, φ (y + gridPoint L k) :=
    tsum_eq_sum (fun k hk => hterm y k fun h => hk (Finset.mem_union_right _ h))
  have hcard : U.card ≤ 2 * (mollifierStencil 4 R).card := by
    simpa [U, T, two_mul] using Finset.card_union_le (T x) (T y)
  rw [hx, hy, dist_eq_norm, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k ∈ U, ‖φ (x + gridPoint L k) - φ (y + gridPoint L k)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ U, (K : ℝ) * dist x y := by
      exact Finset.sum_le_sum fun k _ => by
        simpa only [dist_eq_norm, add_sub_add_right_eq_sub] using
          hφ.dist_le_mul (x + gridPoint L k) (y + gridPoint L k)
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast,
        mul_assoc]
      have h := mul_le_mul_of_nonneg_right (show (U.card : ℝ) ≤ 2 * (mollifierStencil 4 R).card by
        exact_mod_cast hcard) (mul_nonneg K.coe_nonneg (dist_nonneg (x := x) (y := y)))
      simpa only [mul_assoc] using h

theorem torusPeriodizedMollifier_lipschitz {L R : ℝ} [Fact (0 < L)]
    (hL : 1 ≤ L) (hR : 0 ≤ R) {φ : Coordinates 4 → ℂ} {K : ℝ≥0}
    (hφ : LipschitzWith K φ) (hSupport : ∀ x, R < ‖x‖ → φ x = 0) :
    LipschitzWith (2 * (mollifierStencil 4 R).card * K) (torusPeriodizedMollifier L φ) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro a b
  let x := torusRepresentative4 L a
  let y := torusRepresentative4 L b
  let k : Grid 4 := fun j => round (L⁻¹ * (x j - y j))
  have hx : torusProjection4 L x = a := torusProjection4_representative L a
  have hy : torusProjection4 L y = b := torusProjection4_representative L b
  rw [← hx, ← hy, torusPeriodizedMollifier_projection, torusPeriodizedMollifier_projection]
  have hd : dist x (y + gridPoint L k) ≤ dist (torusProjection4 L x) (torusProjection4 L y) := by
    rw [dist_eq_norm, dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro j
    calc
      ‖(x - (y + gridPoint L k)) j‖ = ‖(torusProjection4 L x - torusProjection4 L y) j‖ := by
        change |x j - (y j + L * (k j : ℝ))| = ‖(↑(x j) : AddCircle L) - ↑(y j)‖
        rw [← AddCircle.coe_sub, AddCircle.norm_eq]
        dsimp only [k]
        congr 1
        ring
      _ ≤ _ := norm_le_pi_norm _ j
  rw [← mollifierPeriodize_add_gridPoint L φ y k]
  exact ((mollifierPeriodize_lipschitz hL hR hφ hSupport).dist_le_mul x (y + gridPoint L k)).trans
    (mul_le_mul_of_nonneg_left hd (NNReal.coe_nonneg _))

/-- Jointly measurable physical noise obtained by periodizing a compactly
    supported smooth Euclidean mollifier and testing the torus white noise. -/
theorem exists_jointlyMeasurable_periodizedWhiteNoise {L R B : ℝ} [Fact (0 < L)]
    (hL : 1 ≤ L) (hR : 0 ≤ R) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
    {φ : Coordinates 4 → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hSupport : ∀ x, R < ‖x‖ → φ x = 0) (hBound : ∀ x, |φ x| ≤ B) :
    ∃ ξ : PAMTorus L → Ω → ℝ, Measurable (Function.uncurry ξ) ∧
      ∀ x, ξ x =ᵐ[P] W.evaluate (mollifierNoiseTest
        (torusRealMollifier_measurable hL hR hφ.continuous.measurable hSupport)
        (torusRealMollifier_abs_le hL hR hSupport hBound) x) := by
  obtain ⟨K, hK⟩ := hφ.lipschitzWith_of_hasCompactSupport hc le_rfl
  have hK' : LipschitzWith K (fun x => (φ x : ℂ)) :=
    Complex.isometry_ofReal.lipschitz.comp hK |>.weaken (by simp)
  have hSupp' (x : Coordinates 4) (hx : R < ‖x‖) : (φ x : ℂ) = 0 := by
    rw [hSupport x hx, Complex.ofReal_zero]
  have hLip := torusPeriodizedMollifier_lipschitz hL hR hK' hSupp'
  have hLipR : LipschitzWith (2 * (mollifierStencil 4 R).card * K) (torusRealMollifier L φ) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    refine le_trans ?_ (hLip.dist_le_mul x y)
    rw [torusRealMollifier, torusRealMollifier, Real.dist_eq, dist_eq_norm, ← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  exact exists_jointlyMeasurable_mollifiedNoiseVersion W
    (torusRealMollifier_measurable hL hR hφ.continuous.measurable hSupport)
    (torusRealMollifier_abs_le hL hR hSupport hBound) hLipR

/-- Choose one measurable version and compute all integrable finite path
    moments with the actual periodized Euclidean covariance. -/
theorem periodizedWhiteNoise_path_Wick_fubini {L R B : ℝ} [Fact (0 < L)]
    (hL : 1 ≤ L) (hR : 0 ≤ R) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
    {φ : Coordinates 4 → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hSupport : ∀ x, R < ‖x‖ → φ x = 0) (hBound : ∀ x, |φ x| ≤ B) :
    ∃ ξ : PAMTorus L → Ω → ℝ, Measurable (Function.uncurry ξ) ∧
      (∀ x, ξ x =ᵐ[P] W.evaluate (mollifierNoiseTest
        (torusRealMollifier_measurable hL hR hφ.continuous.measurable hSupport)
        (torusRealMollifier_abs_le hL hR hSupport hBound) x)) ∧
      ∀ {I Z : Type} [Fintype I] [LinearOrder I] [MeasurableSpace Z] (ν : Measure Z)
        [SFinite ν] (z : I → Z → PAMTorus L) (_hz : ∀ i, Measurable (z i)) (s : Finset I)
        (amp : Z → ℂ) (_hAmp : Measurable amp) (_hAmpI : Integrable amp ν),
      Integrable (fun q : Z × Ω => amp q.1 * ((∏ i ∈ s, ξ (z i q.1) q.2 : ℝ) : ℂ)) (ν.prod P) ∧
      (∫ ω, ∫ u, amp u * ((∏ i ∈ s, ξ (z i u) ω : ℝ) : ℂ) ∂ν ∂P) =
        ∫ u, amp u * ((uvRealWickSum (fun i j => (torusPeriodizedMollifier L
          (mollifierCorrelation4 (fun v => (φ v : ℂ))) (z i u - z j u)).re) s : ℝ) : ℂ) ∂ν := by
  obtain ⟨ξ, hξ, hVersion⟩ :=
    exists_jointlyMeasurable_periodizedWhiteNoise hL hR W hφ hc hSupport hBound
  refine ⟨ξ, hξ, hVersion, ?_⟩
  intro I Z _ _ _ ν _ z hz s amp hAmp hAmpI
  let ψ := torusRealMollifier L φ
  obtain ⟨hInt, hEq⟩ := diagramMollified_path_Wick_fubini ν W
      (torusRealMollifier_measurable hL hR hφ.continuous.measurable hSupport)
      (torusRealMollifier_abs_le hL hR hSupport hBound) ξ hξ hVersion z hz s amp hAmp hAmpI
  refine ⟨hInt, hEq.trans ?_⟩
  have hC : Continuous (fun x : Coordinates 4 => (φ (-x) : ℂ)) :=
    Complex.continuous_ofReal.comp (hφ.continuous.comp continuous_neg)
  have hComp : HasCompactSupport (fun x : Coordinates 4 => (φ (-x) : ℂ)) := by
    apply (isCompact_closedBall (0 : Coordinates 4) R).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    apply le_of_not_gt
    intro hxn
    exact hx (by
      change (φ (-x) : ℂ) = 0
      rw [hSupport (-x) (by simpa only [norm_neg] using hxn), Complex.ofReal_zero])
  have hCov (x z : PAMTorus L) :
      (∫ y, ψ (x - y) * ψ (z - y)) = (torusPeriodizedMollifier L
        (mollifierCorrelation4 (fun v => (φ v : ℂ))) (x - z)).re := by
    have h := torusPeriodizedMollifier_covariance hL hR (fun x => (φ x : ℂ))
      (Complex.continuous_ofReal.measurable.comp hφ.continuous.measurable)
      (hC.integrable_of_hasCompactSupport hComp)
      (fun x hx => by change (φ x : ℂ) = 0; rw [hSupport x hx, Complex.ofReal_zero])
      (fun x => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hBound x) x z
    simp_rw [← torusRealMollifier_cast, ← Complex.ofReal_mul, integral_complex_ofReal] at h
    have hCorr : mollifierCorrelation4 (fun v => (φ v : ℂ)) =
        fun u => ((∫ y, φ (u - y) * φ (-y) : ℝ) : ℂ) := by
      funext u
      unfold mollifierCorrelation4
      simp_rw [← Complex.ofReal_mul, integral_complex_ofReal]
    rw [hCorr]
    simpa only [Complex.ofReal_re, ψ] using congrArg Complex.re h
  apply integral_congr_ae
  exact .of_forall fun u => congrArg (fun cov : I → I → ℝ =>
    amp u * ((uvRealWickSum cov s : ℝ) : ℂ)) (funext fun i => funext fun j => hCov (z i u) (z j u))

end PeriodizedNoise

end PAM4D
