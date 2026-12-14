import PAM4D.NoiseVersion

open Filter MeasureTheory
open scoped InnerProductSpace

noncomputable section

namespace PAM4D

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {ρ : Measure X} {P : Measure Ω}

private theorem whiteNoise_memLp (W : WhiteNoiseLaw ρ P) (f : Lp ℝ 2 ρ) :
    MemLp (W.evaluate f) 2 P := by
  apply (memLp_two_iff_integrable_sq (W.measurable_evaluate f).aestronglyMeasurable).2
  simpa only [Nat.mul_one, sq_abs] using W.integrable_even_abs f 1

private def whiteNoiseLp (W : WhiteNoiseLaw ρ P) (f : Lp ℝ 2 ρ) : Lp ℝ 2 P :=
  (whiteNoise_memLp W f).toLp _

private theorem whiteNoiseLp_inner (W : WhiteNoiseLaw ρ P) (f g : Lp ℝ 2 ρ) :
    ⟪whiteNoiseLp W f, whiteNoiseLp W g⟫_ℝ = ⟪f, g⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def, ← W.integral_noise_product]
  apply integral_congr_ae
  filter_upwards [(whiteNoise_memLp W f).coeFn_toLp, (whiteNoise_memLp W g).coeFn_toLp] with ω hf hg
  change ⟪(whiteNoiseLp W f) ω, (whiteNoiseLp W g) ω⟫_ℝ = _
  rw [whiteNoiseLp, whiteNoiseLp, hf, hg, real_inner_comm]
  rfl

/-- A white noise specified by finite Gaussian laws induces a linear
    isometry of its real `L²` test space into `L²` of its probability space. -/
def WhiteNoiseLaw.linearIsometry (W : WhiteNoiseLaw ρ P) : Lp ℝ 2 ρ →ₗᵢ[ℝ] Lp ℝ 2 P where
  toFun := whiteNoiseLp W
  map_add' f g := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, whiteNoiseLp_inner]
    ring
  map_smul' c f := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    simp only [RingHom.id_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, whiteNoiseLp_inner]
    ring
  norm_map' f := by
    have h := whiteNoiseLp_inner W f f
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    change ‖whiteNoiseLp W f‖ = ‖f‖
    nlinarith only [h, norm_nonneg (whiteNoiseLp W f), norm_nonneg f]

theorem WhiteNoiseLaw.linearIsometry_coeFn (W : WhiteNoiseLaw ρ P) (f : Lp ℝ 2 ρ) :
    ⇑(W.linearIsometry f) =ᵐ[P] W.evaluate f := (whiteNoise_memLp W f).coeFn_toLp

theorem WhiteNoiseLaw.ae_evaluate_sub (W : WhiteNoiseLaw ρ P) (f g : Lp ℝ 2 ρ) :
    (fun ω => W.evaluate f ω - W.evaluate g ω) =ᵐ[P] W.evaluate (f - g) := by
  have h := W.linearIsometry_coeFn (f - g)
  rw [map_sub] at h
  filter_upwards [h, Lp.coeFn_sub (W.linearIsometry f) (W.linearIsometry g),
    W.linearIsometry_coeFn f, W.linearIsometry_coeFn g] with ω hd hsub hf hg
  simpa only [hsub, Pi.sub_apply, hf, hg] using hd

private theorem whiteNoise_ae_evaluate_add (W : WhiteNoiseLaw ρ P) (f g : Lp ℝ 2 ρ) :
    (fun ω => W.evaluate f ω + W.evaluate g ω) =ᵐ[P] W.evaluate (f + g) := by
  have h := W.linearIsometry_coeFn (f + g)
  rw [map_add] at h
  filter_upwards [h, Lp.coeFn_add (W.linearIsometry f) (W.linearIsometry g),
    W.linearIsometry_coeFn f, W.linearIsometry_coeFn g] with ω hd hAdd hf hg
  simpa only [hAdd, Pi.add_apply, hf, hg] using hd

private theorem whiteNoise_ae_evaluate_smul (W : WhiteNoiseLaw ρ P) (a : ℝ) (f : Lp ℝ 2 ρ) :
    (fun ω => a * W.evaluate f ω) =ᵐ[P] W.evaluate (a • f) := by
  have h := W.linearIsometry_coeFn (a • f)
  rw [map_smul] at h
  filter_upwards [h, Lp.coeFn_smul a (W.linearIsometry f), W.linearIsometry_coeFn f] with ω hs hsmul hf
  simpa only [hsmul, Pi.smul_apply, hf, smul_eq_mul] using hs

theorem WhiteNoiseLaw.ae_evaluate_finset_smul (W : WhiteNoiseLaw ρ P) {I : Type*}
    (s : Finset I) (a : I → ℝ) (f : I → Lp ℝ 2 ρ) :
    (fun ω => ∑ i ∈ s, a i * W.evaluate (f i) ω) =ᵐ[P] W.evaluate (∑ i ∈ s, a i • f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := W.linearIsometry_coeFn 0
    rw [map_zero] at h
    filter_upwards [h, Lp.coeFn_zero ℝ 2 P] with ω hEval hZero
    change (0 : ℝ) = W.evaluate 0 ω
    exact (show (0 : Lp ℝ 2 P) ω = 0 from hZero).symm.trans hEval
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [ih, whiteNoise_ae_evaluate_smul W (a i) (f i),
      whiteNoise_ae_evaluate_add W (a i • f i) (∑ i ∈ s, a i • f i)] with ω hs hw hAdd
    change a i * W.evaluate (f i) ω + (∑ j ∈ s, a j * W.evaluate (f j) ω) = _
    rw [hs, hw]
    exact hAdd

/-- Error of finite convex interpolation of the actual white-noise tests.
    Only tests receiving positive weight enter the distance assumption. -/
theorem WhiteNoiseLaw.barycentric_evaluation_error (W : WhiteNoiseLaw ρ P) {I : Type*}
    (s : Finset I) (a : I → ℝ) (f : I → Lp ℝ 2 ρ) (g : Lp ℝ 2 ρ) {D : ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (haSum : ∑ i ∈ s, a i = 1)
    (hDist : ∀ i ∈ s, 0 < a i → ‖f i - g‖ ≤ D) :
    Integrable (fun ω => ((∑ i ∈ s, a i * W.evaluate (f i) ω) - W.evaluate g ω) ^ 2) P ∧
      (∫ ω, ((∑ i ∈ s, a i * W.evaluate (f i) ω) - W.evaluate g ω) ^ 2 ∂P) ≤ D ^ 2 := by
  let F := ∑ i ∈ s, a i • f i
  have hNorm : ‖F - g‖ ≤ D := by
    have hEq : F - g = ∑ i ∈ s, a i • (f i - g) := by
      simp only [F, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, haSum, one_smul]
    rw [hEq]
    calc
      _ ≤ ∑ i ∈ s, ‖a i • (f i - g)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ s, a i * D := Finset.sum_le_sum fun i hi => by
        rw [norm_smul, Real.norm_of_nonneg (ha i hi)]
        obtain hzero | hpos := (ha i hi).eq_or_lt
        · simp [← hzero]
        · exact mul_le_mul_of_nonneg_left (hDist i hi hpos) (ha i hi)
      _ = _ := by rw [← Finset.sum_mul, haSum, one_mul]
  have hAE : (fun ω => ((∑ i ∈ s, a i * W.evaluate (f i) ω) - W.evaluate g ω) ^ 2) =ᵐ[P]
      (fun ω => (W.evaluate F ω - W.evaluate g ω) ^ 2) :=
    (W.ae_evaluate_finset_smul s a f).mono fun ω hω => by
      change ((∑ i ∈ s, a i * W.evaluate (f i) ω) - W.evaluate g ω) ^ 2 =
        (W.evaluate F ω - W.evaluate g ω) ^ 2
      rw [show (∑ i ∈ s, a i * W.evaluate (f i) ω) = W.evaluate F ω from hω]
  have h := W.square_increment F g
  exact ⟨h.1.congr hAE.symm, by
    rw [integral_congr_ae hAE, h.2]
    exact pow_le_pow_left₀ (norm_nonneg _) hNorm 2⟩

/-- High moments of genuine noise increments, with the exact Wick count. -/
theorem WhiteNoiseLaw.increment_even_abs (W : WhiteNoiseLaw ρ P) (f g : Lp ℝ 2 ρ) (n : ℕ) :
    Integrable (fun ω => |W.evaluate f ω - W.evaluate g ω| ^ (2 * n)) P ∧
      (∫ ω, |W.evaluate f ω - W.evaluate g ω| ^ (2 * n) ∂P) =
        (uvPairingCount n : ℝ) * ‖f - g‖ ^ (2 * n) := by
  have h := (W.ae_evaluate_sub f g).fun_comp (fun a : ℝ => |a| ^ (2 * n))
  change (fun ω => |W.evaluate f ω - W.evaluate g ω| ^ (2 * n)) =ᵐ[P]
    (fun ω => |W.evaluate (f - g) ω| ^ (2 * n)) at h
  exact ⟨(W.integrable_even_abs (f - g) n).congr h.symm, by
    rw [integral_congr_ae h, W.integral_even_abs, real_inner_self_eq_norm_sq, ← pow_mul]⟩

end PAM4D
