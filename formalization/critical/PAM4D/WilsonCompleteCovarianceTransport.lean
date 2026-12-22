import PAM4D.WilsonAnchoredTimeIntegral
import PAM4D.WilsonThreeChannelDuhamel

/-!
# Uniform heat transport of the full covariance channel
-/

open Function MeasureTheory Set
open scoped Classical ContinuousMap ENNReal

noncomputable section
namespace PAM4D

set_option maxHeartbeats 650000 in
theorem endpointAnchoredNorm_covariance_heatTransport (p : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L r R : ℝ} [Fact (0 < L)], 0 < r → r < R →
      ∀ (f : (Fin 3 → PAMTorus L) → ℂ), Continuous f →
      endpointAnchoredNorm R p (wilsonExteriorHeatTransport (δ * (R ^ 2 - r ^ 2)) (wilsonRelativeLift f)) ≤
        ENNReal.ofReal C * endpointAnchoredNorm r p (wilsonRelativeLift f) := by
  obtain ⟨K, hK, hMoment⟩ := compactDiagonalProfile4_diameter_moment_log p
  let C := K * (1 + Real.sqrt (δ * Real.log 5)) ^ p
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro L r R _ hr hrR f hf
  let s := δ * (R ^ 2 - r ^ 2)
  let V := Fin 3 → PAMTorus L
  let F : C(V, ℂ) := ⟨f, hf⟩
  have hR := hr.trans hrR
  have hs : 0 < s := mul_pos hδ (sub_pos.mpr (pow_lt_pow_left₀ hrR hr.le (by decide : 2 ≠ 0)))
  rw [endpointAnchoredNorm_relative_heat_eq hR hs p hf.measurable hf,
    endpointAnchoredNorm_relativeLift hr p hf.measurable hf, ← ENNReal.ofReal_mul hC]
  apply ENNReal.ofReal_le_ofReal
  have hTransport := compactRelativeSmoothing4_weighted_young hr hrR.le hs p hf.measurable F.norm_coe_le_norm
  refine hTransport.trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · have hM := hMoment (n := 3) (L := L) hR hs
    norm_num at hM
    refine hM.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ p) hK)
    apply add_le_add_left
    have h₅ : 0 ≤ Real.log 5 := (Real.log_pos (by norm_num : (1 : ℝ) < 5)).le
    have hS : s * Real.log 5 ≤ R ^ 2 * (δ * Real.log 5) := by
      dsimp [s]
      nlinarith only [mul_nonneg (mul_nonneg hδ.le (sq_nonneg r)) h₅]
    have h := Real.sqrt_le_sqrt hS
    rw [Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le] at h
    exact (div_le_iff₀ hR).mpr (by simpa only [mul_comm] using h)
  · exact integral_nonneg (fun z ↦ mul_nonneg (zero_le_one.trans (uvScaledExteriorWeight_one_le hr p z)) (norm_nonneg _))

set_option maxHeartbeats 650000 in
theorem wilsonCovariance_channel_duhamel (p : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L ε t : ℝ} [Fact (0 < L)], 0 < ε → 0 < t →
      ∀ (f₀ : (Fin 3 → PAMTorus L) → ℂ) (d : ℝ → (Fin 3 → PAMTorus L) → ℂ)
        (F₁ : (Fin 4 → PAMTorus L) → ℂ), Continuous f₀ → (∀ v ∈ Ioo 0 t, Continuous (d v)) →
      let r := wilsonLogRadius ε
      let a (v : ℝ) := δ * (r t ^ 2 - r v ^ 2)
      let Y (v : ℝ) := wilsonExteriorHeatTransport (a v) (wilsonRelativeLift (d v))
      Measurable ((Ioo 0 t ×ˢ (univ : Set (Fin 4 → PAMTorus L))).indicator (uncurry Y)) →
      (∀ z, F₁ z = wilsonExteriorHeatTransport (a 0) (wilsonRelativeLift f₀) z + ∫ v in Ioo 0 t, Y v z) →
      endpointAnchoredNorm (r t) p F₁ ≤ ENNReal.ofReal C * endpointAnchoredNorm ε p (wilsonRelativeLift f₀) +
        ∫⁻ v in Ioo 0 t, ENNReal.ofReal C * endpointAnchoredNorm (r v) p (wilsonRelativeLift (d v)) := by
  obtain ⟨C, hC, hBound⟩ := endpointAnchoredNorm_covariance_heatTransport p hδ
  refine ⟨C, hC, ?_⟩
  intro L ε t _ hε ht f₀ d F₁ hf₀ hd r a Y hYM hEq
  let Z := Fin 4 → PAMTorus L
  let U : Set (ℝ × Z) := Ioo 0 t ×ˢ univ
  let Ycut (v : ℝ) (z : Z) := U.indicator (uncurry Y) (v, z)
  let F₀ := wilsonExteriorHeatTransport (a 0) (wilsonRelativeLift f₀)
  let ν := (volume : Measure ℝ).restrict (Ioo 0 t)
  have hr (v : ℝ) : 0 < r v := mul_pos hε (Real.exp_pos _)
  have hMono : StrictMono r := fun _ _ h ↦ mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr h) hε
  have h0 : r 0 = ε := by simp [r, wilsonLogRadius]
  have hYcut {v : ℝ} (hv : v ∈ Ioo 0 t) (z : Z) : Ycut v z = Y v z :=
    indicator_of_mem (show (v,z) ∈ U from ⟨hv, mem_univ _⟩) _
  have hEq' (z : Z) : F₁ z = F₀ z + ∫ v, Ycut v z ∂ν :=
    (hEq z).trans (congrArg (F₀ z + ·) (setIntegral_congr_fun measurableSet_Ioo (fun v hv ↦ (hYcut hv z).symm)))
  have hF₀ : Measurable F₀ := wilsonExteriorHeatTransport_measurable _ (wilsonRelativeLift_measurable hf₀.measurable)
  have hFirst : endpointAnchoredNorm (r t) p F₀ ≤ ENNReal.ofReal C * endpointAnchoredNorm ε p (wilsonRelativeLift f₀) := by
    have h := hBound (hr 0) (hMono ht) f₀ hf₀
    change endpointAnchoredNorm (r t) p F₀ ≤ ENNReal.ofReal C * endpointAnchoredNorm (r 0) p (wilsonRelativeLift f₀) at h
    rwa [h0] at h
  have hScale : aritySpatialScale (r t) 2 = 1 := by norm_num [aritySpatialScale]
  have hD (v : ℝ) (hv : v ∈ Ioo 0 t) : endpointAnchoredNorm (r t) p (Ycut v) ≤
      ENNReal.ofReal C * endpointAnchoredNorm (r v) p (wilsonRelativeLift (d v)) := by
    rw [funext (hYcut hv)]
    exact hBound (hr v) (hMono hv.2) (d v) (hd v hv)
  have hBoundAE : ∀ᵐ v ∂ν, aritySpatialScale (r t) 2 * endpointAnchoredNorm (r t) p (Ycut v) ≤
      ENNReal.ofReal C * endpointAnchoredNorm (r v) p (wilsonRelativeLift (d v)) := by
    rw [hScale]
    exact (ae_restrict_mem measurableSet_Ioo).mono fun v hv ↦ by simpa only [one_mul] using hD v hv
  have hFirst' : aritySpatialScale (r t) 2 * endpointAnchoredNorm (r t) p F₀ ≤
      ENNReal.ofReal C * endpointAnchoredNorm ε p (wilsonRelativeLift f₀) := by
    simpa only [hScale, one_mul] using hFirst
  have h := endpointAnchoredNorm_duhamel_le ν (r t) p 2 F₀ F₁ Ycut hF₀ hYM hEq' _ _ hFirst' hBoundAE
  simpa only [hScale, one_mul] using h

end PAM4D
