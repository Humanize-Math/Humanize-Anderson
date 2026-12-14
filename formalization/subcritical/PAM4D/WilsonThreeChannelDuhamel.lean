import PAM4D.WilsonCompleteLowTransport
import PAM4D.WilsonAnchoredTimeIntegral

/-!
# Moving-radius Duhamel estimate for the three cumulant ranges
-/

open Function MeasureTheory Set
open scoped BigOperators Classical ENNReal

noncomputable section
namespace PAM4D

def wilsonChannelKernel (p k : ℕ) (v : ℝ) : ℝ :=
  if k = 1 then 1 else if k = 2 then Real.exp (-2 * v) else arityKernel p k v

theorem wilsonChannelKernel_nonneg (p k : ℕ) (v : ℝ) : 0 ≤ wilsonChannelKernel p k v := by
  unfold wilsonChannelKernel arityKernel
  by_cases hk₁ : k = 1
  · simp [hk₁]
  · rw [if_neg hk₁]
    split <;> positivity

set_option maxHeartbeats 600000 in
/-- Uniform transport for the actual three propagation factors. The
evenness and zero-mass requirements apply to the two low arities. -/
theorem wilsonChannel_heatTransport {p : ℕ} (hp : 2 ≤ p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {k : ℕ} (_hk : 1 ≤ k) {L R v : ℝ} [Fact (0 < L)],
      0 < R → 0 < v → ∀ (f : (Fin (2 * k - 1) → PAMTorus L) → ℂ), Measurable f → Continuous f →
      (k < 3 → ∀ z, f (-z) = f z) → (k < 3 → (∫ z, f z) = 0) →
      let r := R * Real.exp (-v)
      let t := δ * (R ^ 2 - r ^ 2)
      aritySpatialScale R k * endpointAnchoredNorm R p (wilsonExteriorHeatTransport t (wilsonRelativeLift f)) ≤
        ENNReal.ofReal (C * wilsonChannelKernel p k v) *
          (aritySpatialScale r k * endpointAnchoredNorm r p (wilsonRelativeLift f)) := by
  obtain ⟨C₁, hC₁, hOne⟩ := endpointAnchoredNorm_even_zeroMassHeatTransport_one hp hδ
  obtain ⟨C₂, hC₂, hTwo⟩ := endpointAnchoredNorm_even_zeroMassHeatTransport_two hp hδ
  obtain ⟨C₃, hC₃, hHigh⟩ := endpointAnchoredNorm_arityHeatTransport p hδ
  let C := C₁ + C₂ + C₃
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro k hk L R v hL hR hv f hf hFC hEven hMass r t
  have hr : 0 < r := by dsimp [r]; positivity
  have hrR : r < R :=
    (mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hv)) hR).trans_eq (mul_one R)
  have hC₁C : C₁ ≤ C := by dsimp [C]; linarith
  have hC₂C : C₂ ≤ C := by dsimp [C]; linarith
  have hC₃C : C₃ ≤ C := by dsimp [C]; linarith
  by_cases hk₁ : k = 1
  · subst k
    have hK : wilsonChannelKernel p 1 v = 1 := by simp [wilsonChannelKernel]
    rw [hK, mul_one C]
    exact (hOne hr hrR f hf hFC (hEven (by decide)) (hMass (by decide))).trans
      (mul_le_mul_right' (ENNReal.ofReal_le_ofReal hC₁C) _)
  by_cases hk₂ : k = 2
  · subst k
    have hRatio : (r / R) ^ 2 = Real.exp (-2 * v) := by
      rw [show r / R = Real.exp (-v) by dsimp [r]; field_simp [hR.ne'],
        ← Real.exp_nat_mul]
      congr 1
      ring
    have h := hTwo hr hrR f hf hFC (hEven (by decide)) (hMass (by decide))
    rw [hRatio, ← ENNReal.ofReal_mul hC₂] at h
    simp only [wilsonChannelKernel, if_neg (by decide : (2 : ℕ) ≠ 1), if_pos rfl]
    exact h.trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hC₂C (Real.exp_pos _).le)) _)
  · have hk₃ : 3 ≤ k := by omega
    simp only [wilsonChannelKernel, if_neg hk₁, if_neg hk₂]
    have hK : 0 ≤ arityKernel p k v := by unfold arityKernel; positivity
    exact (hHigh hk₃ hR hv f hf hFC).trans (mul_le_mul_right'
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC₃C hK)) _)

def wilsonLogRadius (ε t : ℝ) : ℝ := ε * Real.exp t

theorem wilsonLogRadius_target_ratio (ε s t : ℝ) :
    wilsonLogRadius ε t * Real.exp (-(t - s)) = wilsonLogRadius ε s := by
  rw [wilsonLogRadius, wilsonLogRadius, mul_assoc, ← Real.exp_add]
  congr 2
  ring

set_option maxHeartbeats 800000 in
/-- Derive the three-channel moving-radius Duhamel inequality from the
target-radius pointwise Duhamel identity in physical endpoints. -/
theorem wilsonChannel_duhamel {p : ℕ} (hp : 2 ≤ p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {k : ℕ} (_hk : 1 ≤ k) {L : ℝ} [Fact (0 < L)] {ε t : ℝ},
      0 < ε → 0 < t →
      ∀ (f₀ : (Fin (2 * k - 1) → PAMTorus L) → ℂ)
        (f : ℝ → (Fin (2 * k - 1) → PAMTorus L) → ℂ)
        (F₁ : (Fin ((2 * k - 1) + 1) → PAMTorus L) → ℂ),
        Measurable f₀ → Continuous f₀ → (k < 3 → ∀ z, f₀ (-z) = f₀ z) →
        (k < 3 → (∫ z, f₀ z) = 0) →
        (∀ s ∈ Ioo 0 t, Measurable (f s) ∧ Continuous (f s) ∧
          (k < 3 → ∀ z, f s (-z) = f s z) ∧ (k < 3 → (∫ z, f s z) = 0)) →
        let R := wilsonLogRadius ε t
        let ν := (volume : Measure ℝ).restrict (Ioo 0 t)
        let F₀ := wilsonExteriorHeatTransport (δ * (R ^ 2 - ε ^ 2)) (wilsonRelativeLift f₀)
        let Y (s : ℝ) := wilsonExteriorHeatTransport (δ * (R ^ 2 - wilsonLogRadius ε s ^ 2))
          (wilsonRelativeLift (f s))
        Measurable ((Ioo 0 t ×ˢ (Set.univ : Set (Fin ((2 * k - 1) + 1) → PAMTorus L))).indicator (uncurry Y)) →
        (∀ z, F₁ z = F₀ z + ∫ s, Y s z ∂ν) →
        aritySpatialScale R k * endpointAnchoredNorm R p F₁ ≤
          ENNReal.ofReal (C * wilsonChannelKernel p k t) *
            (aritySpatialScale ε k * endpointAnchoredNorm ε p (wilsonRelativeLift f₀)) +
          ∫⁻ s, ENNReal.ofReal (C * wilsonChannelKernel p k (t - s)) *
            (aritySpatialScale (wilsonLogRadius ε s) k *
              endpointAnchoredNorm (wilsonLogRadius ε s) p (wilsonRelativeLift (f s))) ∂ν := by
  obtain ⟨C, hC, hBound⟩ := wilsonChannel_heatTransport hp hδ
  refine ⟨C, hC, ?_⟩
  intro k hk L hL ε t hε ht f₀ f F₁ hf₀ hFC₀ hEven₀ hMass₀ hf R ν F₀ Y hY hD
  have hR : 0 < R := by dsimp [R, wilsonLogRadius]; positivity
  have hF₀ : Measurable F₀ :=
    wilsonExteriorHeatTransport_measurable _ (wilsonRelativeLift_measurable hf₀)
  have hFirst := hBound hk hR ht f₀ hf₀ hFC₀ hEven₀ hMass₀
  have hRatio₀ : R * Real.exp (-t) = ε := by
    simpa [R, wilsonLogRadius] using wilsonLogRadius_target_ratio ε 0 t
  simp only [hRatio₀] at hFirst
  let Ycut (s : ℝ) (z : Fin ((2 * k - 1) + 1) → PAMTorus L) :=
    (Ioo 0 t ×ˢ Set.univ).indicator (uncurry Y) (s, z)
  have hAE : ∀ᵐ s ∂ν, s ∈ Ioo 0 t := ae_restrict_mem measurableSet_Ioo
  have hYeq (s : ℝ) (hs : s ∈ Ioo 0 t) : Ycut s = Y s := by
    funext z
    have hMem : (s, z) ∈ (Ioo 0 t ×ˢ Set.univ) := ⟨hs, mem_univ z⟩
    exact indicator_of_mem hMem (uncurry Y)
  have hDcut (z : Fin ((2 * k - 1) + 1) → PAMTorus L) : F₁ z = F₀ z + ∫ s, Ycut s z ∂ν := by
    rw [hD z]
    congr 1
    exact integral_congr_ae (hAE.mono fun s hs ↦ congrFun (hYeq s hs).symm z)
  apply endpointAnchoredNorm_duhamel_le ν R p k F₀ F₁ Ycut hF₀ hY hDcut _ _ hFirst
  filter_upwards [hAE] with s hs
  rw [hYeq s hs]
  obtain ⟨hfs, hFC, hEven, hMass⟩ := hf s hs
  have hT := hBound hk hR (sub_pos.mpr hs.2) (f s) hfs hFC hEven hMass
  simpa only [Y, R, wilsonLogRadius_target_ratio] using hT

end PAM4D
