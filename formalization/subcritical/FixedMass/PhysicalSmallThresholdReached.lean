import FixedMass.PhysicalSmallThresholdComparable
import FixedMass.PhysicalSmallThresholdGaussianFar
import FixedMass.PhysicalSmallThresholdScreenedReached

/-! The three small-threshold branches on the same physical family of
ordinary histories, with one rate chosen before the sequence. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Interval Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
theorem exists_eventually_physicalSmallThreshold_reached_strict_with_margin_uniform
    {m δ α c A d a B H z₁ strength C₀ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4)
    (hα : 0 < α) (hα' : 2*α < 1) (hc : 0 < c) (hA : 0 < A) (hSize : A*c^2 ≤ 1/8)
    (hd : 0 < d) (ha : 1 < a) (ha' : Real.log a ≤ Real.log (4/3))
    (hB : 16 ≤ B) (hH : 0 ≤ H) (hz₁ : 0 < z₁) (hstrength : 0 < strength) (hC₀ : 0 ≤ C₀)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    ∃ c₁ > 0, ∀ {S K rate tailRate : ℝ}, 0 ≤ S → 1 ≤ K → 0 < rate → rate ≤ c₁ → 0 < tailRate →
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {I : Type*} {l : Filter I} (ε z u counterterm : I → ℝ)
      (hε : ∀ i, 0 < ε i) (hε₁ : ∀ i, ε i < 1)
      (hL : Tendsto (fun i ↦ logCutoff (ε i)) l atTop) (hz : Tendsto z l (𝓝[>] (0:ℝ)))
      (N : I → ℕ) (q : ∀ i, Fin (N i) → ScreeningRadius),
    let L (i : I) := logCutoff (ε i)
    let r₀ (i : I) := c*ε i
    let hr₀ (i : I) := mul_pos hc (hε i)
    let r (i : I) (v : ℝ) := r₀ i*Real.exp v
    let R (i : I) := r i (u i)
    let hR (i : I) := mul_pos (hr₀ i) (Real.exp_pos (u i))
    let hθ (i : I) := mul_pos hα (sq_pos_of_pos (hR i))
    let ζ (i : I) := roughThreshold strength (L i) k₀
    let U (i : I) := clampedScreeningInitial hA.le strength (ε i) (counterterm i)
      (φ.sample W (ε i)) (φ.measurable_sample W (ε i))
    let μ (i : I) := physicalScreeningProductLaw P (L i) (q i)
    let V (i : I) := fun p ↦ effectivePotential (cutoffGreen m ((R i)^2) hm (pow_pos (hR i) 2))
      ((physicalScreeningOnProduct m hm (U i) (q i)).operator p)
    let t (j : ℕ) := (j:ℝ)*Real.log a
    let start (i : I) := max 0 (u i-20*Real.log (L i))
    let mid (i : I) := max 0 (physicalNonlinearPointSplitTime (u i))
    let ℓ (i : I) := screeningClockPrefixIndex t (N i) (start i)
    let j (i : I) := screeningClockPrefixIndex t (N i) (mid i)
    let hℓ (i : I) := screeningClockPrefixIndex_le t (N i) (start i)
    let hj (i : I) := screeningClockPrefixIndex_le t (N i) (mid i)
    let qₛ (i : I) := q i ∘ Fin.castLE (hℓ i)
    let qₘ (i : I) := q i ∘ Fin.castLE (hj i)
    let μₛ (i : I) := physicalScreeningProductLaw P (L i) (qₛ i)
    let μₘ (i : I) := physicalScreeningProductLaw P (L i) (qₘ i)
    let Xₛ (i : I) := ordinaryEffectivePath hm (r₀ i) (physicalScreeningOnProduct m hm (U i) (qₛ i)).operator (start i)
    let Vₘ (i : I) := ordinaryEffectivePath hm (r₀ i) (physicalScreeningValidOnProduct hm (U i) (qₘ i)).operator (mid i)
    (∀ᶠ i in l, PhysicalOrdinaryReachedWindow P hm (hr₀ i) hα (L i) δ a B H (ε i*φ.radius)
      tailRate d 1 (K*ζ i) z₁ (u i) (U i) (q i)) →
    (∀ᶠ i in l, PhysicalOrdinaryPastRough P hm (hr₀ i) hα (L i) a tailRate 1 (ζ i) z₁ (U i) (q i)) →
    (∀ᶠ i in l, ε i*(2*(φ.radius+3)) < 1 ∧ |counterterm i| * (r₀ i)^2 ≤ 1/8 ∧
      |counterterm i| * (r₀ i)^2 ≤ S*coupling strength (ε i)^2 ∧ coupling strength (ε i) ≤ 1 ∧
      ζ i ≤ z i ∧ K*ζ i ≤ z₁ ∧ z i ≤ 1) →
    (∀ᶠ i in l, 0 ≤ u i-20*Real.log (L i) → ‖(L i:ℂ)*physicalArityFullMass (μₛ i)
      (mul_pos hα (sq_pos_of_pos (mul_pos (hr₀ i) (Real.exp_pos (start i))))) (Xₛ i) 2‖ ≤ C₀) →
    ∀ {Aband Dy : ℝ} (hAband : 0 ≤ Aband) (hDy : 0 ≤ Dy) (j₀ : ℕ),
    (∀ᶠ i in l, 0 ≤ physicalNonlinearPointSplitTime (u i) →
      |physicalNormalizedMean P (L i) m hm (r₀ i) hA.le strength (ε i)
      (φ.sample W (ε i)) (φ.measurable_sample W (ε i)) (qₘ i)
      (unitTorusConstantDomain : UnitTorusL2) (counterterm i,mid i)| ≤ Aband*(coupling strength (ε i))^2) →
    (∀ᶠ i in l, 0 ≤ physicalNonlinearPointSplitTime (u i) →
      ordinaryCumulantNorm 1 (r i (mid i)) (removeCumulantDiagonal (α*cutoffTime (r₀ i) (mid i))
      (physicalRelativeCumulant (μₘ i) (mul_pos hα (cutoffTime_pos (hr₀ i) (mid i))) (fun _ : Fin 1 ↦ Vₘ i)
        physicalMeanEndpointOrder)) ≤ Dy*(1+Real.log (L i))^j₀*(coupling strength (ε i))^2) →
    ∀ᶠ i in l, ∀ o : UnitTorus,
      (μ i).real (physicalRoughKernelGood (hθ i) (R i) (7*z i/8) (V i) o)ᶜ < Real.exp (-(rate*L i*(z i)^2)) := by
  have ha₁ : Real.log a ≤ 1 := ha'.trans (by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4/3)
    linarith only [h])
  obtain ⟨c₁,hc₁,hComparable⟩ := exists_eventually_physicalSmallThreshold_comparable_strict_with_margin_uniform
    (H := H) hm hδ hδsmall hα hα' hc hA hSize hd ha ha₁ hB hz₁ hstrength hk₀
  obtain ⟨c₂,hc₂,hRaw⟩ := exists_eventually_physicalSmallThreshold_gaussian_far_strict_with_margin_uniform
    hm hδ hδsmall hα hα' hc hA hSize hd ha ha' hB hH hz₁ hstrength hk₀
  obtain ⟨c₃,hc₃,hScreened⟩ := exists_eventually_physicalSmallThreshold_screened_reached_strict_with_margin
    hm hδ hα hα' hc hA.le hd ha ha' hB hH hz₁ hstrength hC₀ hk₀
  refine ⟨min c₁ (min c₂ c₃),lt_min hc₁ (lt_min hc₂ hc₃),?_⟩
  intro S K rate tailRate hS hK hrate hrate' hTailRate Ω _ P _ φ W I l ε z u counterterm hε hε₁ hL hz N q
    L r₀ hr₀ r R hR hθ ζ U μ V t start mid ℓ j hℓ hj qₛ qₘ μₛ μₘ Xₛ Vₘ hWin hPast hData hMass
    Aband Dy hAband hDy j₀ hMean hCumulant
  let s₁ := {i : I | physicalNonlinearPointSplitTime (u i) ≤ 0}
  let s₂ := {i : I | 0 ≤ physicalNonlinearPointSplitTime (u i) ∧ u i-20*Real.log (L i) ≤ 0}
  let s₃ := {i : I | 0 ≤ u i-20*Real.log (L i)}
  let Good (i : I) := ∀ o : UnitTorus,
    (μ i).real (physicalRoughKernelGood (hθ i) (R i) (7*z i/8) (V i) o)ᶜ < Real.exp (-(rate*L i*(z i)^2))
  have hs₁ : ∀ᶠ i in l ⊓ 𝓟 s₁, i ∈ s₁ := eventually_inf_principal.mpr (.of_forall fun _ h ↦ h)
  have hs₂ : ∀ᶠ i in l ⊓ 𝓟 s₂, i ∈ s₂ := eventually_inf_principal.mpr (.of_forall fun _ h ↦ h)
  have hs₃ : ∀ᶠ i in l ⊓ 𝓟 s₃, i ∈ s₃ := eventually_inf_principal.mpr (.of_forall fun _ h ↦ h)
  have h₁ : ∀ᶠ i in l ⊓ 𝓟 s₁, Good i := by
    refine hComparable hS hK hrate (hrate'.trans (min_le_left _ _)) hTailRate φ W ε z u counterterm hε hε₁
      (hL.mono_left inf_le_left) (hz.mono_left inf_le_left) N q (hWin.filter_mono inf_le_left) ?_
    filter_upwards [hData.filter_mono inf_le_left,hs₁] with i h hi
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2,hi⟩
  have h₂ : ∀ᶠ i in l ⊓ 𝓟 s₂, Good i := by
    refine hRaw hS hK hrate (hrate'.trans ((min_le_right _ _).trans (min_le_left _ _))) hTailRate φ W
      ε z u counterterm hε hε₁ (hL.mono_left inf_le_left) (hz.mono_left inf_le_left) N q
      (hWin.filter_mono inf_le_left) (hPast.filter_mono inf_le_left) ?_ hAband hDy j₀
        ((hs₂.and (hMean.filter_mono inf_le_left)).mono fun _ h ↦ h.2 h.1.1)
        ((hs₂.and (hCumulant.filter_mono inf_le_left)).mono fun _ h ↦ h.2 h.1.1)
    filter_upwards [hData.filter_mono inf_le_left,hs₂] with i h hi
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2,hi⟩
  have h₃ : ∀ᶠ i in l ⊓ 𝓟 s₃, Good i := by
    have hSplit₃ : ∀ᶠ i in l ⊓ 𝓟 s₃, 0 ≤ physicalNonlinearPointSplitTime (u i) := by
      filter_upwards [hs₃,(hL.eventually_ge_atTop (2:ℝ)).filter_mono inf_le_left] with i hi hLi
      exact hi.trans (physicalNonlinearPoint_screened_initialClock_le_split hLi)
    refine hScreened hK hrate (hrate'.trans ((min_le_right _ _).trans (min_le_right _ _))) hTailRate φ W
      ε z u counterterm hε hε₁ (hL.mono_left inf_le_left) (hz.mono_left inf_le_left) N q
      (hWin.filter_mono inf_le_left) (hPast.filter_mono inf_le_left) ?_
      ((hs₃.and (hMass.filter_mono inf_le_left)).mono fun _ h ↦ h.2 h.1) hAband hDy j₀
        ((hSplit₃.and (hMean.filter_mono inf_le_left)).mono fun _ h ↦ h.2 h.1)
        ((hSplit₃.and (hCumulant.filter_mono inf_le_left)).mono fun _ h ↦ h.2 h.1)
    filter_upwards [hData.filter_mono inf_le_left,hs₃] with i h hi
    exact ⟨h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2,hi⟩
  filter_upwards [eventually_inf_principal.mp h₁,eventually_inf_principal.mp h₂,eventually_inf_principal.mp h₃] with i h₁ h₂ h₃
  rcases le_or_gt (physicalNonlinearPointSplitTime (u i)) 0 with hcmp|hfar
  · exact h₁ hcmp
  rcases le_or_gt (u i-20*Real.log (L i)) 0 with hraw|hscreened
  · exact h₂ ⟨hfar.le,hraw⟩
  · exact h₃ hscreened.le

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 3500 in
theorem exists_eventually_physicalSmallThreshold_reached_strict_with_margin
    {m δ α c A d a B H z₁ strength C₀ S : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4)
    (hα : 0 < α) (hα' : 2*α < 1) (hc : 0 < c) (hA : 0 < A) (hSize : A*c^2 ≤ 1/8)
    (hd : 0 < d) (ha : 1 < a) (ha' : Real.log a ≤ Real.log (4/3))
    (hB : 16 ≤ B) (hH : 0 ≤ H) (hz₁ : 0 < z₁) (hstrength : 0 < strength) (hC₀ : 0 ≤ C₀) (hS : 0 ≤ S)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    ∃ c₁ > 0, ∀ {K rate tailRate : ℝ}, 1 ≤ K → 0 < rate → rate ≤ c₁ → 0 < tailRate →
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {I : Type*} {l : Filter I} (ε z u counterterm : I → ℝ)
      (hε : ∀ i, 0 < ε i) (hε₁ : ∀ i, ε i < 1)
      (hL : Tendsto (fun i ↦ logCutoff (ε i)) l atTop) (hz : Tendsto z l (𝓝[>] (0:ℝ)))
      (N : I → ℕ) (q : ∀ i, Fin (N i) → ScreeningRadius),
    let L (i : I) := logCutoff (ε i)
    let r₀ (i : I) := c*ε i
    let hr₀ (i : I) := mul_pos hc (hε i)
    let r (i : I) (v : ℝ) := r₀ i*Real.exp v
    let R (i : I) := r i (u i)
    let hR (i : I) := mul_pos (hr₀ i) (Real.exp_pos (u i))
    let hθ (i : I) := mul_pos hα (sq_pos_of_pos (hR i))
    let ζ (i : I) := roughThreshold strength (L i) k₀
    let U (i : I) := clampedScreeningInitial hA.le strength (ε i) (counterterm i)
      (φ.sample W (ε i)) (φ.measurable_sample W (ε i))
    let μ (i : I) := physicalScreeningProductLaw P (L i) (q i)
    let V (i : I) := fun p ↦ effectivePotential (cutoffGreen m ((R i)^2) hm (pow_pos (hR i) 2))
      ((physicalScreeningOnProduct m hm (U i) (q i)).operator p)
    let t (j : ℕ) := (j:ℝ)*Real.log a
    let start (i : I) := max 0 (u i-20*Real.log (L i))
    let mid (i : I) := max 0 (physicalNonlinearPointSplitTime (u i))
    let ℓ (i : I) := screeningClockPrefixIndex t (N i) (start i)
    let j (i : I) := screeningClockPrefixIndex t (N i) (mid i)
    let hℓ (i : I) := screeningClockPrefixIndex_le t (N i) (start i)
    let hj (i : I) := screeningClockPrefixIndex_le t (N i) (mid i)
    let qₛ (i : I) := q i ∘ Fin.castLE (hℓ i)
    let qₘ (i : I) := q i ∘ Fin.castLE (hj i)
    let μₛ (i : I) := physicalScreeningProductLaw P (L i) (qₛ i)
    let μₘ (i : I) := physicalScreeningProductLaw P (L i) (qₘ i)
    let Xₛ (i : I) := ordinaryEffectivePath hm (r₀ i) (physicalScreeningOnProduct m hm (U i) (qₛ i)).operator (start i)
    let Vₘ (i : I) := ordinaryEffectivePath hm (r₀ i) (physicalScreeningValidOnProduct hm (U i) (qₘ i)).operator (mid i)
    (∀ᶠ i in l, PhysicalOrdinaryReachedWindow P hm (hr₀ i) hα (L i) δ a B H (ε i*φ.radius)
      tailRate d 1 (K*ζ i) z₁ (u i) (U i) (q i)) →
    (∀ᶠ i in l, PhysicalOrdinaryPastRough P hm (hr₀ i) hα (L i) a tailRate 1 (ζ i) z₁ (U i) (q i)) →
    (∀ᶠ i in l, ε i*(2*(φ.radius+3)) < 1 ∧ |counterterm i| * (r₀ i)^2 ≤ 1/8 ∧
      |counterterm i| * (r₀ i)^2 ≤ S*coupling strength (ε i)^2 ∧ coupling strength (ε i) ≤ 1 ∧
      ζ i ≤ z i ∧ K*ζ i ≤ z₁ ∧ z i ≤ 1) →
    (∀ᶠ i in l, 0 ≤ u i-20*Real.log (L i) → ‖(L i:ℂ)*physicalArityFullMass (μₛ i)
      (mul_pos hα (sq_pos_of_pos (mul_pos (hr₀ i) (Real.exp_pos (start i))))) (Xₛ i) 2‖ ≤ C₀) →
    ∀ {Aband Dy : ℝ} (hAband : 0 ≤ Aband) (hDy : 0 ≤ Dy) (j₀ : ℕ),
    (∀ᶠ i in l, 0 ≤ physicalNonlinearPointSplitTime (u i) →
      |physicalNormalizedMean P (L i) m hm (r₀ i) hA.le strength (ε i)
      (φ.sample W (ε i)) (φ.measurable_sample W (ε i)) (qₘ i)
      (unitTorusConstantDomain : UnitTorusL2) (counterterm i,mid i)| ≤ Aband*(coupling strength (ε i))^2) →
    (∀ᶠ i in l, 0 ≤ physicalNonlinearPointSplitTime (u i) →
      ordinaryCumulantNorm 1 (r i (mid i)) (removeCumulantDiagonal (α*cutoffTime (r₀ i) (mid i))
      (physicalRelativeCumulant (μₘ i) (mul_pos hα (cutoffTime_pos (hr₀ i) (mid i))) (fun _ : Fin 1 ↦ Vₘ i)
        physicalMeanEndpointOrder)) ≤ Dy*(1+Real.log (L i))^j₀*(coupling strength (ε i))^2) →
    ∀ᶠ i in l, ∀ o : UnitTorus,
      (μ i).real (physicalRoughKernelGood (hθ i) (R i) (7*z i/8) (V i) o)ᶜ < Real.exp (-(rate*L i*(z i)^2)) := by
  obtain ⟨cap,hcap,hApply⟩ := exists_eventually_physicalSmallThreshold_reached_strict_with_margin_uniform
    hm hδ hδsmall hα hα' hc hA hSize hd ha ha' hB hH hz₁ hstrength hC₀ hk₀
  exact ⟨cap,hcap,fun {K rate tailRate} ↦ hApply (K := K) (rate := rate) (tailRate := tailRate) hS⟩

set_option maxHeartbeats 2100000 in
theorem exists_eventually_physicalSmallThreshold_reached_strict
    {m δ α c A d a B H z₁ strength C₀ S : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4)
    (hα : 0 < α) (hα' : 2*α < 1) (hc : 0 < c) (hA : 0 < A) (hSize : A*c^2 ≤ 1/8)
    (hd : 0 < d) (ha : 1 < a) (ha' : Real.log a ≤ Real.log (4/3))
    (hB : 16 ≤ B) (hH : 0 ≤ H) (hz₁ : 0 < z₁) (hstrength : 0 < strength) (hC₀ : 0 ≤ C₀) (hS : 0 ≤ S)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    ∃ c₁ > 0, ∀ {K rate tailRate : ℝ}, 1 ≤ K → 0 < rate → rate ≤ c₁ → 0 < tailRate →
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {I : Type*} {l : Filter I} (ε z u counterterm : I → ℝ)
      (hε : ∀ i, 0 < ε i) (hε₁ : ∀ i, ε i < 1)
      (hL : Tendsto (fun i ↦ logCutoff (ε i)) l atTop) (hz : Tendsto z l (𝓝[>] (0:ℝ)))
      (N : I → ℕ) (q : ∀ i, Fin (N i) → ScreeningRadius),
    let L (i : I) := logCutoff (ε i)
    let r₀ (i : I) := c*ε i
    let hr₀ (i : I) := mul_pos hc (hε i)
    let r (i : I) (v : ℝ) := r₀ i*Real.exp v
    let R (i : I) := r i (u i)
    let hR (i : I) := mul_pos (hr₀ i) (Real.exp_pos (u i))
    let hθ (i : I) := mul_pos hα (sq_pos_of_pos (hR i))
    let ζ (i : I) := roughThreshold strength (L i) k₀
    let U (i : I) := clampedScreeningInitial hA.le strength (ε i) (counterterm i)
      (φ.sample W (ε i)) (φ.measurable_sample W (ε i))
    let μ (i : I) := physicalScreeningProductLaw P (L i) (q i)
    let V (i : I) := fun p ↦ effectivePotential (cutoffGreen m ((R i)^2) hm (pow_pos (hR i) 2))
      ((physicalScreeningOnProduct m hm (U i) (q i)).operator p)
    let t (j : ℕ) := (j:ℝ)*Real.log a
    let start (i : I) := max 0 (u i-20*Real.log (L i))
    let mid (i : I) := max 0 (physicalNonlinearPointSplitTime (u i))
    let ℓ (i : I) := screeningClockPrefixIndex t (N i) (start i)
    let j (i : I) := screeningClockPrefixIndex t (N i) (mid i)
    let hℓ (i : I) := screeningClockPrefixIndex_le t (N i) (start i)
    let hj (i : I) := screeningClockPrefixIndex_le t (N i) (mid i)
    let qₛ (i : I) := q i ∘ Fin.castLE (hℓ i)
    let qₘ (i : I) := q i ∘ Fin.castLE (hj i)
    let μₛ (i : I) := physicalScreeningProductLaw P (L i) (qₛ i)
    let μₘ (i : I) := physicalScreeningProductLaw P (L i) (qₘ i)
    let Xₛ (i : I) := ordinaryEffectivePath hm (r₀ i) (physicalScreeningOnProduct m hm (U i) (qₛ i)).operator (start i)
    let Vₘ (i : I) := ordinaryEffectivePath hm (r₀ i) (physicalScreeningValidOnProduct hm (U i) (qₘ i)).operator (mid i)
    (∀ᶠ i in l, PhysicalOrdinaryReachedWindow P hm (hr₀ i) hα (L i) δ a B H (ε i*φ.radius)
      tailRate d 1 (K*ζ i) z₁ (u i) (U i) (q i)) →
    (∀ᶠ i in l, PhysicalOrdinaryPastRough P hm (hr₀ i) hα (L i) a tailRate 1 (ζ i) z₁ (U i) (q i)) →
    (∀ᶠ i in l, ε i*(2*(φ.radius+3)) < 1 ∧ |counterterm i| * (r₀ i)^2 ≤ 1/8 ∧
      |counterterm i| * (r₀ i)^2 ≤ S*coupling strength (ε i)^2 ∧ coupling strength (ε i) ≤ 1 ∧
      ζ i ≤ z i ∧ K*ζ i ≤ z₁ ∧ z i ≤ 1) →
    (∀ᶠ i in l, 0 ≤ u i-20*Real.log (L i) → ‖(L i:ℂ)*physicalArityFullMass (μₛ i)
      (mul_pos hα (sq_pos_of_pos (mul_pos (hr₀ i) (Real.exp_pos (start i))))) (Xₛ i) 2‖ ≤ C₀) →
    ∀ {Aband Dy : ℝ} (hAband : 0 ≤ Aband) (hDy : 0 ≤ Dy) (j₀ : ℕ),
    (∀ᶠ i in l, 0 ≤ physicalNonlinearPointSplitTime (u i) →
      |physicalNormalizedMean P (L i) m hm (r₀ i) hA.le strength (ε i)
      (φ.sample W (ε i)) (φ.measurable_sample W (ε i)) (qₘ i)
      (unitTorusConstantDomain : UnitTorusL2) (counterterm i,mid i)| ≤ Aband*(coupling strength (ε i))^2) →
    (∀ᶠ i in l, 0 ≤ physicalNonlinearPointSplitTime (u i) →
      ordinaryCumulantNorm 1 (r i (mid i)) (removeCumulantDiagonal (α*cutoffTime (r₀ i) (mid i))
      (physicalRelativeCumulant (μₘ i) (mul_pos hα (cutoffTime_pos (hr₀ i) (mid i))) (fun _ : Fin 1 ↦ Vₘ i)
        physicalMeanEndpointOrder)) ≤ Dy*(1+Real.log (L i))^j₀*(coupling strength (ε i))^2) →
    ∀ᶠ i in l, ∀ o : UnitTorus,
      (μ i).real (physicalRoughKernelGood (hθ i) (R i) (z i) (V i) o)ᶜ < Real.exp (-(rate*L i*(z i)^2)) := by
  obtain ⟨c₁,hc₁,hMain⟩ := exists_eventually_physicalSmallThreshold_reached_strict_with_margin
    hm hδ hδsmall hα hα' hc hA hSize hd ha ha' hB hH hz₁ hstrength hC₀ hS hk₀
  refine ⟨c₁,hc₁,?_⟩
  intro K rate tailRate hK hrate hrate' hTailRate Ω _ P _ φ W I l ε z u counterterm hε hε₁ hL hz N q
    L r₀ hr₀ r R hR hθ ζ U μ V t start mid ℓ j hℓ hj qₛ qₘ μₛ μₘ Xₛ Vₘ hWin hPast hData hMass
    Aband Dy hAband hDy j₀ hMean hCumulant
  have hMargin := hMain hK hrate hrate' hTailRate φ W ε z u counterterm hε hε₁ hL hz N q
    hWin hPast hData hMass hAband hDy j₀ hMean hCumulant
  filter_upwards [hMargin,hz self_mem_nhdsWithin] with i hi hz₀
  intro o
  have hz' : 0 < z i := hz₀
  exact (measureReal_physicalRoughKernelBad_antitone (μ i) (hθ i) (V i) o
    (show 7*z i/8 ≤ z i by linarith only [hz'])).trans_lt (hi o)

end FixedMass
