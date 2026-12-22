import PAM4D.WilsonDuhamelReindex
import PAM4D.WilsonSectorCovarianceRegularity
import PAM4D.WilsonSectorCutoffContinuity
import PAM4D.WilsonTransportedSourceBound
import PAM4D.WilsonThreeChannelDuhamel

/-!
# Actual mixed-sector higher-arity Duhamel with uniform propagation
-/

open Function MeasureTheory Polynomial Set
open scoped Classical ContinuousMap Polynomial Topology ENNReal

noncomputable section
namespace PAM4D

set_option maxHeartbeats 950000 in
theorem wilsonSectorLogEndpointDensity_weighted_duhamel_high {p : ℕ} (hp : 2 ≤ p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {V : Type} [Fintype V] {L : ℝ} [Fact (0 < L)] {k : ℕ}, 3 ≤ k →
      ∀ (e : Fin ((2*k-1)+1) ≃ V × Bool) (hL : 1 ≤ L)
      (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P) {φ : Coordinates 4 → ℝ}
      (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
      {B : ℝ} (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
      (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
      (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
      (A : Ω → C(PAMTorus L, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
      (hAM : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P)
      (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re) (hm : ∀ i, 0 < (m i*u i).re)
      {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
      (M n : V → ℕ) (hn : ∀ i, n i ≤ M i) {ε ρ γ a₀ t : ℝ}
      (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 < γ) (ha₀ : 0 < a₀) (hερ : ε ≤ ρ)
      (ht₀ : 0 < t) (ht : t < wilsonSectorFullEnd ε ρ γ a₀) (root : V),
      let r := wilsonLogRadius ε
      let F := wilsonSectorLogEndpointDensity (Ω := Ω) (V := V) (L := L) (P := P)
        u m hu huRe hm hε hδ ρ γ a₀ G Q M n A
      let D := wilsonSectorLogEndpointSource (Ω := Ω) (V := V) (L := L) (P := P)
        u m hu huRe hε hδ ρ γ a₀ G Q M n A
      aritySpatialScale (r t) k * endpointAnchoredNorm (r t) p (F t) ≤
        ENNReal.ofReal (C * arityKernel p k t) * (aritySpatialScale ε k * endpointAnchoredNorm ε p (F 0)) +
        ∫⁻ v in Ioo 0 t, ENNReal.ofReal (C * arityKernel p k (t-v)) *
          (aritySpatialScale (r v) k * endpointAnchoredNorm (r v) p (D v)) := by
  obtain ⟨C, hC, hBound⟩ := wilsonChannel_duhamel hp hδ
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ V _ L _ k hk e hL W φ hφ hcφ B hφM hB ξ hξ hVersion A hA hAM hMom u m hu huRe hm G Q hG hQ M n hn
    ε ρ γ a₀ t hε hρ hγ ha₀ hερ ht₀ ht root r F D
  let a (v : ℝ) := δ * (r t ^ 2 - r v ^ 2)
  let Z := V × Bool → PAMTorus L
  have hF (v : ℝ) (hv : v ∈ Icc 0 t) : Continuous (F v) ∧ (∀ b z, F v (fun j ↦ b + z j) = F v z) := by
    have hv' : v < wilsonSectorFullEnd ε ρ γ a₀ := hv.2.trans_lt ht
    let b := δ*r v^2
    have hb : 0 < b := mul_pos hδ (sq_pos_of_pos (wilsonLogRadius_pos hε v))
    let s := wilsonSectorHeatTime ε ρ γ a₀ v
    have hEq : F v = wilsonSectorCutoffWhiteEndpointCumulant (P := P) u m hu huRe hb s G Q M n A := by
      funext z
      rw [← wilsonSectorStochasticEndpointPath_eq_white]
      unfold F wilsonSectorLogEndpointDensity wilsonEndpointCumulantOnGreen wilsonSectorStochasticEndpointPath
        wilsonSectorSampleEndpointPath wilsonSmoothedVertexEndpoint uvAngledTestedVertexPath
      simp only [wilsonSectorClosedGreen,if_pos hv',b,r,s]
    rw [hEq]
    exact ⟨wilsonSectorCutoffWhiteEndpointCumulant_continuous hL W hφ hcφ hφM hB ξ hξ hVersion A hA
      u m hu huRe hb s hG hQ M n root,
      wilsonSectorCutoffWhiteEndpointCumulant_stationary hL W hφ hcφ hφM hB ξ hξ hVersion A hA
        u m hu huRe hb s hG hQ M n root⟩
  have hD (v : ℝ) (hv : v < t) : Continuous (D v) ∧ (∀ b z, D v (fun j ↦ b + z j) = D v z) := by
    let b := δ*r v^2
    have hb : 0 < b := mul_pos hδ (sq_pos_of_pos (wilsonLogRadius_pos hε v))
    let s := wilsonSectorHeatTime ε ρ γ a₀ v
    have hs : 0 < s := wilsonSectorHeatTime_pos hε hγ ha₀ (hv.trans ht)
    obtain ⟨_,hC,_⟩ := wilsonSectorStochasticEndpointPath_regular u m hu huRe hG hQ M n hn hb A hAM hMom
    have hDC : Continuous (fun z : Z ↦ wilsonSectorStochasticEndpointTangent (P := P)
        u m hu huRe G Q M n hb A (s,z)) :=
      continuous_iff_continuousOn_univ.mpr (hC.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun z _ ↦ ⟨hs,Set.mem_univ z⟩))
    refine ⟨continuous_const.smul hDC,fun y z ↦ ?_⟩
    exact congrArg (wilsonSectorJacobian ρ γ a₀ s • ·)
      (wilsonSectorStochasticEndpointTangent_stationary hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom
        u m hu huRe hb hs hG hQ M n hn root y z)
  have hF0 := hF 0 ⟨le_rfl,ht₀.le⟩
  have hFt := hF t ⟨ht₀.le,le_rfl⟩
  let Y₀ (v : ℝ) := wilsonExteriorHeatTransport (a v) (D v)
  have hYM₀ : Measurable ((Ioo 0 t ×ˢ (univ : Set Z)).indicator (uncurry Y₀)) :=
    wilsonSectorLogEndpointTransportedSource_measurable u m hu huRe hG hQ M n hn A hAM hMom hε hγ ha₀ hδ ht
  have hYB₀ : ∃ K : ℝ, 0 ≤ K ∧ ∀ v ∈ Ioo 0 t, ∀ z, ‖Y₀ v z‖ ≤ K :=
    wilsonSectorLogEndpointTransportedSource_bounded u m hu huRe hG hQ M n hn A hAM hMom hε hρ hγ ha₀ hδ ht
  have hEq₀ (z : Z) : F t z = wilsonExteriorHeatTransport (a 0) (F 0) z + ∫ v in Ioo 0 t, Y₀ v z :=
    wilsonSectorLogEndpointDensity_duhamel u m hu huRe hm hG hQ M n hn A hAM hMom hε hρ hγ ha₀ hδ hερ ht₀ ht z
  obtain ⟨hYM, _, hEq⟩ := wilsonRelativeDuhamel_reindex e t a (F 0) (F t) D hF0.2 hFt.2
    (fun v hv ↦ (hD v hv.2).2) hYM₀ hYB₀ hEq₀
  let f₀ := wilsonEndpointRelativeProfile e (F 0)
  let f₁ := wilsonEndpointRelativeProfile e (F t)
  let f (v : ℝ) := wilsonEndpointRelativeProfile e (D v)
  have hf₀ : Continuous f₀ := wilsonEndpointRelativeProfile_continuous e hF0.1
  have hf (v : ℝ) (hv : v ∈ Ioo 0 t) : Continuous (f v) :=
    wilsonEndpointRelativeProfile_continuous e (hD v hv.2).1
  have hEq' (z : Fin ((2*k-1)+1) → PAMTorus L) :
      wilsonRelativeLift f₁ z = wilsonExteriorHeatTransport (δ * (r t^2-ε^2)) (wilsonRelativeLift f₀) z +
        ∫ v in Ioo 0 t, wilsonExteriorHeatTransport (a v) (wilsonRelativeLift (f v)) z := by
    simpa only [a,r,wilsonLogRadius,Real.exp_zero,mul_one] using hEq z
  have h := hBound (k := k) (by omega) hε ht₀ f₀ f (wilsonRelativeLift f₁) hf₀.measurable hf₀
    (fun h ↦ (not_lt_of_ge hk h).elim) (fun h ↦ (not_lt_of_ge hk h).elim)
    (fun v hv ↦ ⟨(hf v hv).measurable,hf v hv,fun h ↦ (not_lt_of_ge hk h).elim,
      fun h ↦ (not_lt_of_ge hk h).elim⟩) hYM hEq'
  have hK (v : ℝ) : wilsonChannelKernel p k v = arityKernel p k v := by
    simp [wilsonChannelKernel, show k ≠ 1 by omega, show k ≠ 2 by omega]
  have hNorm (s : ℝ) (U : Z → ℂ) (hU : Continuous U) (hUS : ∀ b z, U (fun j ↦ b + z j) = U z) :
      endpointAnchoredNorm s p (wilsonRelativeLift (wilsonEndpointRelativeProfile e U)) =
        endpointAnchoredNorm s p U := by
    rw [wilsonEndpointRelativeProfile_lift_eq e hUS]
    exact endpointAnchoredNorm_reindex 0 e s p U hU.measurable hUS
  have hN₀ : endpointAnchoredNorm ε p (wilsonRelativeLift f₀) = endpointAnchoredNorm ε p (F 0) :=
    hNorm ε (F 0) hF0.1 hF0.2
  have hN₁ : endpointAnchoredNorm (r t) p (wilsonRelativeLift f₁) = endpointAnchoredNorm (r t) p (F t) :=
    hNorm (r t) (F t) hFt.1 hFt.2
  rw [← hN₁]
  simp only [hN₀,hK] at h
  refine h.trans_eq (congrArg (_ + ·) (lintegral_congr_ae ?_))
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioo 0 t) measurableSet_Ioo] with v hv
  exact congrArg (fun z ↦ ENNReal.ofReal (C * arityKernel p k (t-v)) * (aritySpatialScale (r v) k * z)) (hNorm (r v) (D v) (hD v hv.2).1 (hD v hv.2).2)

end PAM4D
