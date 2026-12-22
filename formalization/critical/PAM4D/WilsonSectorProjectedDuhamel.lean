import PAM4D.WilsonDuhamelReindex
import PAM4D.WilsonProjectedDuhamel
import PAM4D.WilsonSectorParity

/-!
# Actual mixed-sector low-channel Duhamel after diagonal projection
-/

open Function MeasureTheory Polynomial Set
open scoped Classical ContinuousMap Polynomial Topology ENNReal

noncomputable section
namespace PAM4D

variable {Ω : Type} {V : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype V]
  {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

set_option maxHeartbeats 950000 in
theorem wilsonSectorLogEndpointDensity_weighted_duhamel_low {p : ℕ} (hp : 2 ≤ p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {V : Type} [Fintype V] {L : ℝ} [Fact (0 < L)] {k : ℕ}, 1 ≤ k → k < 3 →
      ∀ (e : Fin ((2 * k - 1) + 1) ≃ V × Bool) (hL : 1 ≤ L)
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
      let F := wilsonSectorLogEndpointDensity (Ω := Ω) (V := V) (L := L) (P := P) u m hu huRe hm hε hδ ρ γ a₀ G Q M n A
      let D := wilsonSectorLogEndpointSource (Ω := Ω) (V := V) (L := L) (P := P) u m hu huRe hε hδ ρ γ a₀ G Q M n A
      let g (v : ℝ) := wilsonRelativeZeroMass (δ * r v ^ 2) (wilsonEndpointRelativeProfile e (F v))
      let d (v : ℝ) := wilsonRelativeZeroMass (δ * r v ^ 2) (wilsonEndpointRelativeProfile e (D v))
      aritySpatialScale (r t) k * endpointAnchoredNorm (r t) p (wilsonRelativeLift (g t)) ≤
        ENNReal.ofReal (C * wilsonChannelKernel p k t) *
          (aritySpatialScale ε k * endpointAnchoredNorm ε p (wilsonRelativeLift (g 0))) +
        ∫⁻ v in Ioo 0 t, ENNReal.ofReal (C * wilsonChannelKernel p k (t - v)) *
          (aritySpatialScale (r v) k * endpointAnchoredNorm (r v) p (wilsonRelativeLift (d v))) := by
  obtain ⟨C, hC, hBound⟩ := wilsonChannel_duhamel hp hδ
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ V _ L _ k hk _ e hL W φ hφ hcφ B hφM hB ξ hξ hVersion A hA hAM hMom u m hu huRe hm G Q hG hQ M n hn
    ε ρ γ a₀ t hε hρ hγ ha₀ hερ ht₀ ht root r F D g d
  let θ (v : ℝ) := δ * r v ^ 2
  have hθ (v : ℝ) : 0 < θ v := mul_pos hδ (pow_pos (wilsonLogRadius_pos hε v) 2)
  let a (v : ℝ) := δ * (r t ^ 2 - r v ^ 2)
  let Z := V × Bool → PAMTorus L
  have hF (v : ℝ) (hv : v ∈ Icc 0 t) : Continuous (F v) ∧ (∀ b z, F v (fun j ↦ b + z j) = F v z) ∧
      (∀ z, F v (-z) = F v z) := by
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
        u m hu huRe hb s hG hQ M n root,
      wilsonSectorCutoffWhiteEndpointCumulant_even hL W hφ hcφ hφM hB ξ hξ hVersion A hA
        u m hu huRe hb s hG hQ M n root⟩
  have hD (v : ℝ) (hv : v < t) : Continuous (D v) ∧ (∀ b z, D v (fun j ↦ b + z j) = D v z) ∧
      (∀ z, D v (-z) = D v z) := by
    let b := δ*r v^2
    have hb : 0 < b := mul_pos hδ (sq_pos_of_pos (wilsonLogRadius_pos hε v))
    let s := wilsonSectorHeatTime ε ρ γ a₀ v
    have hs : 0 < s := wilsonSectorHeatTime_pos hε hγ ha₀ (hv.trans ht)
    obtain ⟨_,hC,_⟩ := wilsonSectorStochasticEndpointPath_regular u m hu huRe hG hQ M n hn hb A hAM hMom
    have hDC : Continuous (fun z : Z ↦ wilsonSectorStochasticEndpointTangent (P := P)
        u m hu huRe G Q M n hb A (s,z)) :=
      continuous_iff_continuousOn_univ.mpr (hC.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun z _ ↦ ⟨hs,Set.mem_univ z⟩))
    have hS := wilsonSectorStochasticEndpointTangent_stationary_even hL W hφ hcφ hφM hB ξ hξ hVersion A hA
      hAM hMom u m hu huRe hG hQ M n hn hb hs root
    exact ⟨continuous_const.smul hDC,
      fun y z ↦ congrArg (wilsonSectorJacobian ρ γ a₀ s • ·) (hS.1 y z),
      fun z ↦ congrArg (wilsonSectorJacobian ρ γ a₀ s • ·) (hS.2 z)⟩
  have hF0 := hF 0 ⟨le_rfl,ht₀.le⟩
  have hFt := hF t ⟨ht₀.le,le_rfl⟩
  let Y₀ (v : ℝ) := wilsonExteriorHeatTransport (a v) (D v)
  have hYM₀ : Measurable ((Ioo 0 t ×ˢ (univ : Set Z)).indicator (uncurry Y₀)) :=
    wilsonSectorLogEndpointTransportedSource_measurable u m hu huRe hG hQ M n hn A hAM hMom hε hγ ha₀ hδ ht
  have hYB₀ : ∃ K : ℝ, 0 ≤ K ∧ ∀ v ∈ Ioo 0 t, ∀ z, ‖Y₀ v z‖ ≤ K :=
    wilsonSectorLogEndpointTransportedSource_bounded u m hu huRe hG hQ M n hn A hAM hMom hε hρ hγ ha₀ hδ ht
  have hEq₀ (z : Z) : F t z = wilsonExteriorHeatTransport (a 0) (F 0) z + ∫ v in Ioo 0 t, Y₀ v z :=
    wilsonSectorLogEndpointDensity_duhamel u m hu huRe hm hG hQ M n hn A hAM hMom hε hρ hγ ha₀ hδ hερ ht₀ ht z
  obtain ⟨hYM, hYB, hEq⟩ := wilsonRelativeDuhamel_reindex e t a (F 0) (F t) D hF0.2.1 hFt.2.1
    (fun v hv ↦ (hD v hv.2).2.1) hYM₀ hYB₀ hEq₀
  let f₀ := wilsonEndpointRelativeProfile e (F 0)
  let f₁ := wilsonEndpointRelativeProfile e (F t)
  let f (v : ℝ) := wilsonEndpointRelativeProfile e (D v)
  have hf₀ : Continuous f₀ := wilsonEndpointRelativeProfile_continuous e hF0.1
  have hf (v : ℝ) (hv : v ∈ Ioo 0 t) : Continuous (f v) :=
    wilsonEndpointRelativeProfile_continuous e (hD v hv.2).1
  obtain ⟨hPgM, hPgD⟩ := wilsonProjectedExterior_duhamel hε hδ ht₀ f₀ f₁ f hf₀ hf hYM hYB hEq
  have hg₀ : Continuous (g 0) := wilsonRelativeZeroMass_continuous (hθ 0) hf₀
  have hd (v : ℝ) (hv : v ∈ Ioo 0 t) : Continuous (d v) :=
    wilsonRelativeZeroMass_continuous (hθ v) (hf v hv)
  have hg₀E : ∀ z, g 0 (-z) = g 0 z :=
    wilsonRelativeZeroMass_even _ (wilsonEndpointRelativeProfile_even e hF0.2.2)
  have hdE (v : ℝ) (hv : v ∈ Ioo 0 t) : ∀ z, d v (-z) = d v z :=
    wilsonRelativeZeroMass_even _ (wilsonEndpointRelativeProfile_even e (hD v hv.2).2.2)
  have hg₀M : (∫ z, g 0 z) = 0 := wilsonRelativeZeroMass_integral (hθ 0)
    (hf₀.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hdMass (v : ℝ) (hv : v ∈ Ioo 0 t) : (∫ z, d v z) = 0 := wilsonRelativeZeroMass_integral (hθ v)
    ((hf v hv).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hTime : δ * (wilsonLogRadius ε t ^ 2 - wilsonLogRadius ε 0 ^ 2) =
      δ * (wilsonLogRadius ε t ^ 2 - ε ^ 2) := by simp [wilsonLogRadius]
  exact hBound hk hε ht₀ (g 0) d (wilsonRelativeLift (g t)) hg₀.measurable hg₀ (fun _ ↦ hg₀E) (fun _ ↦ hg₀M)
    (fun v hv ↦ ⟨(hd v hv).measurable, hd v hv, fun _ ↦ hdE v hv, fun _ ↦ hdMass v hv⟩) hPgM
    (by simpa only [hTime] using hPgD)

end PAM4D
