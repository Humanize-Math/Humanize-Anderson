import PAM4D.WilsonMovingSourceMeasurable
import PAM4D.WilsonSectorCovarianceRegularity

/-!
# Measurable moving endpoint source norms for independent sector rays
-/

open Function Filter MeasureTheory Finset Polynomial Set
open scoped BigOperators Classical ContinuousMap Polynomial Topology ENNReal

noncomputable section
namespace PAM4D

variable {Ω V : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype V]
  {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local notation "Z" => (V × Bool → T)

set_option maxHeartbeats 850000 in
theorem wilsonSectorLogEndpointSource_indicator_measurable (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    {B : ℝ} (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(T, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
    (hAM : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P)
    (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re)
    {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    (M n : V → ℕ) (hn : ∀ i, n i ≤ M i) {ε ρ γ a₀ δ t : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (ha₀ : 0 < a₀) (hδ : 0 < δ) (ht : t ≤ wilsonSectorFullEnd ε ρ γ a₀) (root : V) :
    let D := wilsonSectorLogEndpointSource (P := P) u m hu huRe hε hδ ρ γ a₀ G Q M n A
    Measurable ((Ioo 0 t ×ˢ (univ : Set Z)).indicator (uncurry D)) := by
  intro D
  let r := wilsonLogRadius ε
  let Φ := wilsonSectorHeatTime ε ρ γ a₀
  let j (v : ℝ) := wilsonSectorJacobian ρ γ a₀ (Φ v)
  let b := δ * ε ^ 2 / 2
  have hb : 0 < b := by dsimp [b]; positivity
  let a (v : ℝ) := δ * r v ^ 2 - b
  have hrM : Measurable r := measurable_const.mul Real.measurable_exp
  have ha : Measurable a := (measurable_const.mul (hrM.pow_const 2)).sub_const b
  let U : Set (ℝ × Z) := Ioo 0 t ×ˢ (Set.univ : Set Z)
  let S : Set (ℝ × Z) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  let D₀ (q : ℝ × Z) := j q.1 • S.indicator
    (wilsonSectorStochasticEndpointTangent (P := P) u m hu huRe G Q M n hb A) (Φ q.1,q.2)
  have hD₀ : Measurable D₀ :=
    by
      obtain ⟨_,hC,_⟩ := wilsonSectorStochasticEndpointPath_regular u m hu huRe hG hQ M n hn hb A hAM hMom
      have hS : MeasurableSet S := measurableSet_Ioi.prod MeasurableSet.univ
      have hE : Measurable (S.indicator (wilsonSectorStochasticEndpointTangent (P := P) u m hu huRe G Q M n hb A)) := by
        have hP : Measurable (S.piecewise
            (wilsonSectorStochasticEndpointTangent (P := P) u m hu huRe G Q M n hb A) (0 : ℝ × Z → ℂ)) :=
          hC.measurable_piecewise continuousOn_const hS
        simpa only [piecewise_eq_indicator] using hP
      have hΦ : Measurable (fun q : ℝ × Z ↦ Φ q.1) :=
        (wilsonSectorHeatTime_measurable ε ρ γ a₀).comp measurable_fst
      exact ((wilsonSectorJacobian_measurable ρ γ a₀).comp hΦ).smul (hE.comp (hΦ.prodMk measurable_snd))
  let F (q : ℝ × Z) := wilsonExteriorHeatTransport (a q.1) (fun z ↦ D₀ (q.1,z)) q.2
  have hF : Measurable F := wilsonExteriorHeatTransport_measurable_family ha hD₀
  have hSame : U.indicator (uncurry D) = U.indicator F := by
    funext q
    by_cases hq : q ∈ U
    · rw [indicator_of_mem hq, indicator_of_mem hq]
      have hv : q.1 ∈ Ioo 0 t := hq.1
      have hΦ : 0 < Φ q.1 := wilsonSectorHeatTime_pos hε hγ ha₀ (hv.2.trans_le ht)
      have hrv : ε ≤ r q.1 := by
        change ε ≤ ε * Real.exp q.1
        exact le_mul_of_one_le_right hε.le (Real.one_le_exp_iff.mpr hv.1.le)
      have ha' : 0 < a q.1 := by
        have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hrv 2) hδ.le
        dsimp only [a, b]
        linarith only [h, show 0 < δ * ε ^ 2 by positivity]
      have hAdd : a q.1 + b = δ * r q.1 ^ 2 := sub_add_cancel _ _
      let Θ (w : Z) := wilsonSectorStochasticEndpointTangent (P := P) u m hu huRe G Q M n hb A (Φ q.1,w)
      have hD₀_eq : (fun z ↦ D₀ (q.1,z)) = fun z ↦ (j q.1 : ℂ) * Θ z := by
        funext z
        have hz : (Φ q.1, z) ∈ S := ⟨hΦ, Set.mem_univ _⟩
        change j q.1 • S.indicator _ (Φ q.1,z) = _
        rw [indicator_of_mem hz, Complex.real_smul]
      change D q.1 q.2 = wilsonExteriorHeatTransport (a q.1) (fun z ↦ D₀ (q.1,z)) q.2
      rw [hD₀_eq, wilsonExteriorHeatTransport_const_mul]
      have hT := wilsonSectorStochasticEndpointTangent_heatTransport u m hu huRe ha' hb hG hQ M n hn A hAM hMom hΦ q.2
      change wilsonExteriorHeatTransport (a q.1) Θ q.2 = _ at hT
      rw [hT]
      change (j q.1 : ℂ) * wilsonSectorStochasticEndpointTangent (P := P) u m hu huRe G Q M n
        (mul_pos hδ (pow_pos (wilsonLogRadius_pos hε q.1) 2)) A (Φ q.1,q.2) = _
      congr 2
      exact hAdd.symm
    · rw [indicator_of_not_mem hq, indicator_of_not_mem hq]
  exact hSame.symm ▸ hF.indicator (measurableSet_Ioo.prod MeasurableSet.univ)

set_option maxHeartbeats 850000 in
theorem wilsonSectorLogEndpointSource_scaledNorm_indicator_measurable (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    {B : ℝ} (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(T, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
    (hAM : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P)
    (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re)
    {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    (M n : V → ℕ) (hn : ∀ i, n i ≤ M i) {ε ρ γ a₀ δ t : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (ha₀ : 0 < a₀) (hδ : 0 < δ) (ht : t < wilsonSectorFullEnd ε ρ γ a₀) (root : V) (k p : ℕ) :
    let r := wilsonLogRadius ε
    let D := wilsonSectorLogEndpointSource (P := P) u m hu huRe hε hδ ρ γ a₀ G Q M n A
    Measurable ((Ioo 0 t).indicator (fun v ↦ aritySpatialScale (r v) k * endpointAnchoredNorm (r v) p (D v))) := by
  intro r D
  let U : Set (ℝ × Z) := Ioo 0 t ×ˢ (Set.univ : Set Z)
  let Dcut := U.indicator (uncurry D)
  have hDM : Measurable Dcut := wilsonSectorLogEndpointSource_indicator_measurable hL W hφ hcφ hφM hB ξ hξ hVersion A hA
    hAM hMom u m hu huRe hG hQ M n hn hε hγ ha₀ hδ ht.le root
  have hD (v : ℝ) (hv : v ∈ Ioo 0 t) (z : Z) : Dcut (v,z) = D v z :=
    indicator_of_mem (show (v,z) ∈ U from ⟨hv, Set.mem_univ _⟩) _
  have hD₀ (v : ℝ) (hv : v ∉ Ioo 0 t) (z : Z) : Dcut (v,z) = 0 :=
    indicator_of_not_mem (show (v,z) ∉ U from fun h ↦ hv h.1) _
  have hS (v : ℝ) (a : T) (z : Z) : Dcut (v,fun j ↦ a + z j) = Dcut (v,z) := by
    by_cases hv : v ∈ Ioo 0 t
    · rw [hD v hv, hD v hv]
      let b := δ*r v^2
      have hb : 0 < b := mul_pos hδ (sq_pos_of_pos (wilsonLogRadius_pos hε v))
      let s := wilsonSectorHeatTime ε ρ γ a₀ v
      have hs : 0 < s := wilsonSectorHeatTime_pos hε hγ ha₀ (hv.2.trans ht)
      exact congrArg (wilsonSectorJacobian ρ γ a₀ s • ·)
        (wilsonSectorStochasticEndpointTangent_stationary hL W hφ hcφ hφM hB ξ hξ hVersion A hA
          hAM hMom u m hu huRe hb hs hG hQ M n hn root a z)
    · rw [hD₀ v hv, hD₀ v hv]
  have hrM : Measurable r := measurable_const.mul Real.measurable_exp
  let f (v : ℝ) := aritySpatialScale (r v) k * endpointAnchoredNorm (r v) p (fun z ↦ Dcut (v,z))
  have hf : Measurable f := (wilsonSpatialScale_measurable_family k hrM).mul
    (endpointAnchoredNorm_measurable_family (root,false) p hrM hDM hS)
  have hEq : (Ioo 0 t).indicator (fun v ↦ aritySpatialScale (r v) k * endpointAnchoredNorm (r v) p (D v)) =
      (Ioo 0 t).indicator f := by
    funext v
    by_cases hv : v ∈ Ioo 0 t
    · rw [indicator_of_mem hv, indicator_of_mem hv]
      change _ = aritySpatialScale (r v) k * endpointAnchoredNorm (r v) p (fun z ↦ Dcut (v,z))
      rw [funext (hD v hv)]
    · rw [indicator_of_not_mem hv, indicator_of_not_mem hv]
  exact hEq.symm ▸ hf.indicator measurableSet_Ioo

end PAM4D
