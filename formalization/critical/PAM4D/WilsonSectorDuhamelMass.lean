import PAM4D.WilsonDuhamelMass
import PAM4D.WilsonSectorCovarianceDuhamel

/-!
# Relative mass evolution of the mixed-sector Wilson trajectory
-/

open Function MeasureTheory Polynomial Set
open scoped BigOperators Classical ContinuousMap Polynomial Topology ENNReal
noncomputable section
namespace PAM4D
variable {L : ℝ} [Fact (0 < L)] {n : ℕ}
local notation "T" => PAMTorus L
local notation "R" => (Fin n → T)
variable {Ω : Type} {V : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype V]
local notation "WZ" => (V × Bool → PAMTorus L)

set_option maxHeartbeats 850000 in
theorem wilsonSectorLogEndpointDensity_relativeMass_duhamel (hL : 1 ≤ L) (e : Fin (n + 1) ≃ V × Bool)
    (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    {B : ℝ} (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(T, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
    (hAM : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P)
    (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re) (hm : ∀ i, 0 < (m i*u i).re)
    {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    (M d : V → ℕ) (hd : ∀ i, d i ≤ M i) {ε ρ γ a₀ δ t : ℝ}
    (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 < γ) (ha₀ : 0 < a₀) (hδ : 0 < δ) (hερ : ε ≤ ρ)
    (ht₀ : 0 < t) (ht : t < wilsonSectorFullEnd ε ρ γ a₀) (root : V) :
    let F := wilsonSectorLogEndpointDensity (Ω := Ω) (V := V) (L := L) (P := P) u m hu huRe hm hε hδ ρ γ a₀ G Q M d A
    let D := wilsonSectorLogEndpointSource (Ω := Ω) (V := V) (L := L) (P := P) u m hu huRe hε hδ ρ γ a₀ G Q M d A
    let b (v : ℝ) := ∫ z : R, wilsonEndpointRelativeProfile e (F v) z
    let f (v : ℝ) := ∫ z : R, wilsonEndpointRelativeProfile e (D v) z
    b t = b 0 + ∫ v in Ioo 0 t, f v := by
  intro F D b f
  let r := wilsonLogRadius ε
  let a (v : ℝ) := δ * (r t ^ 2 - r v ^ 2)
  have hr (v : ℝ) : 0 < r v := wilsonLogRadius_pos hε v
  have ha (v : ℝ) (hv : v < t) : 0 < a v := mul_pos hδ (sub_pos.mpr
    (pow_lt_pow_left₀ (wilsonLogRadius_strictMono hε hv) (hr v).le (by decide : 2 ≠ 0)))
  have hF (v : ℝ) (hv : v ∈ Icc 0 t) : Continuous (F v) ∧ (∀ b z, F v (fun j ↦ b + z j) = F v z) := by
    have hv' : v < wilsonSectorFullEnd ε ρ γ a₀ := hv.2.trans_lt ht
    let b := δ*r v^2
    have hb : 0 < b := mul_pos hδ (sq_pos_of_pos (wilsonLogRadius_pos hε v))
    let s := wilsonSectorHeatTime ε ρ γ a₀ v
    have hEq : F v = wilsonSectorCutoffWhiteEndpointCumulant (P := P) u m hu huRe hb s G Q M d A := by
      funext z
      rw [← wilsonSectorStochasticEndpointPath_eq_white]
      unfold F wilsonSectorLogEndpointDensity wilsonEndpointCumulantOnGreen wilsonSectorStochasticEndpointPath
        wilsonSectorSampleEndpointPath wilsonSmoothedVertexEndpoint uvAngledTestedVertexPath
      simp only [wilsonSectorClosedGreen,if_pos hv',b,r,s]
    rw [hEq]
    exact ⟨wilsonSectorCutoffWhiteEndpointCumulant_continuous hL W hφ hcφ hφM hB ξ hξ hVersion A hA
      u m hu huRe hb s hG hQ M d root,
      wilsonSectorCutoffWhiteEndpointCumulant_stationary hL W hφ hcφ hφM hB ξ hξ hVersion A hA
        u m hu huRe hb s hG hQ M d root⟩
  have hD (v : ℝ) (hv : v < t) : Continuous (D v) ∧ (∀ b z, D v (fun j ↦ b + z j) = D v z) := by
    let b := δ*r v^2
    have hb : 0 < b := mul_pos hδ (sq_pos_of_pos (wilsonLogRadius_pos hε v))
    let s := wilsonSectorHeatTime ε ρ γ a₀ v
    have hs : 0 < s := wilsonSectorHeatTime_pos hε hγ ha₀ (hv.trans ht)
    obtain ⟨_,hC,_⟩ := wilsonSectorStochasticEndpointPath_regular u m hu huRe hG hQ M d hd hb A hAM hMom
    have hDC : Continuous (fun z : WZ ↦ wilsonSectorStochasticEndpointTangent (P := P)
        u m hu huRe G Q M d hb A (s,z)) :=
      continuous_iff_continuousOn_univ.mpr (hC.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun z _ ↦ ⟨hs,Set.mem_univ z⟩))
    refine ⟨continuous_const.smul hDC,fun y z ↦ ?_⟩
    exact congrArg (wilsonSectorJacobian ρ γ a₀ s • ·)
      (wilsonSectorStochasticEndpointTangent_stationary hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom
        u m hu huRe hb hs hG hQ M d hd root y z)
  have hF0 := hF 0 ⟨le_rfl,ht₀.le⟩
  have hFt := hF t ⟨ht₀.le,le_rfl⟩
  let Y₀ (v : ℝ) := wilsonExteriorHeatTransport (a v) (D v)
  have hYM₀ : Measurable ((Ioo 0 t ×ˢ (univ : Set WZ)).indicator (uncurry Y₀)) :=
    wilsonSectorLogEndpointTransportedSource_measurable u m hu huRe hG hQ M d hd A hAM hMom hε hγ ha₀ hδ ht
  have hYB₀ : ∃ K : ℝ, 0 ≤ K ∧ ∀ v ∈ Ioo 0 t, ∀ z, ‖Y₀ v z‖ ≤ K :=
    wilsonSectorLogEndpointTransportedSource_bounded u m hu huRe hG hQ M d hd A hAM hMom hε hρ hγ ha₀ hδ ht
  have hEq₀ (z : WZ) : F t z = wilsonExteriorHeatTransport (a 0) (F 0) z + ∫ v in Ioo 0 t, Y₀ v z :=
    wilsonSectorLogEndpointDensity_duhamel u m hu huRe hm hG hQ M d hd A hAM hMom hε hρ hγ ha₀ hδ hερ ht₀ ht z
  obtain ⟨hYM, hYB, hEq⟩ := wilsonRelativeDuhamel_reindex e t a (F 0) (F t) D hF0.2 hFt.2
    (fun v hv ↦ (hD v hv.2).2) hYM₀ hYB₀ hEq₀
  exact wilsonRelativeDuhamel_mass t a (ha 0 ht₀) (fun v hv ↦ ha v hv.2)
    (wilsonEndpointRelativeProfile e (F 0)) (wilsonEndpointRelativeProfile e (F t))
    (fun v ↦ wilsonEndpointRelativeProfile e (D v)) (wilsonEndpointRelativeProfile_continuous e hF0.1)
    (fun v hv ↦ wilsonEndpointRelativeProfile_continuous e (hD v hv.2).1) hYM hYB hEq


end PAM4D
