import PAM4D.WilsonSectorDuhamel
import PAM4D.WilsonSectorDensityContinuity
import PAM4D.WilsonSectorCutoffStationarity

/-!
# Stationarity and compact-time source bounds for mixed-sector covariance
-/

open Function Filter MeasureTheory Finset Polynomial Set
open scoped BigOperators Classical ContinuousMap Polynomial Topology

noncomputable section
namespace PAM4D

variable {Ω V : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype V]
  {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local notation "Z" => (V × Bool → T)

theorem wilsonSectorStochasticEndpointPath_eq_white
    (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re)
    {b : ℝ} (hb : 0 < b) (G Q : V → ℂ[X]) (M n : V → ℕ) (A : Ω → C(T,ℂ)) (s : ℝ) (z : Z) :
    wilsonSectorStochasticEndpointPath (P := P) u m hu huRe G Q M n hb A (s,z) =
      wilsonSectorCutoffWhiteEndpointCumulant (P := P) u m hu huRe hb s G Q M n A z := by
  unfold wilsonSectorStochasticEndpointPath wilsonSectorSampleEndpointPath wilsonSectorCutoffWhiteEndpointCumulant
  simp_rw [wilsonSmoothedVertexEndpoint_eq_arity]

theorem wilsonSectorStochasticEndpointPath_stationary (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ) {B : ℝ}
    (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (uncurry ξ))
    (hVer : ∀ x, ξ x =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB x))
    (A : Ω → C(T,ℂ)) (hA : ∀ᵐ ω ∂P, ∀ x, A ω x = (ξ x ω : ℂ))
    (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re)
    {b : ℝ} (hb : 0 < b) {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    (M n : V → ℕ) (root : V) (s : ℝ) (y : T) (z : Z) :
    wilsonSectorStochasticEndpointPath (P := P) u m hu huRe G Q M n hb A (s,fun j ↦ y + z j) =
      wilsonSectorStochasticEndpointPath (P := P) u m hu huRe G Q M n hb A (s,z) := by
  simp only [wilsonSectorStochasticEndpointPath_eq_white]
  exact wilsonSectorCutoffWhiteEndpointCumulant_stationary hL W hφ hcφ hφM hB ξ hξ hVer A hA
    u m hu huRe hb s hG hQ M n root y z

theorem wilsonSectorStochasticEndpointTangent_stationary (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ) {B : ℝ}
    (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (uncurry ξ))
    (hVer : ∀ x, ξ x =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB x))
    (A : Ω → C(T,ℂ)) (hA : ∀ᵐ ω ∂P, ∀ x, A ω x = (ξ x ω : ℂ)) (hAM : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1+‖A ω‖)^d) P)
    (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re)
    {b s : ℝ} (hb : 0 < b) (hs : 0 < s) {G Q : V → ℂ[X]}
    (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    (M n : V → ℕ) (hn : ∀ i, n i ≤ M i) (root : V) (y : T) (z : Z) :
    wilsonSectorStochasticEndpointTangent (P := P) u m hu huRe G Q M n hb A (s,fun j ↦ y + z j) =
      wilsonSectorStochasticEndpointTangent (P := P) u m hu huRe G Q M n hb A (s,z) := by
  obtain ⟨_,_,hd⟩ := wilsonSectorStochasticEndpointPath_regular u m hu huRe hG hQ M n hn hb A hAM hMom
  have hEq : (fun r ↦ wilsonSectorStochasticEndpointPath (P := P) u m hu huRe G Q M n hb A (r,fun j ↦ y+z j)) =
      fun r ↦ wilsonSectorStochasticEndpointPath (P := P) u m hu huRe G Q M n hb A (r,z) := funext
    (fun r ↦ wilsonSectorStochasticEndpointPath_stationary hL W hφ hcφ hφM hB ξ hξ hVer A hA
      u m hu huRe hb hG hQ M n root r y z)
  have h := hd s hs (fun j ↦ y+z j)
  rw [hEq] at h
  exact h.unique (hd s hs z)

set_option maxHeartbeats 850000 in
theorem wilsonSectorLogEndpointTransportedSource_bounded
    (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re)
    {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    (M n : V → ℕ) (hn : ∀ i, n i ≤ M i) (A : Ω → C(T,ℂ)) (hAM : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1+‖A ω‖)^d) P)
    {ε ρ γ a δ t : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 < γ) (ha : 0 < a) (hδ : 0 < δ)
    (ht : t < wilsonSectorFullEnd ε ρ γ a) :
    let r := wilsonLogRadius ε
    let D := wilsonSectorLogEndpointSource (P := P) u m hu huRe hε hδ ρ γ a G Q M n A
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v ∈ Ioo 0 t, ∀ x : Z,
      ‖wilsonExteriorHeatTransport (δ*(r t^2-r v^2)) (D v) x‖ ≤ B := by
  intro r D
  let θ (v : ℝ) := δ*r v^2
  have hθ (v : ℝ) : 0 < θ v := mul_pos hδ (sq_pos_of_pos (wilsonLogRadius_pos hε v))
  let Φ := wilsonSectorHeatTime ε ρ γ a
  let j (v : ℝ) := wilsonSectorJacobian ρ γ a (Φ v)
  let E := wilsonSectorStochasticEndpointTangent (P := P) u m hu huRe G Q M n (hθ t) A
  have hΦ : ContinuousOn Φ (Icc 0 t) := wilsonSectorHeatTime_continuousOn_compact hε hρ hγ ha ht
  have hΦpos (v : ℝ) (hv : v ∈ Icc 0 t) : 0 < Φ v :=
    wilsonSectorHeatTime_pos hε hγ ha (hv.2.trans_lt ht)
  obtain ⟨_,hC,_⟩ := wilsonSectorStochasticEndpointPath_regular u m hu huRe hG hQ M n hn (hθ t) A hAM hMom
  have hEC : ContinuousOn (fun p : ℝ × Z ↦ E (Φ p.1,p.2)) (Icc 0 t ×ˢ Set.univ) :=
    hC.comp ((hΦ.comp continuous_fst.continuousOn (fun p hp ↦ hp.1)).prodMk continuous_snd.continuousOn)
      (fun p hp ↦ ⟨hΦpos p.1 hp.1,Set.mem_univ _⟩)
  obtain ⟨K,hK⟩ := (isCompact_Icc.prod (isCompact_univ (X := Z))).exists_bound_of_continuousOn hEC
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hΦ
  let J := 2*max R 0 + γ⁻¹*Real.exp (a*max R 0/2)
  have hJ₀ : 0 ≤ J := by dsimp [J]; positivity
  have hJ (v : ℝ) (hv : v ∈ Icc 0 t) : ‖j v‖ ≤ J := by
    have hs := hΦpos v hv
    have hR' : Φ v ≤ max R 0 := (by simpa only [Real.norm_of_nonneg hs.le] using hR v hv : Φ v ≤ R).trans
      (le_max_left _ _)
    rw [show j v = wilsonSectorJacobian ρ γ a (Φ v) from rfl,wilsonSectorJacobian_eq ha]
    split
    · rw [Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left hR' (by norm_num)).trans (le_add_of_nonneg_right (by positivity))
    · rw [Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hR' ha.le) (by norm_num))) (inv_nonneg.mpr hγ.le)).trans
        (le_add_of_nonneg_left (by positivity))
  refine ⟨J*max K 0,by positivity,?_⟩
  intro v hv x
  let e := δ*(r t^2-r v^2)
  have he : 0 < e := mul_pos hδ (sub_pos.mpr (pow_lt_pow_left₀ (wilsonLogRadius_strictMono hε hv.2)
    (wilsonLogRadius_pos hε v).le (show 2 ≠ 0 by decide)))
  have hAdd : e + θ v = θ t := by dsimp [e,θ]; ring
  have hvI : v ∈ Icc 0 t := ⟨hv.1.le,hv.2.le⟩
  have hCut := hΦpos v hvI
  change ‖wilsonExteriorHeatTransport e (fun z ↦ (j v:ℂ) *
    wilsonSectorStochasticEndpointTangent (P := P) u m hu huRe G Q M n (hθ v) A (Φ v,z)) x‖ ≤ _
  rw [wilsonExteriorHeatTransport_const_mul,wilsonSectorStochasticEndpointTangent_heatTransport
    u m hu huRe he (hθ v) hG hQ M n hn A hAM hMom hCut x]
  have hEq : wilsonSectorStochasticEndpointTangent (P := P) u m hu huRe G Q M n
      (add_pos he (hθ v)) A (Φ v,x) = E (Φ v,x) := by unfold E; congr
  rw [hEq,norm_mul,Complex.norm_real]
  exact mul_le_mul (hJ v hvI) ((hK (v,x) ⟨hvI,Set.mem_univ _⟩).trans (le_max_left _ _))
    (norm_nonneg _) hJ₀

end PAM4D
