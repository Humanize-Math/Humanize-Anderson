import PAM4D.WilsonAnchoredMeanLimit
import PAM4D.WilsonSectorDuhamelMass

/-!
# Identify the mixed-sector anchored mean and prove its normalized terminal limit
-/

open Filter Function MeasureTheory Polynomial Set
open scoped BigOperators Classical ContinuousMap Polynomial Topology ENNReal

noncomputable section
namespace PAM4D

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

set_option maxHeartbeats 850000 in
theorem wilsonSectorLogEndpointDensity_one_relativeMass_eq_operatorMean (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    {B : ℝ} (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(T, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
    (hAM : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P)
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : ℂ) (hm : 0 < (m*u).re) {G Q : ℂ[X]}
    (hG : VanishesBelow 1 G) (hQ : VanishesBelow 2 Q) (M n : ℕ) (hn : n ≤ M)
    {ε ρ γ a₀ δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {v : ℝ} (hv : v < wilsonSectorFullEnd ε ρ γ a₀) :
    let F := wilsonSectorLogEndpointDensity (P := P) (fun _ : Fin 1 ↦ u) (fun _ ↦ m) (fun _ ↦ hu) (fun _ ↦ huRe)
      (fun _ ↦ hm) hε hδ ρ γ a₀ (fun _ ↦ G) (fun _ ↦ Q) (fun _ ↦ M) (fun _ ↦ n) A v
    (L ^ 4 : ℝ) • (∫ z : Fin 1 → T, wilsonEndpointRelativeProfile wilsonMeanEndpointOrder F z) =
      wilsonExpectedOperatorMean (P := P) A G Q M n
        (angledConvolutionPath4 L hu huRe m (wilsonSectorHeatTime ε ρ γ a₀ v)) := by
  intro F
  let Z := T × T
  let θ := δ * wilsonLogRadius ε v ^ 2
  have hθ : 0 < θ := mul_pos hδ (pow_pos (wilsonLogRadius_pos hε v) 2)
  let Φ := wilsonSectorHeatTime ε ρ γ a₀ v
  let X (z : Z) (ω : Ω) := wilsonSmoothedVertexEndpoint hu huRe m G Q M n hθ Φ (A ω) z.1 z.2
  let E (z : Z) : Fin 1 × Bool → T := fun i ↦ if i.2 then z.2 else z.1
  have hE : Continuous E := by
    apply continuous_pi
    intro i
    cases h : i.2 <;> simp only [E, h, Bool.false_eq_true, if_false, if_true]
    · exact continuous_fst
    · exact continuous_snd
  have hEq : F = wilsonSectorCutoffWhiteEndpointCumulant (P := P) (fun _ : Fin 1 ↦ u) (fun _ ↦ m)
      (fun _ ↦ hu) (fun _ ↦ huRe) hθ Φ (fun _ ↦ G) (fun _ ↦ Q) (fun _ ↦ M) (fun _ ↦ n) A := by
    funext z
    rw [← wilsonSectorStochasticEndpointPath_eq_white]
    unfold F wilsonSectorLogEndpointDensity wilsonEndpointCumulantOnGreen wilsonSectorStochasticEndpointPath
      wilsonSectorSampleEndpointPath wilsonSmoothedVertexEndpoint uvAngledTestedVertexPath
    simp only [wilsonSectorClosedGreen,if_pos hv,θ,Φ]
  have hC : Continuous F := by
    rw [hEq]
    exact wilsonSectorCutoffWhiteEndpointCumulant_continuous hL W hφ hcφ hφM hB ξ hξ hVersion A hA
      (fun _ ↦ u) (fun _ ↦ m) (fun _ ↦ hu) (fun _ ↦ huRe) hθ Φ
      (fun _ ↦ hG) (fun _ ↦ hQ) (fun _ ↦ M) (fun _ ↦ n) 0
  have hS (a : T) (z : Fin 1 × Bool → T) : F (fun j ↦ a+z j) = F z := by
    rw [hEq]
    exact wilsonSectorCutoffWhiteEndpointCumulant_stationary hL W hφ hcφ hφM hB ξ hξ hVersion A hA
      (fun _ ↦ u) (fun _ ↦ m) (fun _ ↦ hu) (fun _ ↦ huRe) hθ Φ
      (fun _ ↦ hG) (fun _ ↦ hQ) (fun _ ↦ M) (fun _ ↦ n) 0 a z
  have hS' (a x y : T) : F (E (a+x,a+y)) = F (E (x,y)) := by
    have hEq : E (a+x,a+y) = fun j ↦ a + E (x,y) j := by
      funext j
      cases h : j.2 <;> simp [E,h]
    exact (congrArg F hEq).trans (hS a (E (x,y)))
  have hMean (z : Z) : F (E z) = ∫ ω, X z ω ∂P := by
    unfold F wilsonSectorLogEndpointDensity wilsonEndpointCumulantOnGreen
    simp only [wilsonSectorClosedGreen, if_pos hv]
    change uvOrderedCumulant P (fun _ : Fin 1 ↦ X z) = _
    exact uvOrderedCumulant_fin_one _
  have hAnc (z : Fin 1 → T) : wilsonEndpointRelativeProfile wilsonMeanEndpointOrder F z = F (E (0,z 0)) := by
    change F ((Fin.cons (α := fun _ : Fin 2 ↦ T) 0 z) ∘ wilsonMeanEndpointOrder.symm) = _
    congr 1
    funext j
    rcases j with ⟨j,b⟩
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    cases b <;> rfl
  have hRel : (∫ z : Fin 1 → T, wilsonEndpointRelativeProfile wilsonMeanEndpointOrder F z) = ∫ y : T, F (E (0,y)) := by
    simp_rw [hAnc]
    let e := MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ T)
    have he : MeasurePreserving e volume volume := measurePreserving_piUnique (fun _ : Fin 1 ↦ (volume : Measure T))
    exact he.integral_comp' (fun y ↦ F (E (0,y)))
  have hFub : Integrable (uncurry X) ((volume : Measure Z).prod P) := by
    obtain ⟨hM,C,hC,d,hB⟩ := wilsonSmoothedVertexEndpoint_measurable_envelope hu huRe m G Q hn hθ Φ A hAM
    have hI : Integrable (fun q : Z × Ω ↦ C * (1 + ‖A q.2‖) ^ d) ((volume : Measure Z).prod P) :=
      by simpa only [one_mul] using (integrable_const (μ := (volume : Measure Z)) (1 : ℝ)).mul_prod ((hMom d).const_mul C)
    exact hI.mono' hM.aestronglyMeasurable (.of_forall fun q ↦ hB q.1 q.2)
  have hVol : (∫ z : Z, F (E z) ∂(volume.prod volume)) = (L ^ 4 : ℝ) • ∫ y : T, F (E (0,y)) :=
    wilsonStationaryMean_anchor_integral (hC.comp hE) hS'
  rw [hRel, ← hVol]
  change (∫ z : Z, F (E z) ∂(volume.prod volume)) = _
  simp_rw [hMean]
  have hFub' : Integrable (uncurry X) (((volume : Measure T).prod volume).prod P) := hFub
  exact (integral_integral_swap hFub').trans (integral_congr_ae (.of_forall fun ω ↦
    wilsonSmoothedVertexEndpoint_prod_integral_zero hu huRe m G Q M n hθ Φ (A ω)))

set_option maxHeartbeats 850000 in
theorem wilsonSectorNormalizedAnchoredMean_tendsto_terminal_zero (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    {B : ℝ} (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(T, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
    (hAM : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P)
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : ℂ) (hm : 0 < (m * u).re)
    (N n : ℕ) (hn : n ≤ N) (hn₀ : 0 < n) (g : ℝ) {ε ρ γ a₀ δ : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (ha₀ : 0 < a₀) (hδ : 0 < δ) :
    let K₀ := angledConvolutionResolvent4 L hu huRe m hm
    let Q := stochasticNormalizedBarePolynomial A hAM hMom (0 : T) N K₀ g
    VanishesBelow 2 Q →
    let F := wilsonSectorLogEndpointDensity (P := P) (fun _ : Fin 1 ↦ u) (fun _ ↦ m) (fun _ ↦ hu) (fun _ ↦ huRe)
      (fun _ ↦ hm) hε hδ ρ γ a₀ (fun _ ↦ monomial 1 (g : ℂ)) (fun _ ↦ Q) (fun _ ↦ N) (fun _ ↦ n) A
    Tendsto (fun t ↦ ∫ z : Fin 1 → T, wilsonEndpointRelativeProfile wilsonMeanEndpointOrder (F t) z)
      (𝓝[<] wilsonSectorFullEnd ε ρ γ a₀) (𝓝 0) := by
  intro K₀ Q hQ F
  let g₀ := monomial 1 (g : ℂ)
  have hg₀ : VanishesBelow 1 g₀ := fun j hj ↦ coeff_monomial_of_ne _ (Nat.ne_of_gt hj)
  have hTerm := wilsonExpectedOperatorMean_tendsto A hAM hMom g₀ Q N n hn
    nhdsWithin_le_nhds (angledConvolutionPath4_wilsonSector_terminal L hu huRe m hm ε ρ γ hγ ha₀)
  have hZero : wilsonExpectedOperatorMean (P := P) A g₀ Q N n K₀ = 0 :=
    torusTerminalVertex_integrated_mean_zero W hφM hB ξ hξ hVersion A hA hAM hMom (angledResolventHeat4 L u m)
      (angledResolventHeat4_measurable hu huRe) (angledResolventHeat4_integrable L hu huRe m hm) N n g hn hn₀
  rw [hZero] at hTerm
  have h' := (tendsto_const_nhds (x := (L ^ 4 : ℝ)⁻¹)).smul hTerm
  simp only [smul_zero] at h'
  apply h'.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t < wilsonSectorFullEnd ε ρ γ a₀ := ht
  have h := wilsonSectorLogEndpointDensity_one_relativeMass_eq_operatorMean hL W hφ hcφ hφM hB ξ hξ hVersion
    A hA hAM hMom hu huRe m hm hg₀ hQ N n hn hε hδ ht'
  change (L ^ 4 : ℝ)⁻¹ • wilsonExpectedOperatorMean (P := P) A g₀ Q N n
    (angledConvolutionPath4 L hu huRe m (wilsonSectorHeatTime ε ρ γ a₀ t)) = _
  rw [← h, smul_smul, inv_mul_cancel₀ (by positivity : (L ^ 4 : ℝ) ≠ 0), one_smul]

end PAM4D
