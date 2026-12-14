import PAM4D.WilsonDuhamelMass
import PAM4D.WilsonTerminalMeanLimit
import PAM4D.TaggedEndpointCovarianceMass
import PAM4D.StochasticBareMassPath

/-!
# Identify the actual anchored mean with the normalized constant-mode test
-/

open Filter Function MeasureTheory Polynomial Set
open scoped BigOperators Classical ContinuousMap Polynomial Topology ENNReal

noncomputable section
namespace PAM4D

def wilsonMeanEndpointOrder : Fin 2 ≃ Fin 1 × Bool where
  toFun := fun i ↦ Fin.cases (0,false) (fun _ ↦ (0,true)) i
  invFun := fun p ↦ if p.2 then 1 else 0
  left_inv := by
    intro i
    refine Fin.cases rfl (fun j ↦ ?_) i
    have h : j = 0 := Subsingleton.elim _ _
    subst j
    rfl
  right_inv := by
    rintro ⟨i, b⟩
    have h : i = 0 := Subsingleton.elim _ _
    subst i
    cases b <;> rfl

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

theorem wilsonStationaryMean_anchor_integral {F : T × T → ℂ} (hF : Continuous F)
    (hS : ∀ a x y, F (a+x,a+y) = F (x,y)) :
    (∫ p : T × T, F p ∂(volume.prod volume)) = (L ^ 4 : ℝ) • ∫ y : T, F (0,y) := by
  have hI : Integrable F (volume.prod volume) := hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_prod _ hI]
  have hSlice (x : T) : (∫ y : T, F (x,y)) = ∫ y : T, F (0,y) := by
    rw [← integral_add_left_eq_self (f := fun y : T ↦ F (x,y)) x]
    exact integral_congr_ae (.of_forall fun y ↦ by simpa only [add_zero] using hS x 0 y)
  simp_rw [hSlice]
  rw [integral_const, Measure.real, torusVolume4, ENNReal.toReal_ofReal (by positivity)]

set_option maxHeartbeats 850000 in
theorem wilsonLogEndpointDensity_one_relativeMass_eq_operatorMean (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    {B : ℝ} (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(T, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
    (hAM : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P)
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : ℂ) {G Q : ℂ[X]}
    (hG : VanishesBelow 1 G) (hQ : VanishesBelow 2 Q) (M n : ℕ) (hn : n ≤ M)
    {ε ρ γ δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (v : ℝ) :
    let F := wilsonLogEndpointDensity (P := P) hu huRe (fun _ ↦ m) (fun _ ↦ G) (fun _ ↦ Q) (fun _ ↦ M)
      (fun _ : Fin 1 ↦ n) (ρ := ρ) (γ := γ) hε hδ A v
    (L ^ 4 : ℝ) • (∫ z : Fin 1 → T, wilsonEndpointRelativeProfile wilsonMeanEndpointOrder F z) =
      wilsonExpectedOperatorMean (P := P) A G Q M n
        (angledConvolutionPath4 L hu huRe m (wilsonHeatTime ε ρ γ v)) := by
  intro F
  let Z := T × T
  let θ := δ * wilsonLogRadius ε v ^ 2
  have hθ : 0 < θ := mul_pos hδ (pow_pos (wilsonLogRadius_pos hε v) 2)
  let Φ := wilsonHeatTime ε ρ γ v
  let X (z : Z) (ω : Ω) := wilsonSmoothedVertexEndpoint hu huRe m G Q M n hθ Φ (A ω) z.1 z.2
  let E (z : Z) : Fin 1 × Bool → T := fun i ↦ if i.2 then z.2 else z.1
  have hE : Continuous E := by
    apply continuous_pi
    intro i
    cases h : i.2 <;> simp only [E, h, Bool.false_eq_true, if_false, if_true]
    · exact continuous_fst
    · exact continuous_snd
  obtain ⟨hC,hS,_⟩ := wilsonLogEndpointDensity_continuous_stationary_even hL W hφ hcφ hφM hB ξ hξ hVersion A hA
    hu huRe (fun _ ↦ m) (fun _ : Fin 1 ↦ hG) (fun _ ↦ hQ) (fun _ ↦ M) (fun _ ↦ n) (ρ := ρ) (γ := γ) hε hδ
    (0 : Fin 1) v
  have hS' (a x y : T) : F (E (a+x,a+y)) = F (E (x,y)) := by
    have hEq : E (a+x,a+y) = fun j ↦ a + E (x,y) j := by
      funext j
      cases h : j.2 <;> simp [E,h]
    exact (congrArg F hEq).trans (hS a (E (x,y)))
  have hMean (z : Z) : F (E z) = ∫ ω, X z ω ∂P := by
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
theorem wilsonNormalizedAnchoredMean_tendsto_terminal_zero (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    {B : ℝ} (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(T, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
    (hAM : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P)
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : ℂ) (hm : 0 < (m * u).re)
    (N n : ℕ) (hn : n ≤ N) (hn₀ : 0 < n) (g : ℝ) {ε ρ γ δ : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (hδ : 0 < δ) :
    let K₀ := angledConvolutionResolvent4 L hu huRe m hm
    let Q := stochasticNormalizedBarePolynomial A hAM hMom (0 : T) N K₀ g
    VanishesBelow 2 Q →
    let F := wilsonLogEndpointDensity (P := P) hu huRe (fun _ ↦ m) (fun _ ↦ monomial 1 (g : ℂ))
      (fun _ ↦ Q) (fun _ ↦ N) (fun _ : Fin 1 ↦ n) (ρ := ρ) (γ := γ) hε hδ A
    Tendsto (fun t ↦ ∫ z : Fin 1 → T, wilsonEndpointRelativeProfile wilsonMeanEndpointOrder (F t) z)
      (𝓝[<] wilsonFullEnd ε ρ γ) (𝓝 0) := by
  intro K₀ Q hQ F
  let g₀ := monomial 1 (g : ℂ)
  have hg₀ : VanishesBelow 1 g₀ := fun j hj ↦ coeff_monomial_of_ne _ (Nat.ne_of_gt hj)
  have hTerm := wilsonNormalizedMean_tendsto_terminal_zero W hφM hB ξ hξ hVersion A hA hAM hMom
    hu huRe m hm N n hn hn₀ g ε ρ hγ
  have h' := (tendsto_const_nhds (x := (L ^ 4 : ℝ)⁻¹)).smul hTerm
  simp only [smul_zero] at h'
  apply h'.congr
  intro t
  have h := wilsonLogEndpointDensity_one_relativeMass_eq_operatorMean hL W hφ hcφ hφM hB ξ hξ hVersion
    A hA hAM hMom hu huRe m hg₀ hQ N n hn (ρ := ρ) (γ := γ) hε hδ t
  change (L ^ 4 : ℝ)⁻¹ • wilsonExpectedOperatorMean (P := P) A g₀ Q N n
    (angledConvolutionPath4 L hu huRe m (wilsonHeatTime ε ρ γ t)) = _
  rw [← h, smul_smul, inv_mul_cancel₀ (by positivity : (L ^ 4 : ℝ) ≠ 0), one_smul]

end PAM4D
