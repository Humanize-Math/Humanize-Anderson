import PAM4D.TaggedEndpointPhysicalDerivative
import PAM4D.TaggedEndpointAnchorMass

/-!
# Actual integrable zero-mode trajectory and the frozen covariance source
-/

open Filter Function MeasureTheory Polynomial Finset
open scoped BigOperators Classical ContinuousMap Polynomial Topology

noncomputable section

namespace PAM4D

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {L : ℝ} [Fact (0 < L)]

/-- Full exterior covariance variables, in order `((x₀,y₀),(x₁,y₁))`. -/
abbrev TaggedCovarianceEndpoints4 (L : ℝ) := (PAMTorus L × PAMTorus L) × (PAMTorus L × PAMTorus L)

def taggedCovarianceExteriorLeft4 (i : Fin 2) (z : TaggedCovarianceEndpoints4 L) : PAMTorus L :=
  ![z.1.1,z.2.1] i

def taggedCovarianceExteriorRight4 (i : Fin 2) (z : TaggedCovarianceEndpoints4 L) : PAMTorus L :=
  ![z.1.2,z.2.2] i

omit [Fact (0 < L)] in
private theorem taggedCovarianceExteriorLeft4_measurable (i : Fin 2) :
    Measurable (taggedCovarianceExteriorLeft4 (L := L) i) := by
  fin_cases i
  · exact measurable_fst.comp measurable_fst
  · exact measurable_fst.comp measurable_snd

omit [Fact (0 < L)] in
private theorem taggedCovarianceExteriorRight4_measurable (i : Fin 2) :
    Measurable (taggedCovarianceExteriorRight4 (L := L) i) := by
  fin_cases i
  · exact measurable_snd.comp measurable_fst
  · exact measurable_snd.comp measurable_snd

/-- Integrate all four physical endpoint variables of the fixed-degree
covariance at an arbitrary frozen endpoint heat width. -/
def taggedIntegratedEndpointCovariance4 {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : Fin 2 → ℂ) (G Q : Fin 2 → ℂ[X]) (M : ℕ) (n : Fin 2 → Fin (M + 1))
    {τ : ℝ} (hτ : 0 < τ) (A : Ω → C(PAMTorus L, ℂ)) (s : ℝ) : ℂ :=
  ∫ z : TaggedCovarianceEndpoints4 L, uvOrderedCumulant P (fun i ω =>
    wilsonSmoothedVertexEndpoint hu huRe (m i) (G i) (Q i) M (n i : ℕ) hτ s (A ω)
      (taggedCovarianceExteriorLeft4 i z) (taggedCovarianceExteriorRight4 i z))

/-- The integrated fixed-degree profile is the actual zero-frequency
operator covariance at every physical heat time. -/
theorem taggedIntegratedEndpointCovariance4_eq_stochasticSlot_zero {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : Fin 2 → ℂ) (G Q : Fin 2 → ℂ[X]) (M : ℕ) (n : Fin 2 → Fin (M + 1))
    {τ : ℝ} (hτ : 0 < τ) (A : Ω → C(PAMTorus L, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω => (1 + ‖A ω‖) ^ d) P) (s : ℝ) :
    taggedIntegratedEndpointCovariance4 (P := P) hu huRe m G Q M n hτ A s =
      taggedPhysicalStochasticSlot4 (P := P) L hu huRe m G Q M n
        (fun _ => taggedStochasticCharacter4 L 0) (fun _ => taggedStochasticCharacter4 L 0)
        (fun _ => taggedStochasticCharacter4_integrable L 0) (fun _ => 0) A s := by
  unfold taggedIntegratedEndpointCovariance4 taggedPhysicalStochasticSlot4
  have h := wilsonSmoothedVertexEndpoint_zeroMode_covariance (P := P) hu huRe m G Q M n hτ s A hA hMom
  refine (integral_congr_ae (.of_forall fun z => ?_)).trans (h.trans ?_)
  · apply congrArg (uvOrderedCumulant P)
    funext i ω
    fin_cases i <;> rfl
  · apply congrArg (uvOrderedCumulant P)
    funext i ω
    unfold uvAngledTestedVertexPath
    have hOne : taggedStochasticCharacter4 L 0 = (1 : C(PAMTorus L, ℂ)) := by ext y; simp
    have hConv (v : C(PAMTorus L, ℂ)) : uvBoundedConvolution volume (taggedStochasticCharacter4 L 0)
        (taggedStochasticCharacter4_integrable L 0) v 0 = ∫ y, v y := by
      simpa only [neg_zero, taggedStochasticCharacter4_zero, one_mul] using
        taggedStochasticCharacter4_convolution_at_zero L (0 : Grid 4) v
    rw [hConv, hOne]

set_option maxHeartbeats 600000 in
/-- The actual raw zero-frequency covariance derivative equals the Haar
integral of the fully deconvolved pointwise frozen-radius source. No
time derivative of the endpoint heat width enters the projection. -/
theorem taggedPhysicalStochasticSlot4_zero_hasDerivAt_frozen_source {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : Fin 2 → ℂ) {G Q : Fin 2 → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    (M : ℕ) (n : Fin 2 → Fin (M + 1)) (A : Ω → C(PAMTorus L, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω => (1 + ‖A ω‖) ^ d) P)
    {ε ρ γ δ t : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 < γ) (hδ : 0 < δ)
    (ht : t < wilsonFullEnd ε ρ γ) (hcorner : t ≠ wilsonShortEnd ε ρ)
    (hθ : 0 < (u * (wilsonHeatTime ε ρ γ t : ℂ) -
      (2 * δ * wilsonRadius ρ γ (wilsonHeatTime ε ρ γ t) ^ 2 : ℝ)).re) :
    let s := wilsonHeatTime ε ρ γ t
    let R := wilsonRadius ρ γ s
    let hτ : 0 < δ * R ^ 2 := by
      have hR : 0 < R := by dsimp [R,s]; rw [wilsonRadius_heatTime hε hρ hγ ht]; positivity
      positivity
    HasDerivAt (fun v => taggedPhysicalStochasticSlot4 (P := P) L hu huRe m G Q M n
      (fun _ => taggedStochasticCharacter4 L 0) (fun _ => taggedStochasticCharacter4 L 0)
      (fun _ => taggedStochasticCharacter4_integrable L 0) (fun _ => 0) A (wilsonHeatTime ε ρ γ v))
      (∫ z : TaggedCovarianceEndpoints4 L, wilsonFrozenEndpointSource4 (P := P) hu huRe m G Q
        (fun _ => M) (fun i => (n i : ℕ)) hτ ρ γ δ s A
        (fun i => taggedCovarianceExteriorLeft4 i z) (fun i => taggedCovarianceExteriorRight4 i z)) t := by
  intro s R hτ
  have hPair (p : PAMTorus L × PAMTorus L) : MeasurableSet ({p} : Set (PAMTorus L × PAMTorus L)) := by
    rw [← Set.singleton_prod_singleton]
    exact (measurableSet_singleton p.1).prod (measurableSet_singleton p.2)
  letI : MeasurableSingletonClass (TaggedCovarianceEndpoints4 L) := ⟨fun z => by
    rw [← Set.singleton_prod_singleton]
    exact (hPair z.1).prod (hPair z.2)⟩
  have h := wilsonEndpointCumulant_integral_hasDerivAt_frozen_radius (P := P) hu huRe m hG hQ
    (fun _ => M) (fun i => (n i : ℕ)) (fun i => Nat.le_of_lt_succ (n i).isLt) A hA hMom volume
    taggedCovarianceExteriorLeft4 taggedCovarianceExteriorRight4 taggedCovarianceExteriorLeft4_measurable
    taggedCovarianceExteriorRight4_measurable hε hρ hγ hδ ht hcorner hθ
  change HasDerivAt (fun v => taggedIntegratedEndpointCovariance4 (P := P) hu huRe m G Q M n hτ A
    (wilsonHeatTime ε ρ γ v)) _ t at h
  simp_rw [taggedIntegratedEndpointCovariance4_eq_stochasticSlot_zero hu huRe m G Q M n hτ A hA hMom] at h
  exact h

def taggedProjectionDegreeTuples {V : Type*} [Fintype V] (M : ℕ) : Finset (V → Fin (M + 1)) :=
  Finset.univ

/-- Normalized actual two-tag covariance zero mode. The volume is the
single Haar translation volume, restored before switching to the raw
operator Fourier test. -/
def taggedProjectedCovariance4 {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : Fin 2 → ℂ) (G Q : Fin 2 → ℂ[X]) (M : ℕ)
    (A : Ω → C(PAMTorus L, ℂ)) (s : ℝ) : TaggedL1Algebra M :=
  ((L ^ 4 : ℝ)⁻¹) • taggedPhysicalCovarianceFourier4 (P := P) L hu huRe m G Q M (fun _ => 0) A s

/-- Project the complete endpoint source using the supplied connector at
each split slot, preserving its own mass and degree. -/
def taggedProjectedCovarianceConnectorSource4 {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : Fin 2 → ℂ) (G Q : Fin 2 → ℂ[X]) (M : ℕ) {τ : ℝ} (hτ : 0 < τ)
    (s : ℝ) (A : Ω → C(PAMTorus L, ℂ)) (H : Fin 2 → PAMTorus L → ℂ) : TaggedL1Algebra M :=
  ((L ^ 4 : ℝ)⁻¹) • ∑ n ∈ taggedProjectionDegreeTuples (V := Fin 2) M,
    (∫ z : TaggedCovarianceEndpoints4 L, wilsonEndpointSourceWithConnector4 (P := P) hu huRe m G Q
      (fun _ => M) (fun i => (n i : ℕ)) hτ s A
      (fun i => taggedCovarianceExteriorLeft4 i z) (fun i => taggedCovarianceExteriorRight4 i z) H) •
        taggedSlotMonomial M id (fun i => (n i : ℕ))

/-- The retained normalized covariance derivative after integrating the
genuine physical source in each finite degree tuple. -/
def taggedProjectedCovarianceSource4 {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : Fin 2 → ℂ) (G Q : Fin 2 → ℂ[X]) (M : ℕ) {τ : ℝ} (hτ : 0 < τ)
    (ρ γ δ s : ℝ) (A : Ω → C(PAMTorus L, ℂ)) : TaggedL1Algebra M :=
  taggedProjectedCovarianceConnectorSource4 (P := P) hu huRe m G Q M hτ s A
    (fun i => compactTorusAngledWilsonConnector L ρ γ δ s u (m i))

/-- The actual two-tag normalized covariance is differentiated in the
same finite algebra used for scalar comparison. The source uses its
original Wilson clock and actual spatial/expectation integrals. -/
theorem taggedProjectedCovariance4_hasDerivAt_frozen_source {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : Fin 2 → ℂ) {G Q : Fin 2 → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    (M : ℕ) (A : Ω → C(PAMTorus L, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω => (1 + ‖A ω‖) ^ d) P)
    {ε ρ γ δ t : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 < γ) (hδ : 0 < δ)
    (ht : t < wilsonFullEnd ε ρ γ) (hcorner : t ≠ wilsonShortEnd ε ρ)
    (hθ : 0 < (u * (wilsonHeatTime ε ρ γ t : ℂ) -
      (2 * δ * wilsonRadius ρ γ (wilsonHeatTime ε ρ γ t) ^ 2 : ℝ)).re) :
    let s := wilsonHeatTime ε ρ γ t
    let R := wilsonRadius ρ γ s
    let hτ : 0 < δ * R ^ 2 := by
      have hR : 0 < R := by dsimp [R,s]; rw [wilsonRadius_heatTime hε hρ hγ ht]; positivity
      positivity
    HasDerivAt (fun v => taggedProjectedCovariance4 (P := P) hu huRe m G Q M A (wilsonHeatTime ε ρ γ v))
      (taggedProjectedCovarianceSource4 (P := P) hu huRe m G Q M hτ ρ γ δ s A) t := by
  intro s R hτ
  unfold taggedProjectedCovariance4 taggedPhysicalCovarianceFourier4 taggedPhysicalStochasticPath4
    taggedProjectedCovarianceSource4 taggedProjectedCovarianceConnectorSource4 taggedProjectionDegreeTuples
  simp only [neg_zero]
  apply HasDerivAt.const_smul
  apply HasDerivAt.sum
  intro n _
  have h := taggedPhysicalStochasticSlot4_zero_hasDerivAt_frozen_source (P := P) hu huRe m hG hQ M n A hA hMom
    hε hρ hγ hδ ht hcorner hθ
  exact h.smul_const (taggedSlotMonomial M id (fun i => (n i : ℕ)))

end PAM4D
