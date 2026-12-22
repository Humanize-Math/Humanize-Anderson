import PAM4D.WilsonSplitEndpointDensity
import PAM4D.WilsonSectorClosedClock
import PAM4D.WilsonSectorConnector
import PAM4D.PhysicalSectorStochastic
import PAM4D.PhysicalSectorConnectorTransfer

/-!
# Exact mixed-sector Wilson hierarchy at physical exterior endpoints
-/

open Function MeasureTheory Finset Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial

noncomputable section
namespace PAM4D

variable {Ω V : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype V]
  {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

local instance wilsonSectorHierarchyHaarNegInvariant : (volume : Measure (PAMTorus L)).IsNegInvariant := by
  constructor
  rw [volume_pi]
  exact (measurePreserving_pi (fun _ : Fin 4 ↦ (volume : Measure (AddCircle L)))
    (fun _ : Fin 4 ↦ (volume : Measure (AddCircle L)))
    (fun _ ↦ Measure.measurePreserving_neg (volume : Measure (AddCircle L)))).map_eq

set_option maxHeartbeats 1000000 in
/-- The derivative with the exterior test heat time frozen at the current
Wilson radius. Both daughters have the identical heat time on each endpoint,
and the connector already contains the Wilson clock Jacobian. -/
theorem wilsonSectorEndpointCumulant_hasDerivAt_frozen_radius
    (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re)
    {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    (M n : V → ℕ) (hn : ∀ i, n i ≤ M i) (A : Ω → C(T, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P) (x y : V → T)
    {ε ρ γ a δ t : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 < γ) (ha : 0 < a) (hδ : 0 < δ)
    (ht : t < wilsonSectorFullEnd ε ρ γ a) (hcorner : t ≠ wilsonShortEnd ε ρ)
    (hθ : ∀ i, 0 < (u i * (wilsonSectorHeatTime ε ρ γ a t : ℂ) -
      (2 * δ * wilsonSectorRadius ρ γ a (wilsonSectorHeatTime ε ρ γ a t) ^ 2 : ℝ)).re) :
    let s := wilsonSectorHeatTime ε ρ γ a t
    let R := wilsonSectorRadius ρ γ a s
    let hτ : 0 < δ * R ^ 2 := by
      have hR : 0 < R := by dsimp [R, s]; rw [wilsonSectorRadius_heatTime hε hρ hγ ha ht]; positivity
      positivity
    let X (i : V) (v : ℝ) (ω : Ω) :=
      wilsonSmoothedVertexEndpoint (hu i) (huRe i) (m i) (G i) (Q i) (M i) (n i) hτ
        (wilsonSectorHeatTime ε ρ γ a v) (A ω) (x i) (y i)
    let l (i : V) (j : ℕ) (η : T) (ω : Ω) :=
      wilsonSmoothedVertexEndpoint (hu i) (huRe i) (m i) (G i) (Q i) (M i) j hτ s (A ω) (x i) η
    let r (i : V) (j : ℕ) (ζ : T) (ω : Ω) :=
      wilsonSmoothedVertexEndpoint (hu i) (huRe i) (m i) (G i) (Q i) (M i) j hτ s (A ω) ζ (y i)
    HasDerivAt (fun v ↦ uvOrderedCumulant P (fun i ↦ X i v))
      (∑ i, ∫ z : T × T, ∑ j : {ab // ab ∈ antidiagonal (n i)},
        compactTorusSectorWilsonConnector L ρ γ δ a s (u i) (m i) (z.1 - z.2) *
          (wilsonTwoRootDensity (P := P) (fun v ↦ X v t) (l i j.1.1 z.1) (r i j.1.2 z.2)
            (hierarchyRemaining i) +
            ∑ B ∈ (hierarchyRemaining i).powerset,
              wilsonOneRootDensity (P := P) (fun v ↦ X v t) (l i j.1.1 z.1) B *
                wilsonOneRootDensity (P := P) (fun v ↦ X v t) (r i j.1.2 z.2)
                  (hierarchyRemaining i \ B)) ∂(volume.prod volume)) t := by
  intro s R hτ X l r
  have hs : 0 < s := wilsonSectorHeatTime_pos hε hγ ha ht
  have hR : 0 < R := by dsimp [R, s]; rw [wilsonSectorRadius_heatTime hε hρ hγ ha ht]; positivity
  let θ (i : V) := u i * (s : ℂ) - (2 * δ * R ^ 2 : ℝ)
  let H (i : V) (d : T) := u i * Complex.exp (-(m i * u i) * (s : ℂ)) * compactTorusComplexHeat4 L (θ i) d
  let J (_ : V) := wilsonEndpointHeatProfile (L := L) hτ
  let f (i : V) := uvArityRightHeatProfile4 hτ (y i)
  let S (_ : V) := uvBoundedComplexHeatConvolution L ((δ * R ^ 2 : ℝ) : ℂ) hτ
  have hHM (i : V) : Measurable (H i) := measurable_const.mul (compactTorusComplexHeat4_measurable L (hθ i))
  have hHI (i : V) : Integrable (H i) := (compactTorusComplexHeat4_integrable L (θ i) (hθ i)).const_mul _
  have hTheta (i : V) : θ i = u i*(s:ℂ)-2*((δ*R^2:ℝ):ℂ) := by
    dsimp only [θ]
    push_cast
    ring
  have hPair (i : V) (l₀ r₀ : C(T, ℂ)) :
      (∫ z : T × T, l₀ z.1 * angledHeatPathIntegrand4 L (u i) (m i) s (z.1-z.2) * r₀ z.2
        ∂(volume.prod volume)) =
      ∫ z : T × T, S i l₀ z.1 * H i (z.1-z.2) * S i r₀ z.2 ∂(volume.prod volume) := by
    have hθ' : 0 < (u i*(s:ℂ)-2*((δ*R^2:ℝ):ℂ)).re := hTheta i ▸ hθ i
    simpa only [H,S,hTheta] using
      uvSectorConnector_daughter_smoothing L hs hτ (m := m i) (u := u i) l₀ r₀ hθ'
  obtain ⟨B, hB, hPow, Z, left, right, hZ, hDaughter, hD⟩ :=
    uvSectorAngledSmoothedVertexCumulant_hasDerivAt_transformedConnector L u hu huRe m hG hQ M n hn J f
      (fun _ ↦ wilsonEndpointHeatProfile_integrable hτ) x A hA hMom hs S H hHM hHI hPair
  have hX (i : V) : (Z i).1 = X i t := by
    funext ω
    rw [hZ]
    unfold X wilsonSmoothedVertexEndpoint
    rw [uvBoundedComplexHeatConvolution_real_time hτ]
  have hXD (v : ℝ) (i : V) (ω : Ω) :
      uvAngledTestedVertexPath L (hu i) (huRe i) (m i) (G i) (Q i) (M i) (n i)
        (uvBoundedConvolution volume (J i) (wilsonEndpointHeatProfile_integrable hτ))
        (f i) (x i) (wilsonSectorHeatTime ε ρ γ a v) (A ω) = X i v ω := by
    unfold X wilsonSmoothedVertexEndpoint
    rw [uvBoundedComplexHeatConvolution_real_time hτ]
  have hDL (i : V) (j : {ab // ab ∈ antidiagonal (n i)}) (z : T × T) :
      (left i j z).1 = fun ω ↦ H i (z.1 - z.2) * l i j.1.1 z.1 ω := by
    funext ω
    rw [(hDaughter i j z ω).1]
    change uvBoundedComplexHeatConvolution L ((δ * R ^ 2 : ℝ) : ℂ) hτ
      (uvReverseVertexCoefficient volume (angledHeatPath4_integrable L (hu i) (huRe i) (m i) s)
        (A ω) 1 (uvAnchoredSmoothingProfile L (wilsonEndpointHeatProfile hτ) (x i)) (G i) (-Q i) (M i) j.1.1)
        z.1 * H i (z.1 - z.2) = _
    rw [wilsonSmoothedVertexEndpoint_left_daughter (hu i) (huRe i)]
    exact mul_comm _ _
  have hDR (i : V) (j : {ab // ab ∈ antidiagonal (n i)}) (z : T × T) :
      (right i j z).1 = r i j.1.2 z.2 := by
    funext ω
    rw [(hDaughter i j z ω).2]
    rfl
  have hH (i : V) (d : T) : (wilsonSectorJacobian ρ γ a s : ℂ) * H i d =
      compactTorusSectorWilsonConnector L ρ γ δ a s (u i) (m i) d := by
    simp only [H,compactTorusSectorWilsonConnector,θ,R]
    ring
  have hD' := hD.scomp t (wilsonSectorHeatTime_hasDerivAt hε hρ hγ ha ht hcorner)
  change HasDerivAt (fun v ↦ uvOrderedCumulant P (fun i ω ↦
    uvAngledTestedVertexPath L (hu i) (huRe i) (m i) (G i) (Q i) (M i) (n i)
      (uvBoundedConvolution volume (J i) (wilsonEndpointHeatProfile_integrable hτ))
      (f i) (x i) (wilsonSectorHeatTime ε ρ γ a v) (A ω))) _ t at hD'
  simp_rw [hXD] at hD'
  apply hD'.congr_deriv
  simp only [Complex.real_smul, Finset.mul_sum, ← integral_const_mul]
  refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (.of_forall fun z ↦ ?_)
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [momentEnvelopeConnectorSource_eq_wilsonDensities hPow Z i (left i j z) (right i j z)
    (H i (z.1 - z.2)) (fun v ↦ X v t) (l i j.1.1 z.1) (r i j.1.2 z.2) hX
    (hDL i j z) (hDR i j z), ← mul_assoc, hH]

end PAM4D
