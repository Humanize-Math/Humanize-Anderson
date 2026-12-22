import PAM4D.UVEndpointContinuity
import PAM4D.UVSectorWick

/-!
# Stationarity and continuity of independently rotated ultraviolet vertices
-/

open Filter Function MeasureTheory Finset Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial Topology

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)] {V : Type} [Fintype V]
local notation "T" => PAMTorus L

private theorem sectorChainTranslate_preserving (ℓ : V → ℕ) (b : T) :
    MeasurePreserving (MeasurableEquiv.addLeft (fun v (_ : Fin (ℓ v + 1)) ↦ b)) :=
  volume_preserving_pi (fun _ ↦ volume_preserving_pi (fun _ ↦
    measurePreserving_add_left (volume : Measure T) b))

/-- Every connected multilabel Wick profile is invariant under simultaneous
translation of every exterior endpoint. Internal coordinates are changed
in the full dependent Haar product and all edge differences are preserved. -/
theorem uvSectorArityConnectedPhysicalWord4_stationary
    (u m : V → ℂ) (δ : ℝ) (x z : V → T) (φ : Coordinates 4 → ℝ)
    (root : V) (ℓ : V → ℕ) (w : ∀ v, Fin (ℓ v + 1) → Bool)
    (ord : LinearOrder (UVChainInsertion ℓ)) (b : T) :
    uvSectorArityConnectedPhysicalWord4 u m δ (fun v ↦ b + x v) (fun v ↦ b + z v) φ root ℓ w ord =
      uvSectorArityConnectedPhysicalWord4 u m δ x z φ root ℓ w ord := by
  unfold uvSectorArityConnectedPhysicalWord4
  dsimp only
  rw [← (sectorChainTranslate_preserving ℓ b).integral_comp']
  apply integral_congr_ae
  refine .of_forall fun q ↦ ?_
  change ((∏ v, uvPhysicalChainHeatAmplitude4 L (u v) (m v) δ (b + x v) (b + z v) (ℓ v)
      (fun j ↦ b + q v j)) *
    ∑ p ∈ (diagramWickMatchingLists (uvOrderedFamilyGaussianPositions ℓ w)).filter
        (fun p ↦ ∀ v, UVReach (diagramWickProjectedEdges Sigma.fst p) root v),
      (p.map (fun e ↦ physicalUVCovariance4 L φ ((b + q e.1.1 e.1.2) - (b + q e.2.1 e.2.2)))).prod) = _
  simp only [uvPhysicalChainHeatAmplitude4_translate, add_sub_add_left_eq_sub]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ}

/-- The stationary density defined on the actual continuous sample,
evaluated at all exterior endpoints before taking an anchored slice. -/
def uvSectorArityWhiteEndpointCumulant
    (u m : V → ℂ) (hu : ∀ v, ‖u v‖ = 1) (huRe : ∀ v, 0 < (u v).re)
    {δ : ℝ} (hδ : 0 < δ) (G Q : V → ℂ[X]) (M r : V → ℕ)
    (A : Ω → C(T, ℂ)) (z : V × Bool → T) : ℂ :=
  uvOrderedCumulant P (fun v ω ↦ uvAritySmoothedCoefficient4 hδ (hu v) (huRe v) (m v)
    (G v) (Q v) (M v) (r v) (A ω) (uvArityRightHeatProfile4 hδ (z (v, true))) (z (v, false)))

set_option maxHeartbeats 600000 in
/-- The all-arity stochastic coefficient has the stationarity required
by the complete anchored Haar source bounds. -/
theorem uvSectorArityWhiteEndpointCumulant_stationary (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(T, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
    (u m : V → ℂ) (hu : ∀ v, ‖u v‖ = 1) (huRe : ∀ v, 0 < (u v).re) {δ : ℝ} (hδ : 0 < δ)
    {G Q : V → ℂ[X]} (hG : ∀ v, VanishesBelow 1 (G v)) (hQ : ∀ v, VanishesBelow 2 (Q v))
    (M r : V → ℕ) (root : V) (b : T) (z : V × Bool → T) :
    uvSectorArityWhiteEndpointCumulant (P := P) u m hu huRe hδ G Q M r A (fun e ↦ b + z e) =
      uvSectorArityWhiteEndpointCumulant (P := P) u m hu huRe hδ G Q M r A z := by
  have hExpand (y : V × Bool → T) :=
    uvSectorAritySmoothedCoefficient_cumulant_connected hL W hφ hc hφM hB ξ hξ hVersion A hA u m hu huRe hδ
      (fun v ↦ y (v, false)) (fun v ↦ y (v, true)) (fun v ↦ uvArityRightHeatProfile4 hδ (y (v, true)))
      (fun _ _ ↦ rfl) hG hQ M r root
  unfold uvSectorArityWhiteEndpointCumulant
  rw [hExpand (fun e ↦ b + z e), hExpand z]
  apply Finset.sum_congr rfl
  intro a ha
  rw [uvSectorArityConnectedPhysicalWord4_stationary]

local instance uvSectorEndpointHaarNegInvariant : (volume : Measure (PAMTorus L)).IsNegInvariant := by
  constructor
  rw [volume_pi]
  exact (measurePreserving_pi (fun _ : Fin 4 ↦ (volume : Measure (AddCircle L)))
    (fun _ : Fin 4 ↦ (volume : Measure (AddCircle L)))
    (fun _ ↦ Measure.measurePreserving_neg (volume : Measure (AddCircle L)))).map_eq

set_option maxHeartbeats 600000 in
/-- The interior propagators may be singular, but they form a fixed
integrable majorant for continuity in all smoothed exterior coordinates. -/
theorem uvAritySectorDiagramIntegral4_continuous (hL : 1 ≤ L)
    (u m : V → ℂ) (hu : ∀ v, ‖u v‖ = 1) (huRe : ∀ v, 0 < (u v).re) {δ : ℝ} (hδ : 0 < δ)
    {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (ℓ : V → ℕ) (p : List (UVChainInsertion ℓ × UVChainInsertion ℓ)) :
    Continuous (fun z : V × Bool → T ↦
      ∫ q, uvAritySectorDiagramAmplitude4 u m δ (fun v ↦ z (v, false)) (fun v ↦ z (v, true)) φ ℓ p q) := by
  let Z := V × Bool → T
  let Q := ∀ v, Fin (ℓ v + 1) → T
  let H (d : T) : ℂ := compactTorusHeat4 L δ d
  let A (z : Z) (q : Q) := uvAritySectorDiagramAmplitude4 u m δ
    (fun v ↦ z (v, false)) (fun v ↦ z (v, true)) φ ℓ p q
  let D (v : V) (q : Fin (ℓ v + 1) → T) := ∏ j : Fin (ℓ v),
    angledHeatPath4 L (u v) (m v) 1 (q j.castSucc - q j.succ)
  let C (q : Q) := (p.map (fun e ↦ physicalUVCovariance4 L φ (q e.1.1 e.1.2 - q e.2.1 e.2.2))).prod
  have hH : Continuous H := Complex.continuous_ofReal.comp (uvCompactTorusHeat4_continuous hδ)
  let F : C(T, ℂ) := ⟨H, hH⟩
  let R := ‖F‖
  have hR (d : T) : ‖H d‖ ≤ R := F.norm_coe_le_norm d
  have hR₀ : 0 ≤ R := (norm_nonneg (H 0)).trans (hR 0)
  have hD (v : V) : Integrable (D v) := by
    let K := angledHeatPath4 L (u v) (m v) 1
    have h := (uvOrderedChainKernel_integrable_mass (volume : Measure T) (fun _ ↦ (1 : ℂ)) K
      measurable_const (angledHeatPath4_measurable L (hu v) (huRe v) (m v) 1)
      (integrable_const _) (angledHeatPath4_integrable L (hu v) (huRe v) (m v) 1) (ℓ v) 0).1
    rw [← volume_pi] at h
    convert h using 1
    funext q
    rw [uvOrderedChainKernel_eq_product, one_mul]
  obtain ⟨B, _, hB, _, hUniform⟩ := periodizedMollifierCorrelation_unit_bounds
    (Complex.continuous_ofReal.comp hφ) (hc.comp_left Complex.ofReal_zero) 0
  have hC (q : Q) : ‖C q‖ ≤ B ^ p.length := by
    unfold C
    induction p with
    | nil => simp
    | cons e es hEs =>
        simp only [List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ']
        exact mul_le_mul ((hUniform hL).1 _) hEs (norm_nonneg _) hB
  let bound (q : Q) := (R * R) ^ Fintype.card V * ‖∏ v, D v (q v)‖ * B ^ p.length
  have hBI : Integrable bound :=
    ((Integrable.fintype_prod_dep hD).norm.const_mul _).mul_const _
  have hBd (z : Z) (q : Q) : ‖A z q‖ ≤ bound q := by
    have hA (v : V) : ‖uvPhysicalChainHeatAmplitude4 L (u v) (m v) δ
        (z (v, false)) (z (v, true)) (ℓ v) (q v)‖ ≤ R * R * ‖D v (q v)‖ := by
      change ‖H (z (v, false) - q v 0) * D v (q v) * H (z (v, true) - q v (Fin.last (ℓ v)))‖ ≤ _
      simp only [norm_mul]
      have h := mul_le_mul (mul_le_mul (hR (z (v, false) - q v 0))
        (le_refl ‖D v (q v)‖) (norm_nonneg _) hR₀)
        (hR (z (v, true) - q v (Fin.last (ℓ v)))) (norm_nonneg _) (mul_nonneg hR₀ (norm_nonneg _))
      exact h.trans_eq (by ring)
    change ‖(∏ v, uvPhysicalChainHeatAmplitude4 L (u v) (m v) δ
      (z (v, false)) (z (v, true)) (ℓ v) (q v)) * C q‖ ≤ _
    simp only [norm_mul, norm_prod, bound, ← Finset.card_univ (α := V), ← Finset.prod_const,
      ← Finset.prod_mul_distrib]
    exact mul_le_mul (Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _) (fun v _ ↦ hA v))
      (hC q) (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ by positivity)
  have hAC (q : Q) : Continuous (fun z : Z ↦ A z q) := by
    change Continuous (fun z : Z ↦ (∏ v, uvPhysicalChainHeatAmplitude4 L (u v) (m v) δ
      (z (v, false)) (z (v, true)) (ℓ v) (q v)) * C q)
    apply Continuous.mul _ continuous_const
    apply continuous_finset_prod
    intro v _
    change Continuous (fun z : Z ↦ (H (z (v, false) - q v 0) * D v (q v)) *
      H (z (v, true) - q v (Fin.last (ℓ v))))
    have hLeft : Continuous (fun z : Z ↦ z (v, false) - q v 0) :=
      (continuous_apply (v, false)).sub continuous_const
    have hRight : Continuous (fun z : Z ↦ z (v, true) - q v (Fin.last (ℓ v))) :=
      (continuous_apply (v, true)).sub continuous_const
    exact ((hH.comp hLeft).mul continuous_const).mul (hH.comp hRight)
  apply continuous_iff_continuousAt.mpr
  intro z
  exact tendsto_integral_filter_of_dominated_convergence bound
    (.of_forall fun y ↦
      (uvAritySectorDiagramAmplitude4_integrable hL u m hu huRe hδ (fun v ↦ y (v, false)) (fun v ↦ y (v, true))
        hφ hc ℓ p).aestronglyMeasurable)
    (.of_forall fun y ↦ .of_forall (hBd y)) hBI (.of_forall fun q ↦ (hAC q).continuousAt)

theorem uvSectorArityConnectedPhysicalWord4_continuous (hL : 1 ≤ L)
    (u m : V → ℂ) (hu : ∀ v, ‖u v‖ = 1) (huRe : ∀ v, 0 < (u v).re) {δ : ℝ} (hδ : 0 < δ)
    {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (root : V) (ℓ : V → ℕ) (w : ∀ v, Fin (ℓ v + 1) → Bool)
    (ord : LinearOrder (UVChainInsertion ℓ)) :
    Continuous (fun z : V × Bool → T ↦
      uvSectorArityConnectedPhysicalWord4 u m δ (fun v ↦ z (v, false)) (fun v ↦ z (v, true)) φ root ℓ w ord) := by
  simp_rw [uvSectorArityConnectedPhysicalWord4_eq_sum_integrals hL u m hu huRe hδ _ _ hφ hc root ℓ w ord]
  exact continuous_finset_sum _ (fun p _ ↦ uvAritySectorDiagramIntegral4_continuous hL u m hu huRe hδ hφ hc ℓ p)

set_option maxHeartbeats 600000 in
theorem uvSectorArityWhiteEndpointCumulant_continuous (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(T, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
    (u m : V → ℂ) (hu : ∀ v, ‖u v‖ = 1) (huRe : ∀ v, 0 < (u v).re) {δ : ℝ} (hδ : 0 < δ)
    {G Q : V → ℂ[X]} (hG : ∀ v, VanishesBelow 1 (G v)) (hQ : ∀ v, VanishesBelow 2 (Q v))
    (M r : V → ℕ) (root : V) :
    Continuous (uvSectorArityWhiteEndpointCumulant (P := P) u m hu huRe hδ G Q M r A) := by
  have hExpand (y : V × Bool → T) :=
    uvSectorAritySmoothedCoefficient_cumulant_connected hL W hφ hc hφM hB ξ hξ hVersion A hA u m hu huRe hδ
      (fun v ↦ y (v, false)) (fun v ↦ y (v, true)) (fun v ↦ uvArityRightHeatProfile4 hδ (y (v, true)))
      (fun _ _ ↦ rfl) hG hQ M r root
  unfold uvSectorArityWhiteEndpointCumulant
  simp_rw [hExpand]
  exact continuous_finset_sum _ fun a _ ↦ continuous_const.mul
    (uvSectorArityConnectedPhysicalWord4_continuous hL u m hu huRe hδ hφ hc root
      (fun v ↦ (a v).1) (fun v ↦ (a v).2) (uvInsertionOrder (fun v ↦ (a v).1)))


end PAM4D
