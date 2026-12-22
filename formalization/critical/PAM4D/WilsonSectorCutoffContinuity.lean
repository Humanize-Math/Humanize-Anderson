import PAM4D.WilsonSectorCutoffStationarity
import PAM4D.WilsonCutoffEndpointContinuity

/-!
# Complete finite-cutoff endpoint continuity for independent sector rays
-/

open Filter Function MeasureTheory Finset Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial Topology

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)] {V : Type} [Fintype V]

/-- The spatial integrand of one pairing of the true ordered-chain insertions. -/
def wilsonSectorCutoffDiagramAmplitude4 (u m : V → ℂ) (δ cut : ℝ) (x z : V → PAMTorus L)
    (φ : Coordinates 4 → ℝ) (ℓ : V → ℕ) (p : List (UVChainInsertion ℓ × UVChainInsertion ℓ))
    (a : ∀ v, Fin (ℓ v + 1) → PAMTorus L) : ℂ :=
  (∏ v, wilsonChainHeatAmplitude4 L (u v) (m v) δ cut (x v) (z v) (ℓ v) (a v)) *
    (p.map (fun e => physicalUVCovariance4 L φ (a e.1.1 e.1.2 - a e.2.1 e.2.2))).prod

/-- Each individual Wick diagram is integrable at all exterior positions.
    This permits exchanging the connected sum and the insertion integral. -/
theorem wilsonSectorCutoffDiagramAmplitude4_integrable (hL : 1 ≤ L) (u m : V → ℂ) (hu : ∀ v, ‖u v‖ = 1) (huRe : ∀ v, 0 < (u v).re) {δ : ℝ} (hδ : 0 < δ) (cut : ℝ) (x z : V → PAMTorus L)
    {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (ℓ : V → ℕ) (p : List (UVChainInsertion ℓ × UVChainInsertion ℓ)) :
    Integrable (wilsonSectorCutoffDiagramAmplitude4 u m δ cut x z φ ℓ p) := by
  let Z := ∀ v, Fin (ℓ v + 1) → PAMTorus L
  let A (a : Z) := ∏ v, wilsonChainHeatAmplitude4 L (u v) (m v) δ cut (x v) (z v) (ℓ v) (a v)
  let C (a : Z) (e : UVChainInsertion ℓ × UVChainInsertion ℓ) :=
    physicalUVCovariance4 L φ (a e.1.1 e.1.2 - a e.2.1 e.2.2)
  have hA : Integrable A := Integrable.fintype_prod_dep (fun v =>
    wilsonChainHeatAmplitude4_integrable L (hu v) (huRe v) (m v) hδ cut (x v) (z v) (ℓ v))
  have hCov : Measurable (physicalUVCovariance4 L φ) := periodizedMollifierCorrelation_measurable hL
    (Complex.continuous_ofReal.comp hφ) (hc.comp_left Complex.ofReal_zero)
  obtain ⟨B, _, hB, _, hUniform⟩ := periodizedMollifierCorrelation_unit_bounds
    (Complex.continuous_ofReal.comp hφ) (hc.comp_left Complex.ofReal_zero) 0
  have hC (e : UVChainInsertion ℓ × UVChainInsertion ℓ) : Measurable (fun a => C a e) :=
    hCov.comp (((measurable_pi_apply e.1.2).comp (measurable_pi_apply e.1.1)).sub
      ((measurable_pi_apply e.2.2).comp (measurable_pi_apply e.2.1)))
  have hCprod (l : List (UVChainInsertion ℓ × UVChainInsertion ℓ)) :
      Measurable (fun a : Z => (l.map (C a)).prod) ∧
        ∀ a : Z, ‖(l.map (C a)).prod‖ ≤ B ^ l.length := by
    induction l with
    | nil => simp
    | cons e l ih =>
      refine ⟨(hC e).mul ih.1, fun a => ?_⟩
      simp only [List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ']
      exact mul_le_mul ((hUniform hL).1 _) (ih.2 a) (norm_nonneg _) hB
  have hBound : Integrable (fun a : Z => ‖A a‖ * B ^ p.length) :=
    hA.norm.mul_const _
  exact hBound.mono' (hA.aestronglyMeasurable.mul (hCprod p).1.aestronglyMeasurable)
    (.of_forall fun a => by
      change ‖A a * (p.map (C a)).prod‖ ≤ ‖A a‖ * B ^ p.length
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((hCprod p).2 a) (norm_nonneg _))

/-- Pull the finite connected pairing sum outside the insertion integral. -/
theorem wilsonSectorCutoffConnectedPhysicalWord4_eq_sum_integrals (hL : 1 ≤ L) (u m : V → ℂ) (hu : ∀ v, ‖u v‖ = 1) (huRe : ∀ v, 0 < (u v).re) {δ : ℝ} (hδ : 0 < δ) (cut : ℝ) (x z : V → PAMTorus L)
    {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (root : V) (ℓ : V → ℕ) (w : ∀ v, Fin (ℓ v + 1) → Bool)
    (ord : LinearOrder (UVChainInsertion ℓ)) :
    letI := ord
    wilsonSectorCutoffConnectedPhysicalWord4 u m δ cut x z φ root ℓ w ord =
      ∑ p ∈ (diagramWickMatchingLists (uvOrderedFamilyGaussianPositions ℓ w)).filter
          (fun p => ∀ v, UVReach (diagramWickProjectedEdges Sigma.fst p) root v),
        ∫ a, wilsonSectorCutoffDiagramAmplitude4 u m δ cut x z φ ℓ p a := by
  letI := ord
  rw [← integral_finset_sum _ (fun p _ => wilsonSectorCutoffDiagramAmplitude4_integrable hL u m hu huRe hδ cut x z hφ hc ℓ p)]
  unfold wilsonSectorCutoffConnectedPhysicalWord4
  simp only [wilsonSectorCutoffDiagramAmplitude4, mul_sum]

local notation "T" => PAMTorus L

local instance wilsonSectorCutoffHaarNegInvariant : (volume : Measure (PAMTorus L)).IsNegInvariant := by
  constructor
  rw [volume_pi]
  exact (measurePreserving_pi (fun _ : Fin 4 ↦ (volume : Measure (AddCircle L)))
    (fun _ : Fin 4 ↦ (volume : Measure (AddCircle L)))
    (fun _ ↦ Measure.measurePreserving_neg (volume : Measure (AddCircle L)))).map_eq

set_option maxHeartbeats 600000 in
/-- The interior propagators may be singular, but they form a fixed
integrable majorant for continuity in all smoothed exterior coordinates. -/
theorem wilsonSectorCutoffDiagramAmplitude4_dominated (hL : 1 ≤ L)
    (u m : V → ℂ) (hu : ∀ v, ‖u v‖ = 1) (huRe : ∀ v, 0 < (u v).re) {δ : ℝ} (hδ : 0 < δ) (cut : ℝ)
    {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (ℓ : V → ℕ) (p : List (UVChainInsertion ℓ × UVChainInsertion ℓ)) :
    ∃ b : (∀ v, Fin (ℓ v + 1) → T) → ℝ, Integrable b ∧
      ∀ (z : V × Bool → T) q, ‖wilsonSectorCutoffDiagramAmplitude4 u m δ cut
        (fun v ↦ z (v, false)) (fun v ↦ z (v, true)) φ ℓ p q‖ ≤ b q := by
  let Z := V × Bool → T
  let Q := ∀ v, Fin (ℓ v + 1) → T
  let H (d : T) : ℂ := compactTorusHeat4 L δ d
  let A (z : Z) (q : Q) := wilsonSectorCutoffDiagramAmplitude4 u m δ cut
    (fun v ↦ z (v, false)) (fun v ↦ z (v, true)) φ ℓ p q
  let D (v : V) (q : Fin (ℓ v + 1) → T) := ∏ j : Fin (ℓ v),
    angledHeatPath4 L (u v) (m v) cut (q j.castSucc - q j.succ)
  let C (q : Q) := (p.map (fun e ↦ physicalUVCovariance4 L φ (q e.1.1 e.1.2 - q e.2.1 e.2.2))).prod
  have hH : Continuous H := Complex.continuous_ofReal.comp (uvCompactTorusHeat4_continuous hδ)
  let F : C(T, ℂ) := ⟨H, hH⟩
  let R := ‖F‖
  have hR (d : T) : ‖H d‖ ≤ R := F.norm_coe_le_norm d
  have hR₀ : 0 ≤ R := (norm_nonneg (H 0)).trans (hR 0)
  have hD (v : V) : Integrable (D v) := by
    let K := angledHeatPath4 L (u v) (m v) cut
    have h := (uvOrderedChainKernel_integrable_mass (volume : Measure T) (fun _ ↦ (1 : ℂ)) K
      measurable_const (angledHeatPath4_measurable L (hu v) (huRe v) (m v) cut)
      (integrable_const _) (angledHeatPath4_integrable L (hu v) (huRe v) (m v) cut) (ℓ v) 0).1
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
    have hA (v : V) : ‖wilsonChainHeatAmplitude4 L (u v) (m v) δ cut
        (z (v, false)) (z (v, true)) (ℓ v) (q v)‖ ≤ R * R * ‖D v (q v)‖ := by
      change ‖H (z (v, false) - q v 0) * D v (q v) * H (z (v, true) - q v (Fin.last (ℓ v)))‖ ≤ _
      simp only [norm_mul]
      have h := mul_le_mul (mul_le_mul (hR (z (v, false) - q v 0))
        (le_refl ‖D v (q v)‖) (norm_nonneg _) hR₀)
        (hR (z (v, true) - q v (Fin.last (ℓ v)))) (norm_nonneg _) (mul_nonneg hR₀ (norm_nonneg _))
      exact h.trans_eq (by ring)
    change ‖(∏ v, wilsonChainHeatAmplitude4 L (u v) (m v) δ cut
      (z (v, false)) (z (v, true)) (ℓ v) (q v)) * C q‖ ≤ _
    simp only [norm_mul, norm_prod, bound, ← Finset.card_univ (α := V), ← Finset.prod_const,
      ← Finset.prod_mul_distrib]
    exact mul_le_mul (Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _) (fun v _ ↦ hA v))
      (hC q) (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ by positivity)
  exact ⟨bound, hBI, hBd⟩

set_option maxHeartbeats 600000 in
/-- The interior propagators may be singular, but they form a fixed
integrable majorant for continuity in all smoothed exterior coordinates. -/
theorem wilsonSectorCutoffDiagramIntegral4_continuous (hL : 1 ≤ L)
    (u m : V → ℂ) (hu : ∀ v, ‖u v‖ = 1) (huRe : ∀ v, 0 < (u v).re) {δ : ℝ} (hδ : 0 < δ) (cut : ℝ)
    {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (ℓ : V → ℕ) (p : List (UVChainInsertion ℓ × UVChainInsertion ℓ)) :
    Continuous (fun z : V × Bool → T ↦
      ∫ q, wilsonSectorCutoffDiagramAmplitude4 u m δ cut (fun v ↦ z (v, false)) (fun v ↦ z (v, true)) φ ℓ p q) := by
  let Z := V × Bool → T
  let Q := ∀ v, Fin (ℓ v + 1) → T
  let H (d : T) : ℂ := compactTorusHeat4 L δ d
  let A (z : Z) (q : Q) := wilsonSectorCutoffDiagramAmplitude4 u m δ cut
    (fun v ↦ z (v, false)) (fun v ↦ z (v, true)) φ ℓ p q
  let D (v : V) (q : Fin (ℓ v + 1) → T) := ∏ j : Fin (ℓ v),
    angledHeatPath4 L (u v) (m v) cut (q j.castSucc - q j.succ)
  let C (q : Q) := (p.map (fun e ↦ physicalUVCovariance4 L φ (q e.1.1 e.1.2 - q e.2.1 e.2.2))).prod
  have hH : Continuous H := Complex.continuous_ofReal.comp (uvCompactTorusHeat4_continuous hδ)
  obtain ⟨bound, hBI, hBd⟩ := wilsonSectorCutoffDiagramAmplitude4_dominated hL u m hu huRe hδ cut hφ hc ℓ p
  have hAC (q : Q) : Continuous (fun z : Z ↦ A z q) := by
    change Continuous (fun z : Z ↦ (∏ v, wilsonChainHeatAmplitude4 L (u v) (m v) δ cut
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
      (wilsonSectorCutoffDiagramAmplitude4_integrable hL u m hu huRe hδ cut (fun v ↦ y (v, false)) (fun v ↦ y (v, true))
        hφ hc ℓ p).aestronglyMeasurable)
    (.of_forall fun y ↦ .of_forall (hBd y)) hBI (.of_forall fun q ↦ (hAC q).continuousAt)

theorem wilsonSectorCutoffConnectedPhysicalWord4_continuous (hL : 1 ≤ L)
    (u m : V → ℂ) (hu : ∀ v, ‖u v‖ = 1) (huRe : ∀ v, 0 < (u v).re) {δ : ℝ} (hδ : 0 < δ) (cut : ℝ)
    {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (root : V) (ℓ : V → ℕ) (w : ∀ v, Fin (ℓ v + 1) → Bool)
    (ord : LinearOrder (UVChainInsertion ℓ)) :
    Continuous (fun z : V × Bool → T ↦
      wilsonSectorCutoffConnectedPhysicalWord4 u m δ cut (fun v ↦ z (v, false)) (fun v ↦ z (v, true)) φ root ℓ w ord) := by
  simp_rw [wilsonSectorCutoffConnectedPhysicalWord4_eq_sum_integrals hL u m hu huRe hδ cut _ _ hφ hc root ℓ w ord]
  exact continuous_finset_sum _ (fun p _ ↦ wilsonSectorCutoffDiagramIntegral4_continuous hL u m hu huRe hδ cut hφ hc ℓ p)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ}

set_option maxHeartbeats 600000 in
theorem wilsonSectorCutoffWhiteEndpointCumulant_continuous (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(T, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
    (u m : V → ℂ) (hu : ∀ v, ‖u v‖ = 1) (huRe : ∀ v, 0 < (u v).re) {δ : ℝ} (hδ : 0 < δ) (cut : ℝ)
    {G Q : V → ℂ[X]} (hG : ∀ v, VanishesBelow 1 (G v)) (hQ : ∀ v, VanishesBelow 2 (Q v))
    (M r : V → ℕ) (root : V) :
    Continuous (wilsonSectorCutoffWhiteEndpointCumulant (P := P) u m hu huRe hδ cut G Q M r A) := by
  have hExpand (y : V × Bool → T) :=
    wilsonSectorCutoffSmoothedCoefficient_cumulant_connected hL W hφ hc hφM hB ξ hξ hVersion A hA u m hu huRe hδ cut
      (fun v ↦ y (v, false)) (fun v ↦ y (v, true)) (fun v ↦ uvArityRightHeatProfile4 hδ (y (v, true)))
      (fun _ _ ↦ rfl) hG hQ M r root
  unfold wilsonSectorCutoffWhiteEndpointCumulant
  simp_rw [hExpand]
  exact continuous_finset_sum _ fun a _ ↦ continuous_const.mul
    (wilsonSectorCutoffConnectedPhysicalWord4_continuous hL u m hu huRe hδ cut hφ hc root
      (fun v ↦ (a v).1) (fun v ↦ (a v).2) (uvInsertionOrder (fun v ↦ (a v).1)))


end PAM4D
