import PAM4D.WilsonCutoffEndpointStationarity
import PAM4D.WilsonCutoffDiagramSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuity of the smoothed physical endpoint densities
-/

open Function Filter MeasureTheory Finset
open scoped BigOperators Classical ContinuousMap Polynomial Topology

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)] {V : Type} [Fintype V]
local notation "T" => PAMTorus L

local instance wilsonEndpointHaarNegInvariant : (volume : Measure (PAMTorus L)).IsNegInvariant := by
  constructor
  rw [volume_pi]
  exact (measurePreserving_pi (fun _ : Fin 4 ↦ (volume : Measure (AddCircle L)))
    (fun _ : Fin 4 ↦ (volume : Measure (AddCircle L)))
    (fun _ ↦ Measure.measurePreserving_neg (volume : Measure (AddCircle L)))).map_eq

set_option maxHeartbeats 600000 in
/-- The interior propagators may be singular, but they form a fixed
integrable majorant for continuity in all smoothed exterior coordinates. -/
theorem wilsonArityDiagramAmplitude4_dominated (hL : 1 ≤ L)
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : V → ℂ) {δ : ℝ} (hδ : 0 < δ) (cut : ℝ)
    {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (ℓ : V → ℕ) (p : List (UVChainInsertion ℓ × UVChainInsertion ℓ)) :
    ∃ b : (∀ v, Fin (ℓ v + 1) → T) → ℝ, Integrable b ∧
      ∀ (z : V × Bool → T) q, ‖wilsonArityDiagramAmplitude4 u m δ cut
        (fun v ↦ z (v, false)) (fun v ↦ z (v, true)) φ ℓ p q‖ ≤ b q := by
  let Z := V × Bool → T
  let Q := ∀ v, Fin (ℓ v + 1) → T
  let H (d : T) : ℂ := compactTorusHeat4 L δ d
  let A (z : Z) (q : Q) := wilsonArityDiagramAmplitude4 u m δ cut
    (fun v ↦ z (v, false)) (fun v ↦ z (v, true)) φ ℓ p q
  let D (v : V) (q : Fin (ℓ v + 1) → T) := ∏ j : Fin (ℓ v),
    angledHeatPath4 L u (m v) cut (q j.castSucc - q j.succ)
  let C (q : Q) := (p.map (fun e ↦ physicalUVCovariance4 L φ (q e.1.1 e.1.2 - q e.2.1 e.2.2))).prod
  have hH : Continuous H := Complex.continuous_ofReal.comp (uvCompactTorusHeat4_continuous hδ)
  let F : C(T, ℂ) := ⟨H, hH⟩
  let R := ‖F‖
  have hR (d : T) : ‖H d‖ ≤ R := F.norm_coe_le_norm d
  have hR₀ : 0 ≤ R := (norm_nonneg (H 0)).trans (hR 0)
  have hD (v : V) : Integrable (D v) := by
    let K := angledHeatPath4 L u (m v) cut
    have h := (uvOrderedChainKernel_integrable_mass (volume : Measure T) (fun _ ↦ (1 : ℂ)) K
      measurable_const (angledHeatPath4_measurable L hu huRe (m v) cut)
      (integrable_const _) (angledHeatPath4_integrable L hu huRe (m v) cut) (ℓ v) 0).1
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
    have hA (v : V) : ‖wilsonChainHeatAmplitude4 L u (m v) δ cut
        (z (v, false)) (z (v, true)) (ℓ v) (q v)‖ ≤ R * R * ‖D v (q v)‖ := by
      change ‖H (z (v, false) - q v 0) * D v (q v) * H (z (v, true) - q v (Fin.last (ℓ v)))‖ ≤ _
      simp only [norm_mul]
      have h := mul_le_mul (mul_le_mul (hR (z (v, false) - q v 0))
        (le_refl ‖D v (q v)‖) (norm_nonneg _) hR₀)
        (hR (z (v, true) - q v (Fin.last (ℓ v)))) (norm_nonneg _) (mul_nonneg hR₀ (norm_nonneg _))
      exact h.trans_eq (by ring)
    change ‖(∏ v, wilsonChainHeatAmplitude4 L u (m v) δ cut
      (z (v, false)) (z (v, true)) (ℓ v) (q v)) * C q‖ ≤ _
    simp only [norm_mul, norm_prod, bound, ← Finset.card_univ (α := V), ← Finset.prod_const,
      ← Finset.prod_mul_distrib]
    exact mul_le_mul (Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _) (fun v _ ↦ hA v))
      (hC q) (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ by positivity)
  exact ⟨bound, hBI, hBd⟩

set_option maxHeartbeats 600000 in
/-- The interior propagators may be singular, but they form a fixed
integrable majorant for continuity in all smoothed exterior coordinates. -/
theorem wilsonArityDiagramIntegral4_continuous (hL : 1 ≤ L)
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : V → ℂ) {δ : ℝ} (hδ : 0 < δ) (cut : ℝ)
    {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (ℓ : V → ℕ) (p : List (UVChainInsertion ℓ × UVChainInsertion ℓ)) :
    Continuous (fun z : V × Bool → T ↦
      ∫ q, wilsonArityDiagramAmplitude4 u m δ cut (fun v ↦ z (v, false)) (fun v ↦ z (v, true)) φ ℓ p q) := by
  let Z := V × Bool → T
  let Q := ∀ v, Fin (ℓ v + 1) → T
  let H (d : T) : ℂ := compactTorusHeat4 L δ d
  let A (z : Z) (q : Q) := wilsonArityDiagramAmplitude4 u m δ cut
    (fun v ↦ z (v, false)) (fun v ↦ z (v, true)) φ ℓ p q
  let D (v : V) (q : Fin (ℓ v + 1) → T) := ∏ j : Fin (ℓ v),
    angledHeatPath4 L u (m v) cut (q j.castSucc - q j.succ)
  let C (q : Q) := (p.map (fun e ↦ physicalUVCovariance4 L φ (q e.1.1 e.1.2 - q e.2.1 e.2.2))).prod
  have hH : Continuous H := Complex.continuous_ofReal.comp (uvCompactTorusHeat4_continuous hδ)
  obtain ⟨bound, hBI, hBd⟩ := wilsonArityDiagramAmplitude4_dominated hL hu huRe m hδ cut hφ hc ℓ p
  have hAC (q : Q) : Continuous (fun z : Z ↦ A z q) := by
    change Continuous (fun z : Z ↦ (∏ v, wilsonChainHeatAmplitude4 L u (m v) δ cut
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
      (wilsonArityDiagramAmplitude4_integrable hL hu huRe m hδ cut (fun v ↦ y (v, false)) (fun v ↦ y (v, true))
        hφ hc ℓ p).aestronglyMeasurable)
    (.of_forall fun y ↦ .of_forall (hBd y)) hBI (.of_forall fun q ↦ (hAC q).continuousAt)

theorem wilsonArityConnectedPhysicalWord4_continuous (hL : 1 ≤ L)
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : V → ℂ) {δ : ℝ} (hδ : 0 < δ) (cut : ℝ)
    {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (root : V) (ℓ : V → ℕ) (w : ∀ v, Fin (ℓ v + 1) → Bool)
    (ord : LinearOrder (UVChainInsertion ℓ)) :
    Continuous (fun z : V × Bool → T ↦
      wilsonArityConnectedPhysicalWord4 u m δ cut (fun v ↦ z (v, false)) (fun v ↦ z (v, true)) φ root ℓ w ord) := by
  simp_rw [wilsonArityConnectedPhysicalWord4_eq_sum_integrals hL hu huRe m hδ cut _ _ hφ hc root ℓ w ord]
  exact continuous_finset_sum _ (fun p _ ↦ wilsonArityDiagramIntegral4_continuous hL hu huRe m hδ cut hφ hc ℓ p)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ}

set_option maxHeartbeats 600000 in
theorem wilsonWhiteEndpointCumulant_continuous (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(T, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : V → ℂ) {δ : ℝ} (hδ : 0 < δ) (cut : ℝ)
    {G Q : V → ℂ[X]} (hG : ∀ v, VanishesBelow 1 (G v)) (hQ : ∀ v, VanishesBelow 2 (Q v))
    (M r : V → ℕ) (root : V) :
    Continuous (wilsonWhiteEndpointCumulant (P := P) hu huRe m hδ cut G Q M r A) := by
  have hExpand (y : V × Bool → T) :=
    wilsonAritySmoothedCoefficient_cumulant_connected hL W hφ hc hφM hB ξ hξ hVersion A hA hu huRe m hδ cut
      (fun v ↦ y (v, false)) (fun v ↦ y (v, true)) (fun v ↦ uvArityRightHeatProfile4 hδ (y (v, true)))
      (fun _ _ ↦ rfl) hG hQ M r root
  unfold wilsonWhiteEndpointCumulant
  simp_rw [hExpand]
  exact continuous_finset_sum _ fun a _ ↦ continuous_const.mul
    (wilsonArityConnectedPhysicalWord4_continuous hL hu huRe m hδ cut hφ hc root
      (fun v ↦ (a v).1) (fun v ↦ (a v).2) (uvInsertionOrder (fun v ↦ (a v).1)))

end PAM4D
