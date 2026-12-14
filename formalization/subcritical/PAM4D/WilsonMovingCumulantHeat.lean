import PAM4D.WilsonCutoffEndpointContinuity
import PAM4D.WilsonMovingEndpointHeat

/-!
# Exact heat transport of all physical Wilson cumulant endpoints
-/

open Function MeasureTheory Finset Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)] {V : Type} [Fintype V]
local notation "T" => PAMTorus L

def wilsonExteriorHeatKernel {I : Type*} [Fintype I] (t : ℝ) (x z : I → T) : ℂ :=
  ∏ j, (compactTorusHeat4 L t (x j - z j) : ℂ)

def wilsonExteriorHeatTransport {I : Type*} [Fintype I] (t : ℝ) (F : (I → T) → ℂ) (x : I → T) : ℂ :=
  ∫ z, wilsonExteriorHeatKernel t x z * F z

private def centerOfChain (ℓ : V → ℕ) (q : ∀ v, Fin (ℓ v + 1) → T) (j : V × Bool) : T :=
  if j.2 then q j.1 (Fin.last (ℓ j.1)) else q j.1 0

private def wilsonInternalDiagram (u : ℂ) (m : V → ℂ) (cut : ℝ) (φ : Coordinates 4 → ℝ)
    (ℓ : V → ℕ) (p : List (UVChainInsertion ℓ × UVChainInsertion ℓ)) (q : ∀ v, Fin (ℓ v + 1) → T) : ℂ :=
  (∏ v, ∏ j : Fin (ℓ v), angledHeatPath4 L u (m v) cut (q v j.castSucc - q v j.succ)) *
    (p.map (fun e ↦ physicalUVCovariance4 L φ (q e.1.1 e.1.2 - q e.2.1 e.2.2))).prod

private theorem wilsonArityDiagramAmplitude4_factor_endpoints (u : ℂ) (m : V → ℂ) (b cut : ℝ)
    (φ : Coordinates 4 → ℝ) (ℓ : V → ℕ) (p : List (UVChainInsertion ℓ × UVChainInsertion ℓ))
    (q : ∀ v, Fin (ℓ v + 1) → T) (z : V × Bool → T) :
    wilsonArityDiagramAmplitude4 u m b cut (fun v ↦ z (v, false)) (fun v ↦ z (v, true)) φ ℓ p q =
      wilsonExteriorHeatKernel b z (centerOfChain ℓ q) * wilsonInternalDiagram u m cut φ ℓ p q := by
  unfold wilsonArityDiagramAmplitude4 wilsonExteriorHeatKernel wilsonInternalDiagram
  rw [Fintype.prod_prod_type, ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro v _
  simp only [Fintype.prod_bool, centerOfChain, Bool.false_eq_true, if_false, if_true,
    wilsonChainHeatAmplitude4]
  ring

private theorem wilsonInternalDiagram_measurable (hL : 1 ≤ L) {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : V → ℂ) (cut : ℝ) {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    (ℓ : V → ℕ) (p : List (UVChainInsertion ℓ × UVChainInsertion ℓ)) :
    Measurable (wilsonInternalDiagram (L := L) u m cut φ ℓ p) := by
  let Q := ∀ v, Fin (ℓ v + 1) → T
  have hq (v : V) (j : Fin (ℓ v + 1)) : Measurable (fun q : Q ↦ q v j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply v)
  have hCov : Measurable (physicalUVCovariance4 L φ) := periodizedMollifierCorrelation_measurable hL
    (Complex.continuous_ofReal.comp hφ) (hcφ.comp_left Complex.ofReal_zero)
  have hP (l : List (UVChainInsertion ℓ × UVChainInsertion ℓ)) :
      Measurable (fun q : Q ↦ (l.map (fun e ↦ physicalUVCovariance4 L φ
        (q e.1.1 e.1.2 - q e.2.1 e.2.2))).prod) := by
    induction l with
    | nil => exact measurable_const
    | cons e l ih => exact (hCov.comp ((hq e.1.1 e.1.2).sub (hq e.2.1 e.2.2))).mul ih
  exact (Finset.measurable_prod _ fun v _ ↦ Finset.measurable_prod _ fun j _ ↦
    (angledHeatPath4_measurable L hu huRe (m v) cut).comp ((hq v j.castSucc).sub (hq v j.succ))).mul (hP p)

omit [Fact (0 < L)] [Fintype V] in
private theorem wilsonChainCenter_measurable (ℓ : V → ℕ) (j : V × Bool) :
    Measurable (fun q : (∀ v, Fin (ℓ v + 1) → T) ↦ centerOfChain ℓ q j) := by
  rcases j with ⟨i, (_ | _)⟩
  · exact (measurable_pi_apply 0).comp (measurable_pi_apply i)
  · exact (measurable_pi_apply (Fin.last (ℓ i))).comp (measurable_pi_apply i)

private theorem wilsonExteriorHeatKernel_semigroup {I : Type*} [Fintype I] {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (x q : I → T) :
    (∫ z, wilsonExteriorHeatKernel a x z * wilsonExteriorHeatKernel b z q) =
      wilsonExteriorHeatKernel (a + b) x q := by
  unfold wilsonExteriorHeatKernel
  simp_rw [← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod I (fun i z ↦ (compactTorusHeat4 L a (x i - z) : ℂ) *
    (compactTorusHeat4 L b (z - q i) : ℂ))]
  simp_rw [← Complex.ofReal_mul, integral_complex_ofReal, compactTorusHeat4_semigroup L ha hb]

set_option maxHeartbeats 600000 in
theorem wilsonArityDiagramIntegral4_heatTransport (hL : 1 ≤ L)
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : V → ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (cut : ℝ) {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    (ℓ : V → ℕ) (p : List (UVChainInsertion ℓ × UVChainInsertion ℓ)) (x : V × Bool → T) :
    wilsonExteriorHeatTransport a (fun z : V × Bool → T ↦
      ∫ q, wilsonArityDiagramAmplitude4 u m b cut (fun v ↦ z (v, false)) (fun v ↦ z (v, true)) φ ℓ p q) x =
      ∫ q, wilsonArityDiagramAmplitude4 u m (a + b) cut
        (fun v ↦ x (v, false)) (fun v ↦ x (v, true)) φ ℓ p q := by
  let Z := V × Bool → T
  let Q := ∀ v, Fin (ℓ v + 1) → T
  let A (t : ℝ) (z : Z) (q : Q) :=
    wilsonArityDiagramAmplitude4 u m t cut (fun v ↦ z (v, false)) (fun v ↦ z (v, true)) φ ℓ p q
  let G (z : Z × Q) := wilsonExteriorHeatKernel a x z.1 * A b z.1 z.2
  have hKernelM (t : ℝ) : Measurable (fun w : Z × Z ↦ wilsonExteriorHeatKernel t w.1 w.2) :=
    Finset.measurable_prod _ fun j _ ↦ Complex.continuous_ofReal.measurable.comp
      ((compactTorusHeat4_measurable L t).comp
        (((measurable_pi_apply j).comp measurable_fst).sub ((measurable_pi_apply j).comp measurable_snd)))
  have hCenter : Measurable (centerOfChain (L := L) ℓ) :=
    measurable_pi_lambda _ fun j ↦ wilsonChainCenter_measurable ℓ j
  have hAM : Measurable (fun w : Z × Q ↦ A b w.1 w.2) := by
    unfold A
    simp_rw [wilsonArityDiagramAmplitude4_factor_endpoints]
    exact ((hKernelM b).comp (measurable_fst.prodMk (hCenter.comp measurable_snd))).mul
      ((wilsonInternalDiagram_measurable hL hu huRe m cut hφ hcφ ℓ p).comp measurable_snd)
  have hGM : Measurable G :=
    ((hKernelM a).comp (measurable_const.prodMk measurable_fst)).mul hAM
  have hK : Continuous (fun z : Z ↦ wilsonExteriorHeatKernel a x z) :=
    continuous_finset_prod _ fun j _ ↦ Complex.continuous_ofReal.comp
      ((uvCompactTorusHeat4_continuous ha).comp (continuous_const.sub (continuous_apply j)))
  let K : C(Z, ℂ) := ⟨fun z ↦ wilsonExteriorHeatKernel a x z, hK⟩
  obtain ⟨B, hBI, hB⟩ := wilsonArityDiagramAmplitude4_dominated hL hu huRe m hb cut hφ hcφ ℓ p
  have hGI : Integrable G ((volume : Measure Z).prod (volume : Measure Q)) := by
    have hBo : Integrable (fun z : Z × Q ↦ B z.2) ((volume : Measure Z).prod (volume : Measure Q)) :=
      by simpa only [one_mul] using (integrable_const (μ := (volume : Measure Z)) (1 : ℝ)).mul_prod hBI
    refine (hBo.const_mul ‖K‖).mono' hGM.aestronglyMeasurable (.of_forall fun z ↦ ?_)
    change ‖wilsonExteriorHeatKernel a x z.1 * A b z.1 z.2‖ ≤ ‖K‖ * B z.2
    rw [norm_mul]
    exact mul_le_mul (K.norm_coe_le_norm _) (hB _ _) (norm_nonneg _) (norm_nonneg _)
  change (∫ z : Z, wilsonExteriorHeatKernel a x z * (∫ q, A b z q)) = ∫ q, A (a + b) x q
  simp_rw [← integral_const_mul]
  change (∫ z : Z, ∫ q : Q, G (z, q)) = _
  rw [integral_integral_swap hGI]
  apply integral_congr_ae
  refine .of_forall fun q ↦ ?_
  change (∫ z, wilsonExteriorHeatKernel a x z * A b z q) = A (a + b) x q
  simp_rw [A, wilsonArityDiagramAmplitude4_factor_endpoints, ← mul_assoc, integral_mul_const,
    wilsonExteriorHeatKernel_semigroup ha hb]

theorem wilsonExteriorHeatTransport_sum {I J : Type*} [Fintype I] (s : Finset J) {a : ℝ}
    (ha : 0 < a) (F : J → (I → T) → ℂ) (hF : ∀ j ∈ s, Continuous (F j)) (x : I → T) :
    wilsonExteriorHeatTransport a (fun z ↦ ∑ j ∈ s, F j z) x =
      ∑ j ∈ s, wilsonExteriorHeatTransport a (F j) x := by
  have hK : Continuous (wilsonExteriorHeatKernel a x) :=
    continuous_finset_prod _ fun j _ ↦ Complex.continuous_ofReal.comp
      ((uvCompactTorusHeat4_continuous ha).comp (continuous_const.sub (continuous_apply j)))
  unfold wilsonExteriorHeatTransport
  simp_rw [Finset.mul_sum]
  exact integral_finset_sum _ fun j hj ↦
    (hK.mul (hF j hj)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem wilsonExteriorHeatTransport_const_mul {I : Type*} [Fintype I] (a : ℝ) (c : ℂ)
    (F : (I → T) → ℂ) (x : I → T) :
    wilsonExteriorHeatTransport a (fun z ↦ c * F z) x = c * wilsonExteriorHeatTransport a F x := by
  unfold wilsonExteriorHeatTransport
  simp only [← integral_const_mul, mul_left_comm c]

theorem wilsonArityConnectedPhysicalWord4_heatTransport (hL : 1 ≤ L)
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : V → ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (cut : ℝ) {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    (root : V) (ℓ : V → ℕ) (w : ∀ v, Fin (ℓ v + 1) → Bool) (ord : LinearOrder (UVChainInsertion ℓ))
    (x : V × Bool → T) :
    wilsonExteriorHeatTransport a (fun z : V × Bool → T ↦
      wilsonArityConnectedPhysicalWord4 u m b cut (fun v ↦ z (v, false)) (fun v ↦ z (v, true)) φ root ℓ w ord) x =
      wilsonArityConnectedPhysicalWord4 u m (a + b) cut (fun v ↦ x (v, false)) (fun v ↦ x (v, true)) φ root ℓ w ord := by
  simp_rw [wilsonArityConnectedPhysicalWord4_eq_sum_integrals hL hu huRe m hb cut _ _ hφ hcφ root ℓ w ord,
    wilsonArityConnectedPhysicalWord4_eq_sum_integrals hL hu huRe m (add_pos ha hb) cut _ _ hφ hcφ root ℓ w ord]
  rw [wilsonExteriorHeatTransport_sum _ ha _ (fun p _ ↦
    wilsonArityDiagramIntegral4_continuous hL hu huRe m hb cut hφ hcφ ℓ p)]
  exact Finset.sum_congr rfl fun p _ ↦ wilsonArityDiagramIntegral4_heatTransport hL hu huRe m ha hb cut hφ hcφ ℓ p x

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ}

set_option maxHeartbeats 600000 in
/-- The actual stochastic coefficient cumulant at the greater smoothing
time is exactly independent heat transport at every surviving endpoint. -/
theorem wilsonWhiteEndpointCumulant_heatTransport (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(T, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : V → ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (cut : ℝ) {G Q : V → ℂ[X]} (hG : ∀ v, VanishesBelow 1 (G v)) (hQ : ∀ v, VanishesBelow 2 (Q v))
    (M r : V → ℕ) (root : V) (x : V × Bool → T) :
    wilsonExteriorHeatTransport a (wilsonWhiteEndpointCumulant (P := P) hu huRe m hb cut G Q M r A) x =
      wilsonWhiteEndpointCumulant (P := P) hu huRe m (add_pos ha hb) cut G Q M r A x := by
  have hExpand {δ : ℝ} (hδ : 0 < δ) (y : V × Bool → T) :=
    wilsonAritySmoothedCoefficient_cumulant_connected hL W hφ hc hφM hB ξ hξ hVersion A hA hu huRe m hδ cut
      (fun v ↦ y (v, false)) (fun v ↦ y (v, true)) (fun v ↦ uvArityRightHeatProfile4 hδ (y (v, true)))
      (fun _ _ ↦ rfl) hG hQ M r root
  have hMeas (f : ∀ v, UVWordIndex (M v)) := wilsonArityConnectedPhysicalWord4_continuous hL hu huRe m hb cut hφ hc root
    (fun v ↦ (f v).1) (fun v ↦ (f v).2) (uvInsertionOrder (fun v ↦ (f v).1))
  unfold wilsonWhiteEndpointCumulant
  simp_rw [hExpand]
  rw [wilsonExteriorHeatTransport_sum _ ha _ (fun f _ ↦ continuous_const.mul (hMeas f))]
  simp_rw [wilsonExteriorHeatTransport_const_mul,
    wilsonArityConnectedPhysicalWord4_heatTransport hL hu huRe m ha hb cut hφ hc root]

end PAM4D
