import PAM4D.WilsonCutoffCoefficients

/-!
# Complete spatial stationarity of the actual smoothed cumulants
-/

open Function MeasureTheory Finset
open scoped BigOperators Classical ContinuousMap Polynomial

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)] {V : Type} [Fintype V]
local notation "T" => PAMTorus L

theorem wilsonChainHeatAmplitude4_translate (u m : ℂ) (δ cut : ℝ)
    (x z b : T) (n : ℕ) (q : Fin (n + 1) → T) :
    wilsonChainHeatAmplitude4 L u m δ cut (b + x) (b + z) n (fun j ↦ b + q j) =
      wilsonChainHeatAmplitude4 L u m δ cut x z n q := by
  simp only [wilsonChainHeatAmplitude4, add_sub_add_left_eq_sub]

private theorem chainTranslate_preserving (ℓ : V → ℕ) (b : T) :
    MeasurePreserving (MeasurableEquiv.addLeft (fun v (_ : Fin (ℓ v + 1)) ↦ b)) :=
  volume_preserving_pi (fun _ ↦ volume_preserving_pi (fun _ ↦
    measurePreserving_add_left (volume : Measure T) b))

/-- Every connected multilabel Wick profile is invariant under simultaneous
translation of every exterior endpoint. Internal coordinates are changed
in the full dependent Haar product and all edge differences are preserved. -/
theorem wilsonArityConnectedPhysicalWord4_stationary
    (u : ℂ) (m : V → ℂ) (δ cut : ℝ) (x z : V → T) (φ : Coordinates 4 → ℝ)
    (root : V) (ℓ : V → ℕ) (w : ∀ v, Fin (ℓ v + 1) → Bool)
    (ord : LinearOrder (UVChainInsertion ℓ)) (b : T) :
    wilsonArityConnectedPhysicalWord4 u m δ cut (fun v ↦ b + x v) (fun v ↦ b + z v) φ root ℓ w ord =
      wilsonArityConnectedPhysicalWord4 u m δ cut x z φ root ℓ w ord := by
  unfold wilsonArityConnectedPhysicalWord4
  dsimp only
  rw [← (chainTranslate_preserving ℓ b).integral_comp']
  apply integral_congr_ae
  refine .of_forall fun q ↦ ?_
  change ((∏ v, wilsonChainHeatAmplitude4 L u (m v) δ cut (b + x v) (b + z v) (ℓ v)
      (fun j ↦ b + q v j)) *
    ∑ p ∈ (diagramWickMatchingLists (uvOrderedFamilyGaussianPositions ℓ w)).filter
        (fun p ↦ ∀ v, UVReach (diagramWickProjectedEdges Sigma.fst p) root v),
      (p.map (fun e ↦ physicalUVCovariance4 L φ ((b + q e.1.1 e.1.2) - (b + q e.2.1 e.2.2)))).prod) = _
  simp only [wilsonChainHeatAmplitude4_translate, add_sub_add_left_eq_sub]

theorem wilsonArityConnectedPhysicalWord4_measurable (hL : 1 ≤ L)
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : V → ℂ) (δ cut : ℝ)
    {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (root : V) (ℓ : V → ℕ) (w : ∀ v, Fin (ℓ v + 1) → Bool)
    (ord : LinearOrder (UVChainInsertion ℓ)) :
    Measurable (fun z : V × Bool → T ↦
      wilsonArityConnectedPhysicalWord4 u m δ cut (fun v ↦ z (v, false)) (fun v ↦ z (v, true)) φ root ℓ w ord) := by
  let Z := V × Bool → T
  let Q := ∀ v, Fin (ℓ v + 1) → T
  let H (d : T) : ℂ := compactTorusHeat4 L δ d
  letI := ord
  have hH : Measurable H := Complex.continuous_ofReal.measurable.comp (compactTorusHeat4_measurable L δ)
  have hz (v : V) (d : Bool) : Measurable (fun p : Z × Q ↦ p.1 (v, d)) :=
    (measurable_pi_apply (v, d)).comp measurable_fst
  have hq (v : V) (j : Fin (ℓ v + 1)) : Measurable (fun p : Z × Q ↦ p.2 v j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply v).comp measurable_snd)
  have hAmp (v : V) : Measurable (fun p : Z × Q ↦ wilsonChainHeatAmplitude4 L u (m v) δ cut
      (p.1 (v, false)) (p.1 (v, true)) (ℓ v) (p.2 v)) := by
    change Measurable (fun p : Z × Q ↦
      (H (p.1 (v, false) - p.2 v 0) * ∏ j : Fin (ℓ v),
        angledHeatPath4 L u (m v) cut (p.2 v j.castSucc - p.2 v j.succ)) *
          H (p.1 (v, true) - p.2 v (Fin.last (ℓ v))))
    exact ((hH.comp ((hz v false).sub (hq v 0))).mul (Finset.measurable_prod _ fun j _ ↦
      (angledHeatPath4_measurable L hu huRe (m v) cut).comp ((hq v j.castSucc).sub (hq v j.succ)))).mul
      (hH.comp ((hz v true).sub (hq v (Fin.last (ℓ v)))))
  have hCov : Measurable (physicalUVCovariance4 L φ) := periodizedMollifierCorrelation_measurable hL
    (Complex.continuous_ofReal.comp hφ) (hc.comp_left Complex.ofReal_zero)
  have hPair (es : List (UVChainInsertion ℓ × UVChainInsertion ℓ)) :
      Measurable (fun p : Z × Q ↦
        (es.map (fun e ↦ physicalUVCovariance4 L φ (p.2 e.1.1 e.1.2 - p.2 e.2.1 e.2.2))).prod) := by
    induction es with
    | nil => exact measurable_const
    | cons e es hEs =>
        exact (hCov.comp ((hq e.1.1 e.1.2).sub (hq e.2.1 e.2.2))).mul hEs
  have hM : Measurable (fun p : Z × Q ↦
      (∏ v, wilsonChainHeatAmplitude4 L u (m v) δ cut (p.1 (v, false)) (p.1 (v, true)) (ℓ v) (p.2 v)) *
        ∑ es ∈ (diagramWickMatchingLists (uvOrderedFamilyGaussianPositions ℓ w)).filter
          (fun es ↦ ∀ v, UVReach (diagramWickProjectedEdges Sigma.fst es) root v),
            (es.map (fun e ↦ physicalUVCovariance4 L φ (p.2 e.1.1 e.1.2 - p.2 e.2.1 e.2.2))).prod) :=
    (Finset.measurable_prod _ fun v _ ↦ hAmp v).mul (Finset.measurable_sum _ fun es _ ↦ hPair es)
  exact (hM.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Q))).measurable

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ}

/-- The stationary density defined on the actual continuous sample,
evaluated at all exterior endpoints before taking an anchored slice. -/
def wilsonWhiteEndpointCumulant
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : V → ℂ)
    {δ : ℝ} (hδ : 0 < δ) (cut : ℝ) (G Q : V → ℂ[X]) (M r : V → ℕ)
    (A : Ω → C(T, ℂ)) (z : V × Bool → T) : ℂ :=
  uvOrderedCumulant P (fun v ω ↦ wilsonAritySmoothedCoefficient4 hδ hu huRe (m v) cut
    (G v) (Q v) (M v) (r v) (A ω) (uvArityRightHeatProfile4 hδ (z (v, true))) (z (v, false)))

set_option maxHeartbeats 600000 in
/-- The all-arity stochastic coefficient has the stationarity required
by the complete anchored Haar source bounds. -/
theorem wilsonWhiteEndpointCumulant_stationary (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(T, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : V → ℂ) {δ : ℝ} (hδ : 0 < δ) (cut : ℝ)
    {G Q : V → ℂ[X]} (hG : ∀ v, VanishesBelow 1 (G v)) (hQ : ∀ v, VanishesBelow 2 (Q v))
    (M r : V → ℕ) (root : V) (b : T) (z : V × Bool → T) :
    wilsonWhiteEndpointCumulant (P := P) hu huRe m hδ cut G Q M r A (fun e ↦ b + z e) =
      wilsonWhiteEndpointCumulant (P := P) hu huRe m hδ cut G Q M r A z := by
  have hExpand (y : V × Bool → T) :=
    wilsonAritySmoothedCoefficient_cumulant_connected hL W hφ hc hφM hB ξ hξ hVersion A hA hu huRe m hδ cut
      (fun v ↦ y (v, false)) (fun v ↦ y (v, true)) (fun v ↦ uvArityRightHeatProfile4 hδ (y (v, true)))
      (fun _ _ ↦ rfl) hG hQ M r root
  unfold wilsonWhiteEndpointCumulant
  rw [hExpand (fun e ↦ b + z e), hExpand z]
  apply Finset.sum_congr rfl
  intro a ha
  rw [wilsonArityConnectedPhysicalWord4_stationary]

set_option maxHeartbeats 600000 in
theorem wilsonWhiteEndpointCumulant_measurable (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(T, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : V → ℂ) {δ : ℝ} (hδ : 0 < δ) (cut : ℝ)
    {G Q : V → ℂ[X]} (hG : ∀ v, VanishesBelow 1 (G v)) (hQ : ∀ v, VanishesBelow 2 (Q v))
    (M r : V → ℕ) (root : V) :
    Measurable (wilsonWhiteEndpointCumulant (P := P) hu huRe m hδ cut G Q M r A) := by
  have hExpand (y : V × Bool → T) :=
    wilsonAritySmoothedCoefficient_cumulant_connected hL W hφ hc hφM hB ξ hξ hVersion A hA hu huRe m hδ cut
      (fun v ↦ y (v, false)) (fun v ↦ y (v, true)) (fun v ↦ uvArityRightHeatProfile4 hδ (y (v, true)))
      (fun _ _ ↦ rfl) hG hQ M r root
  unfold wilsonWhiteEndpointCumulant
  simp_rw [hExpand]
  exact Finset.measurable_sum _ fun a _ ↦ measurable_const.mul
    (wilsonArityConnectedPhysicalWord4_measurable hL hu huRe m δ cut hφ hc root
      (fun v ↦ (a v).1) (fun v ↦ (a v).2) (uvInsertionOrder (fun v ↦ (a v).1)))

end PAM4D
