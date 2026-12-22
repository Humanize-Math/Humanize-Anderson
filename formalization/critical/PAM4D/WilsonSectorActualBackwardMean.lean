import PAM4D.WilsonSectorAnchoredMeanLimit
import PAM4D.WilsonBackwardMean
import PAM4D.WilsonSectorArityCap
import PAM4D.WilsonSectorSourceMeasurable
import PAM4D.WilsonSectorRetainedSource

/-!
# Actual mixed-sector terminal-normalized backward mean estimate
-/

open Filter Function MeasureTheory Polynomial Set
open scoped BigOperators Classical ContinuousMap Polynomial Topology ENNReal Interval

noncomputable section
namespace PAM4D

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

set_option maxHeartbeats 1500000 in
theorem wilsonSectorActualBackwardMean (p : ℕ) {ρ γ δ c a₀ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hγ : 0 < γ) (hδ : 0 < δ)
    (hc : 0 < c) (hc₁ : c ≤ 1) (ha₀ : 0 < a₀) (hSmall : 2 * δ * (Real.exp (2 * γ/a₀)) ^ 2 ≤ c / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℝ} [Fact (0 < L)] {B : ℝ} (hL : 1 ≤ L)
      (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P) {φ : Coordinates 4 → ℝ}
      (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
      (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
      (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
      (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
      (A : Ω → C(PAMTorus L, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
      (hAM : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P)
      {u : ℂ} (hu : ‖u‖ = 1) (huSector : c ≤ u.re) (m : ℂ) (hm : a₀ ≤ (m * u).re)
      (M : ℕ) (g : ℝ) {ε : ℝ} (hε : 0 < ε) (hερ : ε ≤ ρ)
      {A₁ A₂ : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂),
      let T := wilsonSectorFullEnd ε ρ γ a₀
      let K₀ := angledConvolutionResolvent4 L hu (hc.trans_le huSector) m (ha₀.trans_le hm)
      let Q := stochasticNormalizedBarePolynomial A hAM hMom (0 : PAMTorus L) M K₀ g
      let G := monomial 1 (g : ℂ)
      let Y := wilsonSectorLogArityCap (P := P) p (fun _ : Fin 1 ↦ u) (fun _ ↦ m)
        (fun _ ↦ hu) (fun _ ↦ hc.trans_le huSector) (fun _ ↦ ha₀.trans_le hm) hε hδ ρ γ a₀
        (fun _ ↦ G) (fun _ ↦ Q) M A
      let F (n : Fin (M + 1)) := wilsonSectorLogEndpointDensity (P := P) (fun _ : Fin 1 ↦ u) (fun _ ↦ m)
        (fun _ ↦ hu) (fun _ ↦ hc.trans_le huSector) (fun _ ↦ ha₀.trans_le hm) hε hδ ρ γ a₀
        (fun _ ↦ G) (fun _ ↦ Q) (fun _ ↦ M) (fun _ ↦ (n : ℕ)) A
      VanishesBelow 2 Q →
      (∀ v ∈ Ioo 0 T, Y 1 v ≤ ENNReal.ofReal A₁ ∧ Y 2 v ≤ ENNReal.ofReal A₂) →
      ∀ t ∈ Ico 0 T, (∑ n ∈ Finset.univ.filter (fun n : Fin (M + 1) ↦ 0 < (n : ℕ)),
        ‖wilsonLogRadius ε t ^ 2 • ∫ z : Fin 1 → PAMTorus L,
          wilsonEndpointRelativeProfile wilsonMeanEndpointOrder (F n t) z‖) ≤ C * (A₂ + A₁ ^ 2) / 2 := by
  obtain ⟨C,hC,hSrc⟩ := wilsonSectorLogEndpointSource_retained_arity_bound (P := P) p hρ hρ₁ hγ hδ hc hc₁ ha₀ hSmall
  refine ⟨C,hC,?_⟩
  intro L _ B hL W φ hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom u hu huSector m hm M g ε hε hερ A₁ A₂ hA₁ hA₂
    T K₀ Q G Y F hQ hBoot t ht
  let T₀ := PAMTorus L
  let huRe := hc.trans_le huSector
  have hG : VanishesBelow 1 G := fun j hj ↦ coeff_monomial_of_ne _ (Nat.ne_of_gt hj)
  have hm₀ : 0 < (m*u).re := ha₀.trans_le hm
  have hT : 0 < T := by
    dsimp only [T]
    rw [wilsonSectorFullEnd_eq ha₀]
    have h := Real.log_nonneg ((le_div_iff₀ hε).mpr (by simpa using hερ))
    exact add_pos_of_nonneg_of_pos h (by positivity)
  let r := wilsonLogRadius ε
  let S := Finset.univ.filter (fun j : Fin (M + 1) ↦ 0 < (j : ℕ))
  let U (_ : Fin 1) := u
  let Mass (_ : Fin 1) := m
  have hU (_ : Fin 1) := hu
  have hUR (_ : Fin 1) := huRe
  have hMassRe (_ : Fin 1) := hm₀
  let D (n : Fin (M + 1)) := wilsonSectorLogEndpointSource (P := P) U Mass hU hUR hε hδ ρ γ a₀
    (fun _ ↦ G) (fun _ ↦ Q) (fun _ ↦ M) (fun _ ↦ (n : ℕ)) A
  let b (n : Fin (M + 1)) (v : ℝ) := ∫ z : Fin 1 → T₀, wilsonEndpointRelativeProfile wilsonMeanEndpointOrder (F n v) z
  let f (n : Fin (M + 1)) (v : ℝ) := ∫ z : Fin 1 → T₀, wilsonEndpointRelativeProfile wilsonMeanEndpointOrder (D n v) z
  let J := C * (A₂ + A₁ ^ 2)
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hArity (v : ℝ) : aritySpatialScale v 1 = ENNReal.ofReal (v ^ 2) := by norm_num [aritySpatialScale, Real.rpow_two]
  have hnLe (n : Fin (M + 1)) : (n : ℕ) ≤ M := Nat.lt_succ_iff.mp n.isLt
  have hMass (j : Fin (M + 1)) (v : ℝ) (hv : v ∈ Ioo 0 T) :
      ENNReal.ofReal ‖r v ^ 2 • f j v‖ ≤ aritySpatialScale (r v) 1 * endpointAnchoredNorm (r v) p (D j v) := by
    let z := δ*r v^2
    have hz : 0 < z := mul_pos hδ (sq_pos_of_pos (wilsonLogRadius_pos hε v))
    let s := wilsonSectorHeatTime ε ρ γ a₀ v
    have hs : 0 < s := wilsonSectorHeatTime_pos hε hγ ha₀ hv.2
    obtain ⟨_,hC,_⟩ := wilsonSectorStochasticEndpointPath_regular U Mass hU hUR (fun _ ↦ hG) (fun _ ↦ hQ)
      (fun _ ↦ M) (fun _ ↦ (j:ℕ)) (fun _ ↦ hnLe j) hz A hAM hMom
    have hDC : Continuous (fun w : Fin 1 × Bool → T₀ ↦ wilsonSectorStochasticEndpointTangent (P := P)
        U Mass hU hUR (fun _ ↦ G) (fun _ ↦ Q) (fun _ ↦ M) (fun _ ↦ (j:ℕ)) hz A (s,w)) :=
      continuous_iff_continuousOn_univ.mpr (hC.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun w _ ↦ ⟨hs,mem_univ w⟩))
    have hD : Continuous (D j v) := continuous_const.smul hDC
    have hS (y : T₀) (w : Fin 1 × Bool → T₀) : D j v (fun i ↦ y+w i) = D j v w :=
      congrArg (wilsonSectorJacobian ρ γ a₀ s • ·)
        (wilsonSectorStochasticEndpointTangent_stationary hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom
          U Mass hU hUR hz hs (fun _ ↦ hG) (fun _ ↦ hQ) (fun _ ↦ M) (fun _ ↦ (j:ℕ)) (fun _ ↦ hnLe j) 0 y w)
    have h := wilsonEndpointRelativeMass_norm_le wilsonMeanEndpointOrder (wilsonLogRadius_pos hε v) p hD hS
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _), ENNReal.ofReal_mul (sq_nonneg _), ofReal_norm_eq_enorm, hArity]
    exact mul_le_mul_left' h _
  have hAE : ∀ᵐ v ∂((volume : Measure ℝ).restrict (Ioo 0 T)), (∑ j ∈ S, ‖r v ^ 2 • f j v‖) ≤ J := by
    have hCorner : ∀ᵐ v ∂((volume : Measure ℝ).restrict (Ioo 0 T)), v ≠ wilsonShortEnd ε ρ := by
      apply ae_mono Measure.restrict_le_self
      exact ae_iff.mpr (by simp)
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioo 0 T) measurableSet_Ioo, hCorner] with v hv hCorner
    let X (i : Fin 1) (j : ℕ) (x y : T₀) (ω : Ω) :=
      wilsonSmoothedVertexEndpoint (hU i) (hUR i) (Mass i) G Q M j
        (mul_pos hδ (sq_pos_of_pos (wilsonLogRadius_pos hε v))) (wilsonSectorHeatTime ε ρ γ a₀ v) (A ω) x y
    have hX : X = wilsonSectorLogSampleVertex U Mass hU hUR hMassRe hε hδ ρ γ a₀ (fun _ ↦ G) (fun _ ↦ Q) M A v := by
      funext i j x y ω
      exact (wilsonSectorLogSampleVertex_eq_heat U Mass hU hUR hMassRe hε hδ hv.2 (fun _ ↦ G) (fun _ ↦ Q) M A i j x y ω).symm
    have hCap {I : Type} [Fintype I] (root' : I) (f : I → Fin 1) :
        (∑ n ∈ wilsonRetainedSlotDegrees I M,
          wilsonSlotEndpointNorm (P := P) (r v) p X f (fun w ↦ (n w : ℕ))) ≤ Y (Fintype.card I) v := by
      rw [hX]
      exact wilsonSectorLogArityCap_bounds p M hL W hφ hcφ hφM hB ξ hξ hVersion A hA U Mass hU hUR hMassRe
        (fun _ ↦ hG) (fun _ ↦ hQ) hε hδ hv.2 root' f
    have h := hSrc hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom U Mass hU (fun _ ↦ huSector) (fun _ ↦ hm)
      (fun _ ↦ hG) (fun _ ↦ hQ) M hε hv.2 hCorner 0 (fun j ↦ Y j v) hCap
    let d (j : Fin (M + 1)) (_ : Fin 1) := j
    have hd : Function.Injective d := fun j k h ↦ congrFun h 0
    have hSub : S.image d ⊆ wilsonRetainedSlotDegrees (Fin 1) M := by
      intro a ha
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
      simp only [wilsonRetainedSlotDegrees, Finset.mem_filter, Finset.mem_univ, true_and, wilsonSlotTotalDegree,
        Fin.sum_univ_one]
      exact hnLe j
    have hMaj : (∑ j ∈ S, ENNReal.ofReal ‖r v ^ 2 • f j v‖) ≤ ENNReal.ofReal J := by
      calc
        _ ≤ ∑ j ∈ S, aritySpatialScale (r v) 1 * endpointAnchoredNorm (r v) p (D j v) :=
          Finset.sum_le_sum (fun j _ ↦ hMass j v hv)
        _ ≤ ∑ n ∈ wilsonRetainedSlotDegrees (Fin 1) M,
          aritySpatialScale (r v) 1 * endpointAnchoredNorm (r v) p (D (n 0) v) := by
          have hImage : (∑ j ∈ S.image d, aritySpatialScale (r v) 1 * endpointAnchoredNorm (r v) p (D (j 0) v)) =
              ∑ j ∈ S, aritySpatialScale (r v) 1 * endpointAnchoredNorm (r v) p (D j v) :=
            Finset.sum_image (fun _ _ _ _ h ↦ hd h)
          rw [← hImage]
          exact Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ ↦ zero_le _)
        _ ≤ ENNReal.ofReal C * (Y 2 v + Y 1 v * Y 1 v) := by
          have hEq (n : Fin 1 → Fin (M + 1)) : (fun _ : Fin 1 ↦ (n 0 : ℕ)) = fun v ↦ (n v : ℕ) :=
            funext fun v ↦ congrArg (fun q ↦ (n q : ℕ)) (Subsingleton.elim 0 v)
          simpa only [D, hEq, Fintype.card_fin, Nat.cast_one, one_mul, mul_one, Finset.sum_range_one, Nat.choose_zero_right,
            Nat.cast_one, Nat.reduceAdd, Nat.sub_zero] using h
        _ ≤ ENNReal.ofReal J := by
          rw [show J = C * (A₂ + A₁ * A₁) by simp [J, pow_two], ENNReal.ofReal_mul hC,
            ENNReal.ofReal_add hA₂ (mul_nonneg hA₁ hA₁), ENNReal.ofReal_mul hA₁]
          exact mul_le_mul_left' (add_le_add (hBoot v hv).2 (mul_le_mul' (hBoot v hv).1 (hBoot v hv).1)) _
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)] at hMaj
    exact (ENNReal.ofReal_le_ofReal_iff hJ).mp hMaj
  have hIntegr (j : Fin (M + 1)) (hj : j ∈ S) : IntegrableOn (f j) (Ioo 0 T) := by
    let μ := (volume : Measure ℝ).restrict (Ioo 0 T)
    haveI : IsFiniteMeasure μ := ⟨by simp [μ, Measure.restrict_apply, Real.volume_Ioo]⟩
    let clockSpace : Set (ℝ × (Fin 1 × Bool → T₀)) := Ioo 0 T ×ˢ univ
    let Dcut := clockSpace.indicator (uncurry (D j))
    have hDM : Measurable Dcut := wilsonSectorLogEndpointSource_indicator_measurable hL W hφ hcφ hφM hB ξ hξ hVersion A hA
      hAM hMom U Mass hU hUR (fun _ ↦ hG) (fun _ ↦ hQ) (fun _ ↦ M) (fun _ ↦ (j : ℕ))
      (fun _ ↦ hnLe j) hε hγ ha₀ hδ le_rfl (0 : Fin 1)
    let R₀ := Fin 1 → T₀
    let e (z : R₀) := Fin.cons (α := fun _ : Fin 2 ↦ T₀) 0 z ∘ wilsonMeanEndpointOrder.symm
    have he : Measurable e := by
      have hCons : Measurable (fun z : R₀ ↦ Fin.cons (α := fun _ : Fin 2 ↦ T₀) 0 z) := by
        apply measurable_pi_lambda
        intro i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · exact measurable_const
        · exact measurable_pi_apply _
      exact (measurable_pi_lambda _ fun i ↦ measurable_pi_apply (wilsonMeanEndpointOrder.symm i)).comp hCons
    let Fcut (q : ℝ × R₀) := Dcut (q.1,e q.2)
    have hFM : Measurable Fcut := hDM.comp (measurable_fst.prodMk (he.comp measurable_snd))
    let fcut (v : ℝ) := ∫ z : R₀, Fcut (v,z)
    have hFc : Measurable fcut := hFM.stronglyMeasurable.integral_prod_right'.measurable
    have hEq {v : ℝ} (hv : v ∈ Ioo 0 T) : fcut v = f j v :=
      integral_congr_ae (.of_forall fun z ↦ indicator_of_mem (show (v,e z) ∈ clockSpace from ⟨hv,mem_univ _⟩) _)
    have hAEq : fcut =ᵐ[μ] f j := (ae_restrict_mem measurableSet_Ioo).mono fun _ hv ↦ hEq hv
    refine (integrable_const (J / ε ^ 2)).mono' (hFc.aestronglyMeasurable.congr hAEq) ?_
    filter_upwards [hAE, ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioo 0 T) measurableSet_Ioo] with v hv hv'
    have hOne := (Finset.single_le_sum (f := fun n ↦ ‖r v ^ 2 • f n v‖) (fun _ _ ↦ norm_nonneg _) hj).trans hv
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)] at hOne
    have hR : ε ≤ r v := le_mul_of_one_le_right hε.le (Real.one_le_exp_iff.mpr hv'.1.le)
    exact (le_div_iff₀ (sq_pos_of_pos hε)).mpr ((mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hε.le hR 2) (norm_nonneg _)).trans hOne |> fun h ↦ by rwa [mul_comm] at h)
  have hEvol (j : Fin (M + 1)) (_ : j ∈ S) (v : ℝ) (hv : v ∈ Ioo 0 T) : b j v = b j 0 + ∫ s in Ioo 0 v, f j s :=
    wilsonSectorLogEndpointDensity_relativeMass_duhamel hL wilsonMeanEndpointOrder W hφ hcφ hφM hB ξ hξ hVersion
      A hA hAM hMom U Mass hU hUR hMassRe (fun _ ↦ hG) (fun _ ↦ hQ) (fun _ ↦ M) (fun _ ↦ (j : ℕ))
      (fun _ ↦ hnLe j) hε hρ hγ ha₀ hδ hερ hv.1 hv.2 0
  have hTerm (j : Fin (M + 1)) (hj : j ∈ S) : Tendsto (b j) (𝓝[<] T) (𝓝 0) :=
    wilsonSectorNormalizedAnchoredMean_tendsto_terminal_zero hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom
      hu huRe m hm₀ M j (hnLe j) (Finset.mem_filter.mp hj).2 g (ρ := ρ) hε hγ ha₀ hδ hQ
  exact wilsonMean_backward_norm_sum_le S hT hJ b f hIntegr hEvol hTerm hAE ht

end PAM4D
