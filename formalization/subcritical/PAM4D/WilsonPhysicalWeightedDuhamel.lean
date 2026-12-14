import PAM4D.WilsonDuhamelSymmetry
import PAM4D.WilsonTransportReindex

/-!
# Weighted Duhamel bound for the actual higher-arity trajectories
-/

open Function MeasureTheory Polynomial Set
open scoped Classical ContinuousMap Polynomial Topology ENNReal

noncomputable section
namespace PAM4D

variable {Ω : Type*} {V : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype V]
  {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local notation "Z" => (V × Bool → PAMTorus L)

set_option maxHeartbeats 850000 in
theorem wilsonLogEndpointDensity_continuous_stationary_even (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    {B : ℝ} (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(T, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : V → ℂ)
    {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    (M n : V → ℕ) {ε ρ γ δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (root : V) (v : ℝ) :
    let F := wilsonLogEndpointDensity (P := P) hu huRe m G Q M n (ρ := ρ) (γ := γ) hε hδ A v
    Continuous F ∧ (∀ a z, F (fun j ↦ a + z j) = F z) ∧ (∀ z, F (-z) = F z) := by
  let θ := δ * wilsonLogRadius ε v ^ 2
  have hθ : 0 < θ := mul_pos hδ (pow_pos (wilsonLogRadius_pos hε v) 2)
  intro F
  have hEq : F = wilsonWhiteEndpointCumulant (P := P) hu huRe m hθ (wilsonHeatTime ε ρ γ v) G Q M n A :=
    funext (wilsonStochasticEndpointPath_eq_white hu huRe m G Q M n hθ A (wilsonHeatTime ε ρ γ v))
  rw [hEq]
  exact ⟨wilsonWhiteEndpointCumulant_continuous hL W hφ hcφ hφM hB ξ hξ hVersion A hA hu huRe
    m hθ (wilsonHeatTime ε ρ γ v) hG hQ M n root,
    wilsonWhiteEndpointCumulant_stationary hL W hφ hcφ hφM hB ξ hξ hVersion A hA hu huRe
      m hθ (wilsonHeatTime ε ρ γ v) hG hQ M n root,
    wilsonWhiteEndpointCumulant_even hL W hφ hcφ hφM hB ξ hξ hVersion A hA hu huRe
      m hθ (wilsonHeatTime ε ρ γ v) hG hQ M n root⟩

set_option maxHeartbeats 850000 in
theorem wilsonLogEndpointSource_continuous_stationary_even (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    {B : ℝ} (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(T, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
    (hAM : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P)
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : V → ℂ)
    {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    (M n : V → ℕ) (hn : ∀ i, n i ≤ M i) {ε ρ γ δ v : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (hδ : 0 < δ) (hv : v < wilsonFullEnd ε ρ γ) (root : V) :
    let D := wilsonLogEndpointSource (P := P) hu huRe m G Q M n (ρ := ρ) (γ := γ) hε hδ A v
    Continuous D ∧ (∀ a z, D (fun j ↦ a + z j) = D z) ∧ (∀ z, D (-z) = D z) := by
  let θ := δ * wilsonLogRadius ε v ^ 2
  have hθ : 0 < θ := mul_pos hδ (pow_pos (wilsonLogRadius_pos hε v) 2)
  have hs := wilsonHeatTime_pos hε hγ hv
  let D := wilsonStochasticEndpointTangent (P := P) hu huRe m G Q M n hθ A
  obtain ⟨_, hC, _⟩ := wilsonStochasticEndpointPath_regular hu huRe m hG hQ M n hn hθ A hAM hMom
  have hDC : Continuous (fun z : Z ↦ D (wilsonHeatTime ε ρ γ v, z)) := by
    apply continuous_iff_continuousOn_univ.mpr
    exact hC.comp (continuous_const.prodMk continuous_id).continuousOn (fun z _ ↦ ⟨hs, mem_univ z⟩)
  obtain ⟨hDS, hDE⟩ := wilsonStochasticEndpointTangent_stationary_even hL W hφ hcφ hφM hB ξ hξ hVersion A hA
    hAM hMom hu huRe m hG hQ M n hn hθ hs root
  exact ⟨continuous_const.smul hDC, fun a z ↦ congrArg (_ • ·) (hDS a z),
    fun z ↦ congrArg (_ • ·) (hDE z)⟩

omit [Fact (0 < L)] in
theorem wilsonRelativeAnchor_continuous {n : ℕ} :
    Continuous (Fin.cons (α := fun _ : Fin (n + 1) ↦ T) 0) := by
  apply continuous_pi
  intro j
  refine Fin.cases ?_ (fun j ↦ ?_) j
  · simpa only [Fin.cons_zero] using continuous_const
  · simpa only [Fin.cons_succ] using continuous_apply j

set_option maxHeartbeats 950000 in
/-- The higher-arity moving-radius Duhamel comparison for the actual
white-noise trajectory, in its complete anchored endpoint norms. -/
theorem wilsonLogEndpointDensity_weighted_duhamel_high {p : ℕ} (hp : 2 ≤ p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {V : Type} [Fintype V] {L : ℝ} [Fact (0 < L)] {k : ℕ}, 3 ≤ k →
      ∀ (e : Fin ((2 * k - 1) + 1) ≃ V × Bool) (hL : 1 ≤ L)
      (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P) {φ : Coordinates 4 → ℝ}
      (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
      {B : ℝ} (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
      (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
      (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
      (A : Ω → C(PAMTorus L, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
      (hAM : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P)
      {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : V → ℂ)
      {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
      (M n : V → ℕ) (hn : ∀ i, n i ≤ M i) {ε ρ γ t : ℝ}
      (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 < γ) (hερ : ε ≤ ρ)
      (ht₀ : 0 < t) (ht : t < wilsonFullEnd ε ρ γ) (root : V),
      let r := wilsonLogRadius ε
      let F := wilsonLogEndpointDensity (P := P) hu huRe m G Q M n (ρ := ρ) (γ := γ) hε hδ A
      let D := wilsonLogEndpointSource (P := P) hu huRe m G Q M n (ρ := ρ) (γ := γ) hε hδ A
      aritySpatialScale (r t) k * endpointAnchoredNorm (r t) p (F t) ≤
        ENNReal.ofReal (C * arityKernel p k t) * (aritySpatialScale ε k * endpointAnchoredNorm ε p (F 0)) +
        ∫⁻ v in Ioo 0 t, ENNReal.ofReal (C * arityKernel p k (t - v)) *
          (aritySpatialScale (r v) k * endpointAnchoredNorm (r v) p (D v)) := by
  obtain ⟨C, hC, hBound⟩ := wilsonChannel_duhamel hp hδ
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ V _ L _ k hk e hL W φ hφ hcφ B hφM hB ξ hξ hVersion A hA hAM hMom u hu huRe m G Q hG hQ M n hn
    ε ρ γ t hε hρ hγ hερ ht₀ ht root r F D
  let I := Fin ((2 * k - 1) + 1)
  let R (q : I → PAMTorus L) : (V × Bool → PAMTorus L) := q ∘ e.symm
  have hR : Continuous R := continuous_pi fun i ↦ continuous_apply (e.symm i)
  have hRM : Measurable R := measurable_pi_lambda _ fun i ↦ measurable_pi_apply (e.symm i)
  let F' (v : ℝ) (q : I → PAMTorus L) := F v (R q)
  let D' (v : ℝ) (q : I → PAMTorus L) := D v (R q)
  let f₀ (z : Fin (2 * k - 1) → PAMTorus L) := F' 0 (Fin.cons 0 z)
  let d (v : ℝ) (z : Fin (2 * k - 1) → PAMTorus L) := D' v (Fin.cons 0 z)
  have hF (v : ℝ) : Continuous (F v) ∧ ∀ a z, F v (fun j ↦ a + z j) = F v z :=
    let h := wilsonLogEndpointDensity_continuous_stationary_even hL W hφ hcφ hφM hB ξ hξ hVersion A hA
      hu huRe m hG hQ M n (ρ := ρ) (γ := γ) hε hδ root v
    ⟨h.1, h.2.1⟩
  have hD (v : ℝ) (hv : v < t) : Continuous (D v) ∧ ∀ a z, D v (fun j ↦ a + z j) = D v z :=
    let h := wilsonLogEndpointSource_continuous_stationary_even hL W hφ hcφ hφM hB ξ hξ hVersion A hA
      hAM hMom hu huRe m hG hQ M n hn hε hγ hδ (hv.trans ht) root
    ⟨h.1, h.2.1⟩
  have hLiftF : wilsonRelativeLift f₀ = F' 0 :=
    wilsonRelativeLift_of_stationary (F' 0) (fun a z ↦ (hF 0).2 a (R z))
  have hLiftD (v : ℝ) (hv : v < t) : wilsonRelativeLift (d v) = D' v :=
    wilsonRelativeLift_of_stationary (D' v) (fun a z ↦ (hD v hv).2 a (R z))
  have hf₀ : Continuous f₀ := (hF 0).1.comp (hR.comp wilsonRelativeAnchor_continuous)
  have hd (v : ℝ) (hv : v < t) : Continuous (d v) :=
    (hD v hv).1.comp (hR.comp wilsonRelativeAnchor_continuous)
  let a (v : ℝ) := δ * (r t ^ 2 - r v ^ 2)
  let Y (q : ℝ × (I → PAMTorus L)) := wilsonExteriorHeatTransport (a q.1) (wilsonRelativeLift (d q.1)) q.2
  let Y₀ (q : ℝ × (V × Bool → PAMTorus L)) := wilsonExteriorHeatTransport (a q.1) (D q.1) q.2
  have hY_Eq (v : ℝ) (hv : v < t) (z : I → PAMTorus L) : Y (v,z) = Y₀ (v, R z) := by
    change wilsonExteriorHeatTransport (a v) (wilsonRelativeLift (d v)) z = _
    rw [hLiftD v hv]
    exact wilsonExteriorHeatTransport_reindex e (a v) (D v) z
  have hYM₀ : Measurable ((Ioo 0 t ×ˢ (univ : Set (V × Bool → PAMTorus L))).indicator Y₀) :=
    wilsonLogEndpointTransportedSource_measurable hL W hφ hcφ hφM hB ξ hξ hVersion A hA
      hAM hMom hu huRe m hG hQ M n hn hε hγ hδ ht root
  have hYM : Measurable ((Ioo 0 t ×ˢ (univ : Set (I → PAMTorus L))).indicator Y) := by
    have hMap : Measurable (fun q : ℝ × (I → PAMTorus L) ↦ (q.1, R q.2)) :=
      measurable_fst.prodMk (hRM.comp measurable_snd)
    have hEq : (Ioo 0 t ×ˢ (univ : Set (I → PAMTorus L))).indicator Y =
        (fun q : ℝ × (I → PAMTorus L) ↦ (Ioo 0 t ×ˢ univ).indicator Y₀ (q.1, R q.2)) := by
      funext q
      by_cases hq : q.1 ∈ Ioo 0 t
      · have hqL : q ∈ Ioo 0 t ×ˢ (univ : Set (I → PAMTorus L)) := ⟨hq, mem_univ _⟩
        have hqR : (q.1, R q.2) ∈ Ioo 0 t ×ˢ (univ : Set (V × Bool → PAMTorus L)) := ⟨hq, mem_univ _⟩
        rw [indicator_of_mem hqL, indicator_of_mem hqR]
        exact hY_Eq q.1 hq.2 q.2
      · have hqL : q ∉ Ioo 0 t ×ˢ (univ : Set (I → PAMTorus L)) := fun h ↦ hq h.1
        have hqR : (q.1, R q.2) ∉ Ioo 0 t ×ˢ (univ : Set (V × Bool → PAMTorus L)) := fun h ↦ hq h.1
        rw [indicator_of_not_mem hqL, indicator_of_not_mem hqR]
    rw [hEq]
    exact hYM₀.comp hMap
  have hFTC (z : I → PAMTorus L) : F' t z = wilsonExteriorHeatTransport (δ * (r t ^ 2 - ε ^ 2))
      (wilsonRelativeLift f₀) z + ∫ v in Ioo 0 t, Y (v, z) := by
    have h := wilsonLogEndpointDensity_duhamel hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom hu huRe
      m hG hQ M n hn hε hρ hγ hδ hερ ht₀ ht root (R z)
    change F t (R z) = wilsonExteriorHeatTransport (a 0) (F 0) (R z) + ∫ v in Ioo 0 t, Y₀ (v, R z) at h
    change F t (R z) = _
    rw [h, hLiftF, show δ * (r t ^ 2 - ε ^ 2) = a 0 by simp [a, r, wilsonLogRadius]]
    rw [show wilsonExteriorHeatTransport (a 0) (F' 0) z = wilsonExteriorHeatTransport (a 0) (F 0) (R z) by
      exact wilsonExteriorHeatTransport_reindex e (a 0) (F 0) z]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioo (fun v hv ↦ (hY_Eq v hv.2 z).symm)
  have hCh := hBound (k := k) (by omega) hε ht₀ f₀ d (F' t) hf₀.measurable hf₀
    (fun h ↦ (not_lt_of_ge hk h).elim) (fun h ↦ (not_lt_of_ge hk h).elim)
    (fun v hv ↦ ⟨(hd v hv.2).measurable, hd v hv.2, fun h ↦ (not_lt_of_ge hk h).elim,
      fun h ↦ (not_lt_of_ge hk h).elim⟩) hYM hFTC
  have hNormF (v : ℝ) (s : ℝ) : endpointAnchoredNorm s p (F' v) = endpointAnchoredNorm s p (F v) :=
    endpointAnchoredNorm_reindex 0 e s p (F v) (hF v).1.measurable (hF v).2
  have hNormD (v : ℝ) (hv : v < t) : endpointAnchoredNorm (r v) p (D' v) = endpointAnchoredNorm (r v) p (D v) :=
    endpointAnchoredNorm_reindex 0 e (r v) p (D v) (hD v hv).1.measurable (hD v hv).2
  have hK (v : ℝ) : wilsonChannelKernel p k v = arityKernel p k v := by
    simp [wilsonChannelKernel, show k ≠ 1 by omega, show k ≠ 2 by omega]
  simp only [hLiftF, hNormF, hK] at hCh
  refine hCh.trans_eq (congrArg (_ + ·) (lintegral_congr_ae ?_))
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioo 0 t) measurableSet_Ioo] with v hv
  rw [hLiftD v hv.2, hNormD v hv.2]

end PAM4D
