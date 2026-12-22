import PAM4D.WilsonActualHighVolterra
import PAM4D.WilsonSectorArityCap
import PAM4D.WilsonSectorRetainedVolterra
import PAM4D.WilsonSectorRetainedSource

/-!
# Actual independent-ray higher-arity numerical Volterra inequality
-/

open Function MeasureTheory Polynomial Set
open scoped BigOperators Classical ContinuousMap Polynomial Topology ENNReal Interval

noncomputable section
namespace PAM4D

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

set_option maxHeartbeats 1600000 in
theorem wilsonSectorActualHighVolterra {p : ℕ} (hp : 2 ≤ p) {ρ γ δ c a₀ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hγ : 0 < γ) (hδ : 0 < δ)
    (hc : 0 < c) (hc₁ : c ≤ 1) (ha₀ : 0 < a₀) (hSmall : 2 * δ * (Real.exp (2 * γ/a₀)) ^ 2 ≤ c / 2) :
    ∃ C₀ C₁ : ℝ, 1 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ {V : Type} [Fintype V] [Nonempty V] {L : ℝ} [Fact (0 < L)]
      {B : ℝ} (hL : 1 ≤ L) (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P) {φ : Coordinates 4 → ℝ}
      (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
      (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
      (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
      (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
      (A : Ω → C(PAMTorus L, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
      (hAM : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P)
      (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huSector : ∀ i, c ≤ (u i).re) (hm : ∀ i, a₀ ≤ (m i*u i).re)
      {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
      (M : ℕ) {ε T : ℝ} (hε : 0 < ε) (hερ : ε ≤ ρ) (hT₀ : 0 ≤ T) (hT : T < wilsonSectorFullEnd ε ρ γ a₀),
      let Y := wilsonSectorLogArityCap (Ω := Ω) (V := V) (L := L) (P := P) p u m hu
        (fun i ↦ hc.trans_le (huSector i)) (fun i ↦ ha₀.trans_le (hm i)) hε hδ ρ γ a₀ G Q M A
      let X (k : ℕ) (v : ℝ) := (Y k (wilsonClipClock T v)).toReal
      let F (k : ℕ) (v : ℝ) := C₁ * wilsonSourcePolynomial (fun j ↦ X j v) k
      (∀ j, Continuous (X j) ∧ Continuous (F j)) ∧
        ∀ {k : ℕ}, 3 ≤ k → ∀ t ∈ Icc 0 T,
          X k t ≤ C₀ * X k 0 + ∫ s in (0 : ℝ)..t, arityKernel p k s * F k (t - s) := by
  obtain ⟨C, hC, hV⟩ := wilsonSectorRetainedSlotDegrees_high_volterra hp hδ
  obtain ⟨D, hD, hSrc⟩ := wilsonSectorLogEndpointSource_retained_arity_bound (P := P) p hρ hρ₁ hγ hδ hc hc₁ ha₀ hSmall
  let C₀ := 1 + C * Real.exp (3 * (p : ℝ) ^ 2)
  let C₁ := C * D
  have hC₀ : 1 ≤ C₀ := le_add_of_nonneg_right (by positivity)
  have hC₁ : 0 ≤ C₁ := mul_nonneg hC hD
  refine ⟨C₀, C₁, hC₀, hC₁, ?_⟩
  intro V _ _ L _ B hL W φ hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom u m hu huSector hm G Q hG hQ M ε T
    hε hερ hT₀ hT Y X F
  have huRe (i : V) := hc.trans_le (huSector i)
  have hm₀ (i : V) := ha₀.trans_le (hm i)
  have hY (k : ℕ) : ContinuousOn (fun v ↦ (Y k v).toReal) (Icc 0 T) ∧ ∀ v ∈ Icc 0 T, Y k v ≠ ⊤ := by
    by_cases hk : k = 0
    · subst k
      simp only [Y, wilsonSectorLogArityCap_zero, ENNReal.toReal_zero, ENNReal.zero_ne_top, implies_true, and_true]
      exact ⟨continuousOn_const, fun _ _ ↦ ENNReal.zero_ne_top⟩
    · have h := wilsonSectorLogArityCap_real_regular p M k ⟨0,Nat.pos_of_ne_zero hk⟩ hL W hφ hcφ
        hφM hB ξ hξ hVersion A hA hAM hMom u m hu huRe hm₀ hG hQ hε hδ hρ hγ ha₀ hερ
      exact ⟨h.1.mono fun v hv ↦ ⟨hv.1,hv.2.trans hT.le⟩,
        fun v hv ↦ h.2 v ⟨hv.1,hv.2.trans hT.le⟩⟩
  have hXC (k : ℕ) : Continuous (X k) := by
    change Continuous ((fun v : ℝ ↦ (Y k v).toReal) ∘ wilsonClipClock T)
    exact ContinuousOn.comp_continuous (hY k).1 (wilsonClipClock_continuous T) (wilsonClipClock_mem hT₀)
  have hFC (k : ℕ) : Continuous (F k) := continuous_const.mul (wilsonSourcePolynomial_continuous X hXC k)
  refine ⟨fun k ↦ ⟨hXC k, hFC k⟩, ?_⟩
  intro k hk t ht
  have hX₀ (k : ℕ) (v : ℝ) : 0 ≤ X k v := ENNReal.toReal_nonneg
  by_cases ht₀ : t = 0
  · subst t
    simpa only [intervalIntegral.integral_same, add_zero] using le_mul_of_one_le_left (hX₀ k 0) hC₀
  have htPos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht₀)
  let root : Fin k := ⟨0, by omega⟩
  let e : Fin ((2 * k - 1) + 1) ≃ Fin k × Bool :=
    (finCongr (show (2 * k - 1) + 1 = Fintype.card (Fin k × Bool) by
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega)).trans (Fintype.equivFin _).symm
  have hYdef {v : ℝ} (hv : v ∈ Icc 0 T) (j : ℕ) : Y j v = ENNReal.ofReal (X j v) := by
    change Y j v = ENNReal.ofReal ((Y j (wilsonClipClock T v)).toReal)
    rw [wilsonClipClock_eq hv, ENNReal.ofReal_toReal ((hY j).2 v hv)]
  change (Y k (wilsonClipClock T t)).toReal ≤ _
  rw [wilsonClipClock_eq ht]
  let Z (v : ℝ) := wilsonSectorLogSampleVertex u m hu huRe hm₀ hε hδ ρ γ a₀ G Q M A v
  let J (d : Fin k → V) (v : ℝ) := ∑ n ∈ wilsonRetainedSlotDegrees (Fin k) M,
    wilsonSlotEndpointNorm (P := P) (wilsonLogRadius ε v) p (Z v) d (fun i ↦ (n i : ℕ))
  have hJR (d : Fin k → V) (v : ℝ) : J d v ≤ Y k v := le_iSup (fun d ↦ J d v) d
  have hSup : (Y k t).toReal = ⨆ d, (J d t).toReal :=
    ENNReal.toReal_iSup (fun d ↦ ne_top_of_le_ne_top ((hY k).2 t ht) (hJR d t))
  rw [hSup]
  apply ciSup_le
  intro d
  let E := C₀ * X k 0
  have hE : 0 ≤ E := mul_nonneg (zero_le_one.trans hC₀) (hX₀ k 0)
  let H (v : ℝ) := D * wilsonSourcePolynomial (fun j ↦ X j v) k
  have hH : Continuous H := continuous_const.mul (wilsonSourcePolynomial_continuous X hXC k)
  have hH₀ (v : ℝ) (_ : v ∈ Icc 0 t) : 0 ≤ H v :=
    mul_nonneg hD (wilsonSourcePolynomial_nonneg _ (fun j ↦ hX₀ j v) k)
  have hEntry : ENNReal.ofReal (C * arityKernel p k t) * J d 0 ≤ ENNReal.ofReal E := by
    have hK := arityKernel_uniform_bound (P := p) (by positivity : 0 ≤ (p : ℝ)) hk htPos.le
    have hCe : C * arityKernel p k t ≤ C₀ :=
      (mul_le_mul_of_nonneg_left hK hC).trans (le_add_of_nonneg_left zero_le_one)
    change _ ≤ ENNReal.ofReal (C₀ * X k 0)
    rw [ENNReal.ofReal_mul (zero_le_one.trans hC₀), ← hYdef ⟨le_rfl, hT₀⟩]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hCe) (hJR d 0)
  let Dens (n : Fin k → Fin (M + 1)) := wilsonSectorLogEndpointSource (P := P) (u ∘ d) (m ∘ d)
    (fun i ↦ hu (d i)) (fun i ↦ huRe (d i)) hε hδ ρ γ a₀ (G ∘ d) (Q ∘ d)
    (fun _ ↦ M) (fun v ↦ (n v : ℕ)) A
  have hMaj : ∀ᵐ v ∂((volume : Measure ℝ).restrict (Ioo 0 t)),
      (∑ n ∈ wilsonRetainedSlotDegrees (Fin k) M, aritySpatialScale (wilsonLogRadius ε v) k *
        endpointAnchoredNorm (wilsonLogRadius ε v) p (Dens n v)) ≤ ENNReal.ofReal (H v) := by
    have hAE : ∀ᵐ v ∂((volume : Measure ℝ).restrict (Ioo 0 t)), v ≠ wilsonShortEnd ε ρ := by
      apply ae_mono Measure.restrict_le_self
      exact ae_iff.mpr (by simp)
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioo 0 t) measurableSet_Ioo, hAE] with v hv hCorner
    have hvT : v ∈ Icc 0 T := ⟨hv.1.le, hv.2.le.trans ht.2⟩
    have hvFull := hv.2.trans (ht.2.trans_lt hT)
    let Sample (i : Fin k) (j : ℕ) (x y : PAMTorus L) (ω : Ω) :=
      wilsonSmoothedVertexEndpoint (hu (d i)) (huRe (d i)) (m (d i)) (G (d i)) (Q (d i)) M j
        (mul_pos hδ (sq_pos_of_pos (wilsonLogRadius_pos hε v)))
        (wilsonSectorHeatTime ε ρ γ a₀ v) (A ω) x y
    have hX : Sample = wilsonSectorLogSampleVertex (u ∘ d) (m ∘ d) (fun i ↦ hu (d i))
        (fun i ↦ huRe (d i)) (fun i ↦ hm₀ (d i)) hε hδ ρ γ a₀ (G ∘ d) (Q ∘ d) M A v := by
      funext i j x y ω
      exact (wilsonSectorLogSampleVertex_eq_heat (u ∘ d) (m ∘ d) (fun i ↦ hu (d i))
        (fun i ↦ huRe (d i)) (fun i ↦ hm₀ (d i)) hε hδ hvFull (G ∘ d) (Q ∘ d) M A i j x y ω).symm
    have hCap {I : Type} [Fintype I] (root' : I) (f : I → Fin k) :
        (∑ n ∈ wilsonRetainedSlotDegrees I M,
          wilsonSlotEndpointNorm (P := P) (wilsonLogRadius ε v) p Sample f (fun w ↦ (n w : ℕ))) ≤ Y (Fintype.card I) v := by
      rw [hX]
      exact wilsonSectorLogArityCap_bounds p M hL W hφ hcφ hφM hB ξ hξ hVersion A hA u m hu huRe hm₀
        hG hQ hε hδ hvFull root' (d ∘ f)
    have h := hSrc hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom (u ∘ d) (m ∘ d)
      (fun i ↦ hu (d i)) (fun i ↦ huSector (d i)) (fun i ↦ hm (d i)) (fun i ↦ hG (d i))
      (fun i ↦ hQ (d i)) M hε hvFull hCorner root (fun j ↦ Y j v) hCap
    simp only [Fintype.card_fin, hYdef hvT] at h
    simpa only [H, wilsonSourcePolynomial_ofReal (fun j ↦ X j v) (fun j ↦ hX₀ j v) D hD k] using h
  have h := hV hk e hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom (u ∘ d) (m ∘ d)
    (fun i ↦ hu (d i)) (fun i ↦ huRe (d i)) (fun i ↦ hm₀ (d i)) (fun i ↦ hG (d i)) (fun i ↦ hQ (d i)) M hε hρ hγ ha₀ hερ htPos (ht.2.trans_lt hT) root E hE H hH hH₀
  have hIn : (∑ n ∈ wilsonRetainedSlotDegrees (Fin k) M, aritySpatialScale ε k *
      endpointAnchoredNorm ε p (wilsonSectorLogEndpointDensity (P := P) (u ∘ d) (m ∘ d)
        (fun i ↦ hu (d i)) (fun i ↦ huRe (d i)) (fun i ↦ hm₀ (d i)) hε hδ ρ γ a₀ (G ∘ d) (Q ∘ d)
        (fun _ ↦ M) (fun i ↦ (n i : ℕ)) A 0)) = J d 0 := by
    simp only [J, wilsonSlotEndpointNorm, Fintype.card_fin, wilsonLogRadius, Real.exp_zero, mul_one]
    rfl
  have hIn' := congrArg (ENNReal.ofReal (C * arityKernel p k t) * ·) hIn
  specialize h (hIn'.trans_le hEntry) hMaj
  have hOut : (∑ n ∈ wilsonRetainedSlotDegrees (Fin k) M, aritySpatialScale (wilsonLogRadius ε t) k *
      endpointAnchoredNorm (wilsonLogRadius ε t) p (wilsonSectorLogEndpointDensity (P := P) (u ∘ d) (m ∘ d)
        (fun i ↦ hu (d i)) (fun i ↦ huRe (d i)) (fun i ↦ hm₀ (d i)) hε hδ ρ γ a₀ (G ∘ d) (Q ∘ d)
        (fun _ ↦ M) (fun i ↦ (n i : ℕ)) A t)) = J d t := by
    simp only [J, wilsonSlotEndpointNorm, Fintype.card_fin]
    rfl
  rw [← hOut]
  refine h.trans_eq (congrArg (E + ·) (intervalIntegral.integral_congr (fun s _ ↦ ?_)))
  dsimp only [H,F,C₁]
  ring

end PAM4D
