import PAM4D.WilsonActualHighVolterra
import PAM4D.WilsonSectorProjectedDuhamel
import PAM4D.WilsonSectorPhysicalProjectedMeanRetained
import PAM4D.WilsonSectorLogProjectedCap
import PAM4D.WilsonSectorSourceMeasurable
import PAM4D.WilsonProjectedSourceMeasurable

/-!
# Actual mixed-sector complementary mean Volterra inequality
-/

open Function MeasureTheory Polynomial Set
open scoped BigOperators Classical ContinuousMap Polynomial Topology ENNReal Interval

noncomputable section
namespace PAM4D

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

set_option maxHeartbeats 1500000 in
theorem wilsonSectorActualProjectedMeanVolterra {p : ℕ} (hp : 2 ≤ p) {ρ γ δ c a₀ : ℝ}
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
      let xNorm (k : ℕ) (v : ℝ) := (Y k (wilsonClipClock T v)).toReal
      let Y₀ := wilsonSectorLogProjectedCap (P := P) p u m hu (fun i ↦ hc.trans_le (huSector i))
        (fun i ↦ ha₀.trans_le (hm i)) G Q M hε hδ ρ γ a₀ A
        (k := 2) (by decide)
      let Y₁ := wilsonSectorLogProjectedCap (P := P) p u m hu (fun i ↦ hc.trans_le (huSector i))
        (fun i ↦ ha₀.trans_le (hm i)) G Q M hε hδ ρ γ a₀ A
        (k := 1) (by decide)
      let yCov (v : ℝ) := (Y₀ (wilsonClipClock T v)).toReal
      let yNorm (v : ℝ) := (Y₁ (wilsonClipClock T v)).toReal
      ∀ t ∈ Icc 0 T, yNorm t ≤ C₀ * yNorm 0 +
        ∫ s in (0 : ℝ)..t, C₁ * (yCov s + xNorm 1 s ^ 2) := by
  obtain ⟨C, hC, hV⟩ := wilsonSectorLogEndpointDensity_weighted_duhamel_low hp hδ
  obtain ⟨D, hD, hSrc⟩ := wilsonSectorLogEndpointSource_projected_mean_retained_bound (P := P) p hρ hρ₁ hγ hδ hc hc₁ ha₀ hSmall
  let C₀ := 1 + C
  let C₁ := C * D
  have hC₀ : 1 ≤ C₀ := le_add_of_nonneg_right hC
  have hC₁ : 0 ≤ C₁ := mul_nonneg hC hD
  refine ⟨C₀, C₁, hC₀, hC₁, ?_⟩
  intro V _ _ L _ B hL W φ hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom u m hu huSector hm G Q hG hQ M ε T
    hε hερ hT₀ hT Y xNorm Y₀ Y₁ yCov yNorm t ht
  have huRe (i : V) := hc.trans_le (huSector i)
  have hm₀ (i : V) := ha₀.trans_le (hm i)
  have hY (k : ℕ) : ContinuousOn (fun v ↦ (Y k v).toReal) (Icc 0 T) ∧ ∀ v ∈ Icc 0 T, Y k v ≠ ⊤ := by
    by_cases hk : k = 0
    · subst k
      simp only [Y, wilsonSectorLogArityCap_zero, ENNReal.toReal_zero]
      exact ⟨continuousOn_const, fun _ _ ↦ ENNReal.zero_ne_top⟩
    · have h := wilsonSectorLogArityCap_real_regular p M k ⟨0,Nat.pos_of_ne_zero hk⟩ hL W hφ hcφ
        hφM hB ξ hξ hVersion A hA hAM hMom u m hu huRe hm₀ hG hQ hε hδ hρ hγ ha₀ hερ
      exact ⟨h.1.mono fun v hv ↦ ⟨hv.1,hv.2.trans hT.le⟩,
        fun v hv ↦ h.2 v ⟨hv.1,hv.2.trans hT.le⟩⟩
  have hXC (k : ℕ) : Continuous (xNorm k) := by
    change Continuous ((fun v : ℝ ↦ (Y k v).toReal) ∘ wilsonClipClock T)
    exact ContinuousOn.comp_continuous (hY k).1 (wilsonClipClock_continuous T) (wilsonClipClock_mem hT₀)
  have hx₀ (k : ℕ) (v : ℝ) : 0 ≤ xNorm k v := ENNReal.toReal_nonneg
  have hReg (k : ℕ) (hk : 0 < k) :
      let c := wilsonSectorLogProjectedCap (P := P) p u m hu huRe hm₀ G Q M hε hδ ρ γ a₀ A hk
      ContinuousOn (fun v ↦ (c v).toReal) (Icc 0 T) ∧ ∀ v ∈ Icc 0 T, c v ≠ ⊤ := by
    intro c
    have h := wilsonSectorLogProjectedCap_real_regular p M hk A hAM hMom u m hu huRe hm₀ G Q hε hρ hγ ha₀ hδ
    exact ⟨h.1.mono fun v hv ↦ ⟨hv.1,hv.2.trans hT.le⟩,fun v hv ↦ h.2 v ⟨hv.1,hv.2.trans hT.le⟩⟩
  have hY₀ := hReg 2 (by decide)
  have hY₁ := hReg 1 (by decide)
  have hyC : Continuous yCov := by
    change Continuous ((fun v : ℝ ↦ (Y₀ v).toReal) ∘ wilsonClipClock T)
    exact ContinuousOn.comp_continuous hY₀.1 (wilsonClipClock_continuous T) (wilsonClipClock_mem hT₀)
  have hy₀ (v : ℝ) : 0 ≤ yNorm v := ENNReal.toReal_nonneg
  have hyC₀ (v : ℝ) : 0 ≤ yCov v := ENNReal.toReal_nonneg
  by_cases ht₀ : t = 0
  · subst t
    simpa only [intervalIntegral.integral_same, add_zero] using le_mul_of_one_le_left (hy₀ 0) hC₀
  have htPos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht₀)
  let root : Fin 1 := 0
  let e := wilsonCanonicalEndpointOrder 1 (by decide)
  have hYdef {v : ℝ} (hv : v ∈ Icc 0 T) (j : ℕ) : Y j v = ENNReal.ofReal (xNorm j v) := by
    change Y j v = ENNReal.ofReal ((Y j (wilsonClipClock T v)).toReal)
    rw [wilsonClipClock_eq hv, ENNReal.ofReal_toReal ((hY j).2 v hv)]
  have hY₀def {v : ℝ} (hv : v ∈ Icc 0 T) : Y₀ v = ENNReal.ofReal (yCov v) := by
    change Y₀ v = ENNReal.ofReal ((Y₀ (wilsonClipClock T v)).toReal)
    rw [wilsonClipClock_eq hv, ENNReal.ofReal_toReal (hY₀.2 v hv)]
  have hY₁def {v : ℝ} (hv : v ∈ Icc 0 T) : Y₁ v = ENNReal.ofReal (yNorm v) := by
    change Y₁ v = ENNReal.ofReal ((Y₁ (wilsonClipClock T v)).toReal)
    rw [wilsonClipClock_eq hv, ENNReal.ofReal_toReal (hY₁.2 v hv)]
  change (Y₁ (wilsonClipClock T t)).toReal ≤ _
  rw [wilsonClipClock_eq ht]
  let S := wilsonRetainedSlotDegrees (Fin 1) M
  let r := wilsonLogRadius ε
  let θ (v : ℝ) := δ * r v ^ 2
  have hrM : Measurable r := measurable_const.mul Real.measurable_exp
  have hθC : Continuous θ := continuous_const.mul ((continuous_const.mul Real.continuous_exp).pow 2)
  have hθ₀ (v : ℝ) : 0 < θ v := mul_pos hδ (sq_pos_of_pos (wilsonLogRadius_pos hε v))
  let J (d : Fin 1 → V) (v : ℝ) := ∑ n ∈ S, aritySpatialScale (r v) 1 *
    endpointAnchoredNorm (r v) p (wilsonRelativeLift (wilsonSectorLogProjectedProfile (P := P) u m hu huRe hm₀ G Q M hε hδ ρ γ a₀ A (by decide) v d n))
  have hJR (d : Fin 1 → V) (v : ℝ) : J d v ≤ Y₁ v := le_iSup (fun d ↦ J d v) d
  have hSup : (Y₁ t).toReal = ⨆ d, (J d t).toReal :=
    ENNReal.toReal_iSup (fun d ↦ ne_top_of_le_ne_top (hY₁.2 t ht) (hJR d t))
  rw [hSup]
  apply ciSup_le
  intro d
  let E := C₀ * yNorm 0
  have hE : 0 ≤ E := mul_nonneg (zero_le_one.trans hC₀) (hy₀ 0)
  let H (v : ℝ) := D * (yCov v + xNorm 1 v ^ 2)
  have hH : Continuous H := continuous_const.mul (hyC.add ((hXC 1).pow 2))
  have hH₀ (v : ℝ) (_ : v ∈ Icc 0 t) : 0 ≤ H v := mul_nonneg hD (add_nonneg (hyC₀ v) (sq_nonneg _))
  have hEntry : ENNReal.ofReal C * J d 0 ≤ ENNReal.ofReal E := by
    change _ ≤ ENNReal.ofReal (C₀ * yNorm 0)
    rw [ENNReal.ofReal_mul (zero_le_one.trans hC₀), ← hY₁def ⟨le_rfl, hT₀⟩]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one)) (hJR d 0)
  let R (n : Fin 1 → Fin (M + 1)) (v : ℝ) := wilsonRelativeLift (wilsonSectorLogProjectedProfile (P := P) u m hu huRe hm₀ G Q M hε hδ ρ γ a₀ A (k := 1) (by decide) v d n)
  let Dens (n : Fin 1 → Fin (M + 1)) := wilsonSectorLogEndpointSource (P := P) (u ∘ d) (m ∘ d)
    (fun i ↦ hu (d i)) (fun i ↦ huRe (d i)) hε hδ ρ γ a₀ (G ∘ d) (Q ∘ d)
    (fun _ ↦ M) (fun v ↦ (n v : ℕ)) A
  let U (n : Fin 1 → Fin (M + 1)) (v : ℝ) := aritySpatialScale (r v) 1 * wilsonProjectedEndpointNorm e (r v) p (θ v) (Dens n v)
  let Ucut (n : Fin 1 → Fin (M + 1)) := (Ioo 0 t).indicator (U n)
  have hLe (n : Fin 1 → Fin (M + 1)) (i : Fin 1) : (n i : ℕ) ≤ M := Nat.lt_succ_iff.mp (n i).isLt
  have hM (n : Fin 1 → Fin (M + 1)) (_ : n ∈ S) : Measurable (Ucut n) := by
    have h := wilsonSectorLogEndpointSource_indicator_measurable hL W hφ hcφ hφM hB ξ hξ hVersion A hA
      hAM hMom (u ∘ d) (m ∘ d) (fun i ↦ hu (d i)) (fun i ↦ huRe (d i)) (fun i ↦ hG (d i)) (fun i ↦ hQ (d i)) (fun _ ↦ M)
      (fun i ↦ (n i : ℕ)) (hLe n) hε hγ ha₀ hδ (ht.2.trans_lt hT).le root
    exact wilsonProjectedEndpointNorm_indicator_measurable e p 1 hrM hθC hθ₀ measurableSet_Ioo h
  have hMaj : ∀ᵐ v ∂((volume : Measure ℝ).restrict (Ioo 0 t)), (∑ n ∈ S, Ucut n v) ≤ ENNReal.ofReal (H v) := by
    have hAE : ∀ᵐ v ∂((volume : Measure ℝ).restrict (Ioo 0 t)), v ≠ wilsonShortEnd ε ρ := by
      apply ae_mono Measure.restrict_le_self
      exact ae_iff.mpr (by simp)
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioo 0 t) measurableSet_Ioo, hAE] with v hv hCorner
    have hvT : v ∈ Icc 0 T := ⟨hv.1.le, hv.2.le.trans ht.2⟩
    have hvFull := hv.2.trans (ht.2.trans_lt hT)
    let X := wilsonSectorLogSampleVertex (u ∘ d) (m ∘ d) (fun i ↦ hu (d i)) (fun i ↦ huRe (d i))
      (fun i ↦ hm₀ (d i)) hε hδ ρ γ a₀ (G ∘ d) (Q ∘ d) M A v
    let Sample (i : Fin 1) (j : ℕ) (x y : PAMTorus L) (ω : Ω) :=
      wilsonSmoothedVertexEndpoint (hu (d i)) (huRe (d i)) (m (d i)) (G (d i)) (Q (d i)) M j
        (mul_pos hδ (sq_pos_of_pos (wilsonLogRadius_pos hε v))) (wilsonSectorHeatTime ε ρ γ a₀ v) (A ω) x y
    have hX : Sample = X := by
      funext i j x y ω
      exact (wilsonSectorLogSampleVertex_eq_heat (u ∘ d) (m ∘ d) (fun i ↦ hu (d i))
        (fun i ↦ huRe (d i)) (fun i ↦ hm₀ (d i)) hε hδ hvFull (G ∘ d) (Q ∘ d) M A i j x y ω).symm
    have hCap {I : Type} [Fintype I] (root' : I) (f : I → Fin 1) (hI : Fintype.card I = 1) :
        (∑ n ∈ wilsonRetainedSlotDegrees I M,
          wilsonSlotEndpointNorm (P := P) (r v) p X f (fun w ↦ (n w : ℕ))) ≤ Y 1 v := by
      have h := wilsonSectorLogArityCap_bounds p M hL W hφ hcφ hφM hB ξ hξ hVersion A hA u m hu huRe hm₀
        hG hQ hε hδ hvFull root' (d ∘ f)
      exact (congrArg (fun k ↦ Y k v) hI) ▸ h
    have hYC (f : Fin 2 → Fin 1) : (∑ n ∈ wilsonRetainedSlotDegrees (Fin 2) M,
        wilsonProjectedEndpointNorm (wilsonCanonicalEndpointOrder 2 (by decide)) (r v) p (θ v)
          (wilsonSlotEndpointFamily (P := P) X f (fun j ↦ (n j : ℕ)))) ≤ Y₀ v := by
      let E₂ (ℓ : Fin 2 → V) := ∑ n ∈ wilsonRetainedSlotDegrees (Fin 2) M,
        aritySpatialScale (r v) 2 * endpointAnchoredNorm (r v) p (wilsonRelativeLift
          (wilsonSectorLogProjectedProfile (P := P) u m hu huRe hm₀ G Q M hε hδ ρ γ a₀ A
            (by decide) v ℓ n))
      have h : E₂ (d ∘ f) ≤ Y₀ v := le_iSup E₂ (d ∘ f)
      have hEq : E₂ (d ∘ f) = ∑ n ∈ wilsonRetainedSlotDegrees (Fin 2) M,
          wilsonProjectedEndpointNorm (wilsonCanonicalEndpointOrder 2 (by decide)) (r v) p (θ v)
            (wilsonSlotEndpointFamily (P := P) X f (fun j ↦ (n j : ℕ))) := by
        simp only [E₂, wilsonMeanProjection_cov_radius, one_mul]
        rfl
      exact hEq ▸ h
    have hCap' {I : Type} [Fintype I] (root' : I) (f : I → Fin 1) (hI : Fintype.card I = 1) :
        (∑ n ∈ wilsonRetainedSlotDegrees I M,
          wilsonSlotEndpointNorm (P := P) (r v) p Sample f (fun w ↦ (n w : ℕ))) ≤ Y 1 v := by
      rw [hX]
      exact hCap root' f hI
    have hYC' (f : Fin 2 → Fin 1) : (∑ n ∈ wilsonRetainedSlotDegrees (Fin 2) M,
        wilsonProjectedEndpointNorm (wilsonCanonicalEndpointOrder 2 (by decide)) (r v) p (θ v)
          (wilsonSlotEndpointFamily (P := P) Sample f (fun j ↦ (n j : ℕ)))) ≤ Y₀ v := by
      rw [hX]
      exact hYC f
    have h := hSrc hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom (u ∘ d) (m ∘ d)
      (fun i ↦ hu (d i)) (fun i ↦ huSector (d i)) (fun i ↦ hm (d i))
      (fun i ↦ hG (d i)) (fun i ↦ hQ (d i)) M hε hvFull hCorner root (Y 1 v) (Y₀ v)
      hCap' hYC'
    have hEq : (∑ n ∈ S, Ucut n v) = ∑ n ∈ S, U n v := Finset.sum_congr rfl fun n _ ↦ indicator_of_mem hv _
    rw [hEq]
    rw [hYdef hvT, hY₀def hvT, ← ENNReal.ofReal_mul (hx₀ 1 v), ← ENNReal.ofReal_add (hyC₀ v)
      (mul_nonneg (hx₀ 1 v) (hx₀ 1 v)), ← ENNReal.ofReal_mul hD, ← pow_two] at h
    exact h
  let U₀ (n : Fin 1 → Fin (M + 1)) := aritySpatialScale ε 1 * endpointAnchoredNorm ε p (R n 0)
  let U₁ (n : Fin 1 → Fin (M + 1)) := aritySpatialScale (r t) 1 * endpointAnchoredNorm (r t) p (R n t)
  have hDegree (n : Fin 1 → Fin (M + 1)) (_ : n ∈ S) : U₁ n ≤ ENNReal.ofReal C * U₀ n +
      ∫⁻ v in Ioo 0 t, ENNReal.ofReal C * Ucut n v := by
    have h := hV (k := 1) (by decide) (by decide) e hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom (u ∘ d) (m ∘ d) (fun i ↦ hu (d i)) (fun i ↦ huRe (d i)) (fun i ↦ hm₀ (d i))
      (fun i ↦ hG (d i)) (fun i ↦ hQ (d i)) (fun _ ↦ M) (fun i ↦ (n i : ℕ)) (hLe n) hε hρ hγ ha₀ hερ
      htPos (ht.2.trans_lt hT) root
    simp only [wilsonChannelKernel, if_pos rfl, if_true, mul_one] at h
    refine h.trans_eq (congrArg (ENNReal.ofReal C * U₀ n + ·) (lintegral_congr_ae ?_))
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioo 0 t) measurableSet_Ioo] with v hv
    exact congrArg (ENNReal.ofReal C * ·) (indicator_of_mem hv (U n)).symm
  have hIn : (∑ n ∈ S, U₀ n) = J d 0 := by
    simp only [U₀,J,R,r,wilsonLogRadius,Real.exp_zero,mul_one]
  have hOut : (∑ n ∈ S, U₁ n) = J d t := rfl
  have h := finiteDuhamel_volterra S htPos.le (fun _ ↦ C) (ENNReal.ofReal C) U₁ U₀ Ucut continuous_const
    (fun _ ↦ hC) hM hDegree H hH hH₀ hMaj E hE (by rw [hIn]; exact hEntry)
  rw [hOut] at h
  refine h.trans_eq (congrArg (E + ·) ?_)
  rw [intervalIntegral.integral_comp_sub_left (f := fun s ↦ C * H s) (a := 0) (b := t) t, sub_self, sub_zero]
  apply intervalIntegral.integral_congr
  intro s _
  simp only [H, C₁, mul_assoc]

end PAM4D
