import PAM4D.WilsonFiniteDuhamelSum
import PAM4D.WilsonSectorSourceMeasurable
import PAM4D.WilsonSectorHighDuhamel
import PAM4D.WilsonRetainedVolterra
import PAM4D.WilsonRetainedDegreeSplit

/-!
# Actual mixed-sector retained higher-arity Volterra inequality
-/

open Function MeasureTheory Polynomial Set
open scoped BigOperators Classical ContinuousMap Polynomial Topology ENNReal Interval

noncomputable section
namespace PAM4D

set_option maxHeartbeats 1250000 in
theorem wilsonSectorRetainedSlotDegrees_high_volterra {p : ℕ} (hp : 2 ≤ p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {V : Type} [Fintype V] {L : ℝ} [Fact (0 < L)] {k : ℕ}, 3 ≤ k →
      ∀ (e : Fin ((2 * k - 1) + 1) ≃ V × Bool) (hL : 1 ≤ L)
      (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P) {φ : Coordinates 4 → ℝ}
      (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
      {B : ℝ} (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
      (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
      (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
      (A : Ω → C(PAMTorus L, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
      (hAM : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P)
      (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re) (hm : ∀ i, 0 < (m i*u i).re)
      {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
      (M : ℕ) {ε ρ γ a₀ t : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 < γ) (ha₀ : 0 < a₀) (hερ : ε ≤ ρ)
      (ht₀ : 0 < t) (ht : t < wilsonSectorFullEnd ε ρ γ a₀) (root : V),
      let r := wilsonLogRadius ε
      let S := wilsonRetainedSlotDegrees V M
      let F (d : V → Fin (M + 1)) := wilsonSectorLogEndpointDensity (Ω := Ω) (V := V) (L := L) (P := P) u m hu huRe hm hε hδ ρ γ a₀ G Q
        (fun _ ↦ M) (fun v ↦ (d v : ℕ)) A
      let D (d : V → Fin (M + 1)) := wilsonSectorLogEndpointSource (Ω := Ω) (V := V) (L := L) (P := P) u m hu huRe hε hδ ρ γ a₀ G Q
        (fun _ ↦ M) (fun v ↦ (d v : ℕ)) A
      let X₀ := ∑ d ∈ S, aritySpatialScale ε k * endpointAnchoredNorm ε p (F d 0)
      let X₁ := ∑ d ∈ S, aritySpatialScale (r t) k * endpointAnchoredNorm (r t) p (F d t)
      let Y (v : ℝ) := ∑ d ∈ S, aritySpatialScale (r v) k * endpointAnchoredNorm (r v) p (D d v)
      ∀ (E : ℝ) (hE : 0 ≤ E) (H : ℝ → ℝ), Continuous H → (∀ v ∈ Icc 0 t, 0 ≤ H v) →
      ENNReal.ofReal (C * arityKernel p k t) * X₀ ≤ ENNReal.ofReal E →
      (∀ᵐ v ∂((volume : Measure ℝ).restrict (Ioo 0 t)), Y v ≤ ENNReal.ofReal (H v)) →
      X₁.toReal ≤ E + ∫ s in (0 : ℝ)..t, (C * arityKernel p k s) * H (t - s) := by
  obtain ⟨C, hC, hBound⟩ := wilsonSectorLogEndpointDensity_weighted_duhamel_high hp hδ
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ V _ L _ k hk e hL W φ hφ hcφ B hφM hB ξ hξ hVersion A hA hAM hMom u m hu huRe hm G Q hG hQ M
    ε ρ γ a₀ t hε hρ hγ ha₀ hερ ht₀ ht root r S F D X₀ X₁ Y E hE H hH hH₀ hEntry hSource
  let U (d : V → Fin (M + 1)) (v : ℝ) := aritySpatialScale (r v) k * endpointAnchoredNorm (r v) p (D d v)
  let Ucut (d : V → Fin (M + 1)) := (Ioo 0 t).indicator (U d)
  have hdLe (d : V → Fin (M + 1)) (i : V) : (d i : ℕ) ≤ M := Nat.lt_succ_iff.mp (d i).isLt
  have hUM (d : V → Fin (M + 1)) : Measurable (Ucut d) :=
    wilsonSectorLogEndpointSource_scaledNorm_indicator_measurable hL W hφ hcφ hφM hB ξ hξ hVersion A hA
      hAM hMom u m hu huRe hG hQ (fun _ ↦ M) (fun v ↦ (d v : ℕ)) (hdLe d) hε hγ ha₀ hδ ht root k p
  let K (v : ℝ) := C * arityKernel p k v
  have hK : Continuous K := continuous_const.mul (wilsonArityKernel_continuous p k)
  have hK₀ (v : ℝ) : 0 ≤ K v := by dsimp [K, arityKernel]; positivity
  let J₀ (d : V → Fin (M + 1)) := aritySpatialScale ε k * endpointAnchoredNorm ε p (F d 0)
  let J₁ (d : V → Fin (M + 1)) := aritySpatialScale (r t) k * endpointAnchoredNorm (r t) p (F d t)
  have hOutside (d : V → Fin (M + 1)) : (∫⁻ v in Ioo 0 t, ENNReal.ofReal (K (t - v)) * U d v) =
      ∫⁻ v in Ioo 0 t, ENNReal.ofReal (K (t - v)) * Ucut d v := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioo 0 t) measurableSet_Ioo] with v hv
    exact congrArg (ENNReal.ofReal (K (t - v)) * ·) (indicator_of_mem hv (U d)).symm
  have hDegree (d : V → Fin (M + 1)) (_ : d ∈ S) : J₁ d ≤ ENNReal.ofReal (K t) * J₀ d +
      ∫⁻ v in Ioo 0 t, ENNReal.ofReal (K (t - v)) * Ucut d v := by
    have h := hBound hk e hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom u m hu huRe hm hG hQ
      (fun _ ↦ M) (fun v ↦ (d v : ℕ)) (hdLe d) hε hρ hγ ha₀ hερ ht₀ ht root
    exact h.trans_eq (congrArg (ENNReal.ofReal (K t) * J₀ d + ·) (hOutside d))
  have hSum : ∀ᵐ v ∂((volume : Measure ℝ).restrict (Ioo 0 t)),
      (∑ d ∈ S, Ucut d v) ≤ ENNReal.ofReal (H v) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioo 0 t) measurableSet_Ioo, hSource] with v hv hv'
    have hEq : (∑ d ∈ S, Ucut d v) = Y v := Finset.sum_congr rfl fun d _ ↦ indicator_of_mem hv (U d)
    exact hEq.trans_le hv'
  exact finiteDuhamel_volterra S ht₀.le K (ENNReal.ofReal (K t)) J₁ J₀ Ucut hK hK₀ (fun d _ ↦ hUM d)
    hDegree H hH hH₀ hSum E hE hEntry

end PAM4D
