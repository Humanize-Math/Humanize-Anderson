import PAM4D.WilsonSectorActualHighVolterra
import PAM4D.WilsonSectorArityCeiling

/-!
# Close the actual independent-ray higher-arity trajectories under the low-channel bootstrap
-/

open Function MeasureTheory Polynomial Set
open scoped BigOperators Classical ContinuousMap Polynomial Topology ENNReal Interval

noncomputable section
namespace PAM4D

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

set_option maxHeartbeats 1300000 in
theorem wilsonSectorActualHighBootstrap {p : ℕ} (hp : 2 ≤ p) {ρ γ δ c a₀ ν A₀ E B₀ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hγ : 0 < γ) (hδ : 0 < δ)
    (hc : 0 < c) (hc₁ : c ≤ 1) (ha₀ : 0 < a₀) (hSmall : 2 * δ * (Real.exp (2 * γ/a₀)) ^ 2 ≤ c / 2)
    (hν : 2 < ν) (hA₀ : 0 < A₀) (hE : 0 ≤ E) (hB₀ : 0 ≤ B₀) :
    ∃ K η : ℝ, 0 < K ∧ 0 < η ∧ ∀ {V : Type} [Fintype V] [Nonempty V] {L : ℝ} [Fact (0 < L)]
      {B : ℝ} (hL : 1 ≤ L) (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P) {φ : Coordinates 4 → ℝ}
      (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
      (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
      (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
      (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
      (A : Ω → C(PAMTorus L, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
      (hAM : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P)
      (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huSector : ∀ i, c ≤ (u i).re) (hm : ∀ i, a₀ ≤ (m i*u i).re)
      {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
      (q : ℕ) (hq : 2 ≤ q) {h A₁ ε T : ℝ} (hh : 0 < h) (hA₁ : 0 ≤ A₁)
      (hε : 0 < ε) (hερ : ε ≤ ρ) (hT₀ : 0 ≤ T) (hT : T < wilsonSectorFullEnd ε ρ γ a₀),
      K * (q + 2 : ℝ) * h ≤ η → A₁ * h ≤ η →
      let Y := wilsonSectorLogArityCap (P := P) p u m hu (fun i ↦ hc.trans_le (huSector i))
        (fun i ↦ ha₀.trans_le (hm i)) hε hδ ρ γ a₀ G Q (2*q + 1) A
      (∀ k ∈ Finset.Icc 3 (q + 1), (Y k 0).toReal ≤ E * B₀ ^ k * (k.factorial : ℝ) * h ^ (k - 1)) →
      (∀ t ∈ Icc 0 T, (Y 1 t).toReal ≤ A₁ * h) →
      (∀ t ∈ Icc 0 T, (Y 2 t).toReal ≤ highCumulantWeight ν A₀ K h 2) →
      ∀ t ∈ Icc 0 T, ∀ k ∈ Finset.Icc 3 (q + 1), (Y k t).toReal < highCumulantWeight ν A₀ K h k := by
  obtain ⟨C₀, C₁, hC₀, hC₁, hV⟩ := wilsonSectorActualHighVolterra (P := P) hp hρ hρ₁ hγ hδ hc hc₁ ha₀ hSmall
  obtain ⟨K, η, hK, hη, hBoot⟩ := highCumulant_physical_weights_bootstrap (ν := ν)
    (P := (p : ℝ)) (E := C₀ * E) (D := B₀) (A := A₀) (C := C₁) hν (Nat.cast_nonneg _)
    (mul_nonneg (zero_le_one.trans hC₀) hE) hB₀ hA₀ hC₁
  refine ⟨K, η, hK, hη, ?_⟩
  intro V _ _ L _ B hL W φ hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom u m hu huSector hm G Q hG hQ q hq
    h A₁ ε T hh hA₁ hε hερ hT₀ hT hTop hSmall Y hEntry hOne hTwo
  let xNorm (k : ℕ) (v : ℝ) := (Y k (wilsonClipClock T v)).toReal
  let F (k : ℕ) (v : ℝ) := C₁ * wilsonSourcePolynomial (fun j ↦ xNorm j v) k
  let splits := wilsonInteriorAritySplits
  obtain ⟨hC, hVol⟩ := hV hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom u m hu huSector hm hG hQ
    (2*q+1) hε hερ hT₀ hT
  have hX (k : ℕ) {v : ℝ} (hv : v ∈ Icc 0 T) : xNorm k v = (Y k v).toReal := by
    dsimp only [xNorm]
    rw [wilsonClipClock_eq hv]
  have hTrunc (t : ℝ) (ht : t ∈ Icc 0 T) : xNorm (q + 2) t = 0 := by
    rw [hX _ ht]
    have hCeiling : 2*q + 1 < 2 * ((q + 2) - 1) := by omega
    have huRe (i : V) := hc.trans_le (huSector i)
    have hm₀ (i : V) := ha₀.trans_le (hm i)
    have ht' := ht.2.trans_lt hT
    have h := wilsonSectorFiniteArityNorm_zero_of_retained_arity p (2*q+1) (q + 2) hCeiling hL W hφ hcφ hφM hB ξ hξ
      hVersion A hA u m hu huRe
      (mul_pos hδ (sq_pos_of_pos (wilsonLogRadius_pos hε t))) (wilsonSectorHeatTime ε ρ γ a₀ t) (wilsonLogRadius ε t) hG hQ
    have hX : wilsonSectorLogSampleVertex u m hu huRe hm₀ hε hδ ρ γ a₀ G Q (2*q+1) A t =
      fun i j x y ω ↦ wilsonSmoothedVertexEndpoint (hu i) (huRe i) (m i) (G i) (Q i) (2*q+1) j
        (mul_pos hδ (sq_pos_of_pos (wilsonLogRadius_pos hε t))) (wilsonSectorHeatTime ε ρ γ a₀ t) (A ω) x y := by
      funext i j x y ω
      exact wilsonSectorLogSampleVertex_eq_heat u m hu huRe hm₀ hε hδ ht' G Q (2*q+1) A i j x y ω
    have h : Y (q + 2) t = 0 := by
      unfold Y wilsonSectorLogArityCap
      rw [hX]
      exact h
    rw [h, ENNReal.toReal_zero]
  have hVol' (k : ℕ) (hk : k ∈ Finset.Icc 3 (q + 1)) (t : ℝ) (ht : t ∈ Icc 0 T) :
      xNorm k t ≤ C₀ * E * B₀ ^ k * (k.factorial : ℝ) * h ^ (k - 1) +
        ∫ s in (0 : ℝ)..t, arityKernel p k s * F k (t-s) := by
    refine (hVol (Finset.mem_Icc.mp hk).1 t ht).trans (add_le_add_right ?_ _)
    have hInit : xNorm k 0 ≤ E * B₀ ^ k * (k.factorial : ℝ) * h ^ (k - 1) :=
      (hX _ ⟨le_rfl, hT₀⟩).trans_le (hEntry k hk)
    exact (mul_le_mul_of_nonneg_left hInit (zero_le_one.trans hC₀)).trans_eq (by ring)
  have hF (k : ℕ) (hk : k ∈ Finset.Icc 3 (q + 1)) (t : ℝ) (_ : t ∈ Icc 0 T) :
      F k t ≤ C₁ * ((k : ℝ) * xNorm (k + 1) t + 2 * k * (xNorm 1 t * xNorm k t) +
        ∑ ab ∈ splits k, (k : ℝ) * ((k - 1).choose (ab.1 - 1) : ℝ) * (xNorm ab.1 t * xNorm ab.2 t)) := by
    dsimp [F,splits]
    rw [wilsonSourcePolynomial_high _ (show 2 ≤ k from by have := (Finset.mem_Icc.mp hk).1; omega)]
  have hQ := hBoot hq hh hA₁ hT₀ hTop hSmall xNorm F splits
    (fun k _ ↦ (hC k).1.continuousOn) (fun k _ ↦ (hC k).2)
    (fun _ _ _ ↦ ENNReal.toReal_nonneg) (fun t ht ↦ (hX _ ht).trans_le (hOne t ht))
    (fun t ht ↦ (hX _ ht).trans_le (hTwo t ht)) hTrunc
    (fun k hk _ hab ↦ wilsonInteriorAritySplits_mem (by have := (Finset.mem_Icc.mp hk).1; omega) hab)
    hVol' hF
  intro t ht k hk
  exact (hX _ ht).symm.trans_lt (hQ t ht k hk)

end PAM4D
