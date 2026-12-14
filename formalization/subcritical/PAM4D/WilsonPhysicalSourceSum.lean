import PAM4D.WilsonSourceSum

/-!
# Complete norm of the actual local Wilson source
-/

open Function MeasureTheory Finset Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial ENNReal

noncomputable section
namespace PAM4D

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

set_option maxHeartbeats 1500000 in
theorem wilsonLogEndpointSource_norm_split (p : ℕ) {ρ γ δ c : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hγ : 0 < γ) (hδ : 0 < δ)
    (hc : 0 < c) (hc₁ : c ≤ 1) (hSmall : 2 * δ * (Real.exp (2 * γ)) ^ 2 ≤ c / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type} [Fintype V] {L : ℝ} [Fact (0 < L)] {B : ℝ} (hL : 1 ≤ L)
      (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P) {φ : Coordinates 4 → ℝ}
      (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
      (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
      (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
      (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
      (A : Ω → C(PAMTorus L, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
      (hAM : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P)
      {u : ℂ} (hu : ‖u‖ = 1) (huSector : c ≤ u.re) (m : V → ℂ) (hm : ∀ i, 1 ≤ (m i * u).re)
      {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
      (M n : V → ℕ) (hn : ∀ i, n i ≤ M i) {ε t : ℝ} (hε : 0 < ε)
      (ht : t < wilsonFullEnd ε ρ γ) (hCorner : t ≠ wilsonShortEnd ε ρ) (root : V),
      let r := wilsonLogRadius ε t
      let s := wilsonHeatTime ε ρ γ t
      let k := Fintype.card V
      let hτ : 0 < δ * r ^ 2 := mul_pos hδ (pow_pos (wilsonLogRadius_pos hε t) 2)
      let X (i : V) (j : ℕ) (a b : PAMTorus L) (ω : Ω) :=
        wilsonSmoothedVertexEndpoint hu (hc.trans_le huSector) (m i) (G i) (Q i) (M i) j
          hτ s (A ω) a b
      let D := wilsonLogEndpointSource (P := P) hu (hc.trans_le huSector) m G Q M n
        (ρ := ρ) (γ := γ) hε hδ A t
      aritySpatialScale r k * endpointAnchoredNorm r p D ≤
        ENNReal.ofReal C * ∑ i, ∑ j : WilsonDegreeSplit n i,
          (aritySpatialScale r (k + 1) * endpointAnchoredNorm r p
            (wilsonUpwardEndpointFamily (P := P) X i n j.1.1 j.1.2) +
            ∑ B : WilsonEndpointSplit i,
              (aritySpatialScale r (B.1.card + 1) * endpointAnchoredNorm r p
                (wilsonLeftEndpointFamily (P := P) X i n j.1.1 B.1)) *
              (aritySpatialScale r ((hierarchyRemaining i \ B.1).card + 1) * endpointAnchoredNorm r p
                (wilsonRightEndpointFamily (P := P) X i n j.1.2 (hierarchyRemaining i \ B.1)))) := by
  obtain ⟨C, hC, hNorm⟩ := wilsonEndpointSource_actual_norm_bounds (P := P) p hρ hρ₁ hγ hδ hc hc₁ hSmall
  obtain ⟨J, hJ, hConnector⟩ := compactTorusAngledWilsonConnector_bounds p hρ hρ₁ hγ hδ.le hc hc₁ hSmall
  refine ⟨C, hC, ?_⟩
  intro V _ L _ B hL W φ hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom u hu huSector m hm G Q hG hQ M n hn
    ε t hε ht hCorner root r s k hτ X D
  let T := PAMTorus L
  let Z := V × Bool → T
  let H (i : V) := compactTorusAngledWilsonConnector L ρ γ δ s u (m i)
  have hr : 0 < r := wilsonLogRadius_pos hε t
  have hs : 0 < s := wilsonHeatTime_pos hε hγ ht
  have hR : wilsonRadius ρ γ s = r := wilsonRadius_heatTime hε hρ hγ ht
  let θ := u * (s : ℂ) - (2 * δ * wilsonRadius ρ γ s ^ 2 : ℝ)
  have hParts (i : V) := hConnector L u (m i) hL hs hu huSector (hm i)
  have hθ : 0 < θ.re := (hParts root).1
  have hHM (i : V) : Measurable (H i) := measurable_const.mul (compactTorusComplexHeat4_measurable L hθ)
  have hHB (i : V) : ∃ K : ℝ, 0 ≤ K ∧ ∀ z, ‖H i z‖ ≤ K := by
    refine ⟨J / r ^ 2, by positivity, ?_⟩
    intro z
    have h := (hParts i).2.1 z
    change ENNReal.ofReal (wilsonRadius ρ γ s ^ 2) * ‖H i z‖ₑ ≤ ENNReal.ofReal J at h
    rw [hR, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_mul (sq_nonneg r)] at h
    exact (le_div_iff₀ (sq_pos_of_pos hr)).mpr (by
      rw [mul_comm]
      exact (ENNReal.ofReal_le_ofReal_iff hJ).mp h)
  have hReg {I E : Type} [Fintype I] (root : I) (d : I → V) (f : I × Bool → E) (j : I → ℕ) :
      Continuous (fun z : E → T ↦ wilsonEndpointFamily (P := P) (fun v ↦ X (d v) (j v)) (z ∘ f)) :=
    (wilsonEndpointFamily_actual_regular root d f hL W hφ hcφ hφM hB ξ hξ hVersion A hA
      hu (hc.trans_le huSector) m hτ s hG hQ M j).2.1
  have hUp (i : V) (j : WilsonDegreeSplit n i) :
      Continuous (wilsonUpwardEndpointFamily (P := P) X i n j.1.1 j.1.2) := by
    let d (v : Option (Option (WilsonOtherSlot i))) := v.elim i (fun q ↦ q.elim i (fun j ↦ j.1))
    let ns (v : Option (Option (WilsonOtherSlot i))) := v.elim j.1.1 (fun q ↦ q.elim j.1.2 (fun j ↦ n j.1))
    have hEq : wilsonUpwardEndpointFamily (P := P) X i n j.1.1 j.1.2 =
      (fun z ↦ wilsonEndpointFamily (P := P) (fun v ↦ X (d v) (ns v)) (z ∘ wilsonUpwardEndpointIndex i)) := by
      funext z
      unfold wilsonUpwardEndpointFamily
      congr 1
      funext v
      rcases v with (_ | _ | v) <;> rfl
    rw [hEq]
    exact hReg none d (wilsonUpwardEndpointIndex i) ns
  have hTwo (F : Finset V) (i : V) (j : ℕ) :
      Continuous (wilsonLeftEndpointFamily (P := P) X i n j F) := by
    let d (v : Option (WilsonBlockSlot F)) := v.elim i fun j ↦ j.1
    let ns (v : Option (WilsonBlockSlot F)) := v.elim j fun j ↦ n j.1
    have hEq : wilsonLeftEndpointFamily (P := P) X i n j F =
      (fun z ↦ wilsonEndpointFamily (P := P) (fun v ↦ X (d v) (ns v)) (z ∘ wilsonLeftEndpointIndex F)) := by
      funext z
      unfold wilsonLeftEndpointFamily
      congr 1
      funext v
      cases v <;> rfl
    rw [hEq]
    exact hReg none d (wilsonLeftEndpointIndex F) ns
  have hLeft (i : V) (j : WilsonDegreeSplit n i) (B : WilsonEndpointSplit i) := hTwo B.1 i j.1.1
  have hRight (i : V) (j : WilsonDegreeSplit n i) (B : WilsonEndpointSplit i) :
      Continuous (wilsonRightEndpointFamily (P := P) X i n j.1.2 (hierarchyRemaining i \ B.1)) := by
    let F := hierarchyRemaining i \ B.1
    let d (v : Option (WilsonBlockSlot F)) := v.elim i fun j ↦ j.1
    let ns (v : Option (WilsonBlockSlot F)) := v.elim j.1.2 fun j ↦ n j.1
    have hEq : wilsonRightEndpointFamily (P := P) X i n j.1.2 F =
      (fun z ↦ wilsonEndpointFamily (P := P) (fun v ↦ X (d v) (ns v)) (z ∘ wilsonRightEndpointIndex F)) := by
      funext z
      unfold wilsonRightEndpointFamily
      congr 1
      funext v
      cases v <;> rfl
    rw [show (hierarchyRemaining i \ B.1) = F from rfl, hEq]
    exact hReg none d (wilsonRightEndpointIndex F) ns
  have hD : D = wilsonCompleteConnectorSum (P := P) X H n := by
    funext x
    exact (wilsonLogEndpointSource_eq_split hu (hc.trans_le huSector) m hG hQ M n hn A hAM hMom x
      hε hρ hγ hδ ht hCorner hθ).trans (wilsonCompleteConnectorSum_eq_integral X H n hHM hHB hUp hLeft hRight x).symm
  rw [hD]
  refine (wilsonCompleteConnectorSum_norm_le p k X H n hHM (fun i j ↦ (hUp i j).measurable)
    (fun i j B ↦ (hLeft i j B).measurable) (fun i j B ↦ (hRight i j B).measurable)).trans ?_
  simp_rw [Finset.mul_sum, mul_add]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  simp_rw [Finset.mul_sum]
  obtain ⟨hU₀, hB₀⟩ := hNorm hL W hφ hcφ hφM hB ξ hξ hVersion A hA hu huSector m hm hs hG hQ M n i j.1.1 j.1.2
  have hU := hU₀
  simp only [hR] at hU
  refine add_le_add hU (Finset.sum_le_sum fun B _ ↦ ?_)
  have hB := hB₀ B.1 (mem_powerset.mp B.2)
  simpa only [hR, mul_assoc] using hB

end PAM4D
