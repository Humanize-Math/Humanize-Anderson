import PAM4D.WilsonMeanProjectionSource

/-!
# Actual complementary mean source uses only complementary covariance
-/

open Function MeasureTheory Finset Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial ENNReal

noncomputable section
namespace PAM4D

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
local instance (priority := 2000) : DecidableEq (Fin 1) := Classical.decEq _

def wilsonMeanUpwardSlotOrder (i : Fin 1) : Fin 2 ≃ Option (Option (WilsonOtherSlot i)) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, wilsonUpwardSlot_card, Fintype.card_fin])

def wilsonMeanUpwardOrder (i : Fin 1) : Fin 4 ≃ Option (Option (Fin 1 × Bool)) :=
  ((wilsonCanonicalEndpointOrder 2 (by decide)).trans
    (Equiv.prodCongr (wilsonMeanUpwardSlotOrder i) (Equiv.refl Bool))).trans (wilsonUpwardEndpointIndex i)

set_option maxHeartbeats 1050000 in
theorem wilsonLogEndpointSource_norm_split_projected_mean (p : ℕ) {ρ γ δ c : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hγ : 0 < γ) (hδ : 0 < δ)
    (hc : 0 < c) (hc₁ : c ≤ 1) (hSmall : 2 * δ * (Real.exp (2 * γ)) ^ 2 ≤ c / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℝ} [Fact (0 < L)] {B : ℝ} (hL : 1 ≤ L)
      (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P) {φ : Coordinates 4 → ℝ}
      (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
      (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
      (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
      (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
      (A : Ω → C(PAMTorus L, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
      (hAM : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P)
      {u : ℂ} (hu : ‖u‖ = 1) (huSector : c ≤ u.re) (m : Fin 1 → ℂ) (hm : ∀ i, 1 ≤ (m i * u).re)
      {G Q : Fin 1 → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
      (M n : Fin 1 → ℕ) (hn : ∀ i, n i ≤ M i) {ε t : ℝ} (hε : 0 < ε)
      (ht : t < wilsonFullEnd ε ρ γ) (hCorner : t ≠ wilsonShortEnd ε ρ) (root : Fin 1),
      let r := wilsonLogRadius ε t
      let s := wilsonHeatTime ε ρ γ t
      let hτ : 0 < δ * r ^ 2 := mul_pos hδ (pow_pos (wilsonLogRadius_pos hε t) 2)
      let X (i : Fin 1) (j : ℕ) (a b : PAMTorus L) (ω : Ω) :=
        wilsonSmoothedVertexEndpoint hu (hc.trans_le huSector) (m i) (G i) (Q i) (M i) j
          hτ s (A ω) a b
      let D := wilsonLogEndpointSource (P := P) hu (hc.trans_le huSector) m G Q M n
        (ρ := ρ) (γ := γ) hε hδ A t
      aritySpatialScale r 1 * wilsonProjectedEndpointNorm (wilsonCanonicalEndpointOrder 1 (by decide)) r p (δ * r ^ 2) D ≤
        ENNReal.ofReal C * ∑ i, ∑ j : WilsonDegreeSplit n i,
          (wilsonProjectedEndpointNorm (wilsonMeanUpwardOrder i) r p (δ * r ^ 2)
            (wilsonUpwardEndpointFamily (P := P) X i n j.1.1 j.1.2) +
            ∑ B : WilsonEndpointSplit i,
              (aritySpatialScale r (B.1.card + 1) * endpointAnchoredNorm r p
                (wilsonLeftEndpointFamily (P := P) X i n j.1.1 B.1)) *
              (aritySpatialScale r ((hierarchyRemaining i \ B.1).card + 1) * endpointAnchoredNorm r p
                (wilsonRightEndpointFamily (P := P) X i n j.1.2 (hierarchyRemaining i \ B.1)))) := by
  obtain ⟨Cq, hCq, hProj⟩ := wilsonEndpointRelativeZeroMass_anchoredNorm_le p hδ 1
  obtain ⟨Cu, hCu, hUpProj⟩ := wilsonEndpointUpward_zeroMass_anchoredNorm_le p 1 hδ
  obtain ⟨K, hK, hNorm⟩ := wilsonEndpointSource_actual_norm_bounds (P := P) p hρ hρ₁ hγ hδ hc hc₁ hSmall
  obtain ⟨J, hJ, hConnector⟩ := compactTorusAngledWilsonConnector_bounds p hρ hρ₁ hγ hδ.le hc hc₁ hSmall
  let C := Cu * J + Cq * K
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro L _ B hL W φ hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom u hu huSector m hm G Q hG hQ M n hn
    ε t hε ht hCorner root r s hτ X D
  let V := Fin 1
  let e := wilsonCanonicalEndpointOrder 1 (by decide)
  let τ := δ * r ^ 2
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
  have hAup : 0 ≤ J / r ^ 2 := by positivity
  have hHB (i : V) (z : T) : ‖H i z‖ ≤ J / r ^ 2 := by
    have h := (hParts i).2.1 z
    change ENNReal.ofReal (wilsonRadius ρ γ s ^ 2) * ‖H i z‖ₑ ≤ ENNReal.ofReal J at h
    rw [hR, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_mul (sq_nonneg r)] at h
    exact (le_div_iff₀ (sq_pos_of_pos hr)).mpr (by
      rw [mul_comm]
      exact (ENNReal.ofReal_le_ofReal_iff hJ).mp h)
  have hReg {I E : Type} [Fintype I] (root : I) (d : I → V) (f : I × Bool → E) (j : I → ℕ) :
      let F (z : E → T) := wilsonEndpointFamily (P := P) (fun v ↦ X (d v) (j v)) (z ∘ f)
      Continuous F ∧ (∀ b z, F (fun j ↦ b + z j) = F z) :=
    (wilsonEndpointFamily_actual_regular root d f hL W hφ hcφ hφM hB ξ hξ hVersion A hA
      hu (hc.trans_le huSector) m hτ s hG hQ M j).2
  have hUpReg (i : V) (j : WilsonDegreeSplit n i) :
      Continuous (wilsonUpwardEndpointFamily (P := P) X i n j.1.1 j.1.2) ∧
        ∀ a z, wilsonUpwardEndpointFamily (P := P) X i n j.1.1 j.1.2 (fun k ↦ a + z k) =
          wilsonUpwardEndpointFamily (P := P) X i n j.1.1 j.1.2 z := by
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
    exact (wilsonEndpointFamily_actual_regular none d (wilsonUpwardEndpointIndex i) hL W hφ hcφ hφM hB ξ hξ hVersion
      A hA hu (hc.trans_le huSector) m hτ s hG hQ M ns).2
  have hUp (i : V) (j : WilsonDegreeSplit n i) := (hUpReg i j).1
  have hTwo (F : Finset V) (i : V) (j : ℕ) :
      let E := wilsonLeftEndpointFamily (P := P) X i n j F
      Continuous E ∧ (∀ b z, E (fun j ↦ b + z j) = E z) := by
    dsimp only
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
  have hLeft (i : V) (j : WilsonDegreeSplit n i) (B : WilsonEndpointSplit i) := (hTwo B.1 i j.1.1).1
  have hRightReg (i : V) (j : WilsonDegreeSplit n i) (B : WilsonEndpointSplit i) :
      let E := wilsonRightEndpointFamily (P := P) X i n j.1.2 (hierarchyRemaining i \ B.1)
      Continuous E ∧ (∀ b z, E (fun j ↦ b + z j) = E z) := by
    dsimp only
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
  have hRight (i : V) (j : WilsonDegreeSplit n i) (B : WilsonEndpointSplit i) := (hRightReg i j B).1
  have hD : D = wilsonCompleteConnectorSum (P := P) X H n := by
    funext x
    exact (wilsonLogEndpointSource_eq_split hu (hc.trans_le huSector) m hG hQ M n hn A hAM hMom x
      hε hρ hγ hδ ht hCorner hθ).trans (wilsonCompleteConnectorSum_eq_integral X H n hHM
        (fun i ↦ ⟨J / r ^ 2,hAup,hHB i⟩) hUp hLeft hRight x).symm
  let U := wilsonCompleteUpwardTerm (P := P) X H n
  let Bn := wilsonCompleteBinaryTerm (P := P) X H n
  have hUC (i : V) (j : WilsonDegreeSplit n i) : Continuous (U i j) :=
    endpointUpwardSource_continuous _ _ (hUp i j) (hHM i) hAup (hHB i)
  have hBS (i : V) (j : WilsonDegreeSplit n i) (b : WilsonEndpointSplit i) : Continuous (Bn i j b) :=
    (endpointBinarySource_continuous _ _ _ (hLeft i j b) (hRight i j b) (hHM i) hAup (hHB i)).comp
      (continuous_pi fun k ↦ continuous_apply (wilsonBinaryExteriorIndex i b.1 (mem_powerset.mp b.2) k))
  have hBinSta (i : V) (j : WilsonDegreeSplit n i) (b : WilsonEndpointSplit i) (a : T) (z : Z) :
      Bn i j b (fun k ↦ a + z k) = Bn i j b z := by
    exact endpointBinarySource_stationary _ _ _ (hTwo b.1 i j.1.1).2 (hRightReg i j b).2 a
      (z ∘ wilsonBinaryExteriorIndex i b.1 (mem_powerset.mp b.2))
  have hU₀ (i : V) (j : WilsonDegreeSplit n i) :
      aritySpatialScale r 1 * wilsonProjectedEndpointNorm e r p τ (U i j) ≤ ENNReal.ofReal C *
        wilsonProjectedEndpointNorm (wilsonMeanUpwardOrder i) r p τ
          (wilsonUpwardEndpointFamily (P := P) X i n j.1.1 j.1.2) := by
    have h := hUpProj (I := V × Bool) (n := 1) (m := 3) le_rfl (L := L) (r := r) hr e
      (wilsonMeanUpwardOrder i) _ _ (hUp i j) (hUpReg i j).2 (hHM i) (J / r ^ 2) hAup (hHB i)
    refine (mul_le_mul_left' h (aritySpatialScale r 1)).trans ?_
    have hA : aritySpatialScale r 1 * (ENNReal.ofReal Cu * ENNReal.ofReal (J / r ^ 2)) =
        ENNReal.ofReal (Cu * J) := by
      rw [wilsonMeanProjection_normalized_radius, mul_left_comm, ← ENNReal.ofReal_mul (sq_nonneg r),
        mul_div_cancel₀ _ (pow_ne_zero _ hr.ne'), ← ENNReal.ofReal_mul hCu]
    rw [← mul_assoc, hA]
    exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (mul_nonneg hCq hK))) _
  have hB₀ (i : V) (j : WilsonDegreeSplit n i) (b : WilsonEndpointSplit i) :
      aritySpatialScale r 1 * wilsonProjectedEndpointNorm e r p τ (Bn i j b) ≤ ENNReal.ofReal C *
        ((aritySpatialScale r (b.1.card + 1) * endpointAnchoredNorm r p
          (wilsonLeftEndpointFamily (P := P) X i n j.1.1 b.1)) *
        (aritySpatialScale r ((hierarchyRemaining i \ b.1).card + 1) * endpointAnchoredNorm r p
          (wilsonRightEndpointFamily (P := P) X i n j.1.2 (hierarchyRemaining i \ b.1)))) := by
    have h := hProj (n := 1) le_rfl (L := L) (r := r) hr (J := V × Bool) e (Bn i j b) (hBS i j b) (hBinSta i j b)
    have hB := ((hNorm hL W hφ hcφ hφM hB ξ hξ hVersion A hA hu huSector m hm hs hG hQ M n i
      j.1.1 j.1.2).2 b.1 (mem_powerset.mp b.2))
    simp only [hR, Fintype.card_fin] at hB
    change aritySpatialScale r 1 * endpointAnchoredNorm r p (Bn i j b) ≤ _ at hB
    refine (mul_le_mul_left' h (aritySpatialScale r 1)).trans ?_
    rw [mul_left_comm]
    have hCK : ENNReal.ofReal Cq * ENNReal.ofReal K ≤ ENNReal.ofReal C := by
      rw [← ENNReal.ofReal_mul hCq]
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (mul_nonneg hCu hJ))
    refine (mul_le_mul_left' hB _).trans ?_
    rw [mul_assoc (ENNReal.ofReal K), ← mul_assoc]
    exact mul_le_mul_right' hCK _
  rw [hD]
  let F (i : V) (j : WilsonDegreeSplit n i) (z : Z) := U i j z + ∑ b : WilsonEndpointSplit i, Bn i j b z
  have hF (i : V) (j : WilsonDegreeSplit n i) : Continuous (F i j) :=
    (hUC i j).add (continuous_finset_sum _ (fun b _ ↦ hBS i j b))
  let G₀ (i : V) (z : Z) := ∑ j : WilsonDegreeSplit n i, F i j z
  have hG₀ (i : V) : Continuous (G₀ i) := continuous_finset_sum _ (fun j _ ↦ hF i j)
  have hSum := wilsonProjectedEndpointNorm_sum_le e r p hτ univ G₀ (fun i _ ↦ hG₀ i)
  refine (mul_le_mul_left' hSum (aritySpatialScale r 1)).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hSum := wilsonProjectedEndpointNorm_sum_le e r p hτ univ (F i) (fun j _ ↦ hF i j)
  refine (mul_le_mul_left' hSum (aritySpatialScale r 1)).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  refine (mul_le_mul_left' (wilsonProjectedEndpointNorm_add_le e r p hτ (hUC i j)
    (continuous_finset_sum _ (fun b _ ↦ hBS i j b))) _).trans ?_
  rw [mul_add, mul_add]
  refine add_le_add (hU₀ i j) ?_
  refine (mul_le_mul_left' (wilsonProjectedEndpointNorm_sum_le e r p hτ univ _ (fun b _ ↦ hBS i j b)) _).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum (fun b _ ↦ hB₀ i j b)

end PAM4D
