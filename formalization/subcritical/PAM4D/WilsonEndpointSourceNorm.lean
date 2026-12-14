import PAM4D.WilsonSplitEndpointIndices
import PAM4D.WilsonEndpointSourceBounds
import PAM4D.WilsonCutoffEndpointContinuity

/-!
# Complete Wilson source norms of actual stochastic endpoint densities
-/

open Function MeasureTheory Finset Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial ENNReal

noncomputable section
namespace PAM4D

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {L : ℝ} [Fact (0 < L)] {B : ℝ}
local notation "T" => PAMTorus L

set_option maxHeartbeats 600000 in
/-- The sampled Wilson cumulant on any prescribed slot and endpoint
labeling is a stationary continuous measurable density. The propagator
cutoff and the exterior heat time are independent parameters here. -/
theorem wilsonEndpointFamily_actual_regular {V I : Type} [Fintype I] (root : I) (d : I → V)
    {E : Type*} (e : I × Bool → E)
    (hL : 1 ≤ L) (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(T, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : V → ℂ) {τ : ℝ} (hτ : 0 < τ) (cut : ℝ)
    {G Q : V → ℂ[X]} (hG : ∀ v, VanishesBelow 1 (G v)) (hQ : ∀ v, VanishesBelow 2 (Q v))
    (M : V → ℕ) (n : I → ℕ) :
    let F (z : E → T) := wilsonEndpointFamily (P := P)
      (fun i x y ω ↦ wilsonSmoothedVertexEndpoint hu huRe (m (d i)) (G (d i)) (Q (d i)) (M (d i)) (n i)
        hτ cut (A ω) x y) (z ∘ e)
    Measurable F ∧ Continuous F ∧ ∀ a z, F (fun j ↦ a + z j) = F z := by
  intro F
  let D := wilsonWhiteEndpointCumulant (P := P) hu huRe (m ∘ d) hτ cut (G ∘ d) (Q ∘ d) (M ∘ d) n A
  have hEq (z : E → T) : F z = D (z ∘ e) := by
    unfold F D wilsonEndpointFamily wilsonWhiteEndpointCumulant
    simp only [wilsonSmoothedVertexEndpoint_eq_arity, Function.comp_apply]
  have hStat := wilsonWhiteEndpointCumulant_stationary hL W hφ hcφ hφM hB ξ hξ hVersion A hA hu huRe
    (m ∘ d) hτ cut (fun i ↦ hG (d i)) (fun i ↦ hQ (d i)) (M ∘ d) n root
  have hMeas := wilsonWhiteEndpointCumulant_measurable hL W hφ hcφ hφM hB ξ hξ hVersion A hA hu huRe
    (m ∘ d) hτ cut (fun i ↦ hG (d i)) (fun i ↦ hQ (d i)) (M ∘ d) n root
  have hCont := wilsonWhiteEndpointCumulant_continuous hL W hφ hcφ hφM hB ξ hξ hVersion A hA hu huRe
    (m ∘ d) hτ cut (fun i ↦ hG (d i)) (fun i ↦ hQ (d i)) (M ∘ d) n root
  refine ⟨?_, ?_, fun a z ↦ ?_⟩
  · rw [funext hEq]
    exact hMeas.comp (measurable_pi_lambda _ fun j ↦ measurable_pi_apply (e j))
  · rw [funext hEq]
    exact hCont.comp (continuous_pi fun j ↦ continuous_apply (e j))
  · rw [hEq, hEq]
    exact hStat a (z ∘ e)

set_option maxHeartbeats 1400000 in
/-- The upward and binary terms of the exact stochastic Wilson split obey
the normalized full endpoint norm with the physical connector's uniform
constant. A binary output is put back in the parent's original labeling. -/
theorem wilsonEndpointSource_actual_norm_bounds (p : ℕ) {ρ γ δ c : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hγ : 0 < γ) (hδ : 0 < δ)
    (hc : 0 < c) (hc₁ : c ≤ 1) (hSmall : 2 * δ * (Real.exp (2 * γ)) ^ 2 ≤ c / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type} [Fintype V] {L : ℝ} [Fact (0 < L)] {B : ℝ} (hL : 1 ≤ L)
      (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P) {φ : Coordinates 4 → ℝ}
      (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
      (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
      (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
      (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
      (sample : Ω → C(PAMTorus L, ℂ)) (hSample : ∀ᵐ ω ∂P, ∀ a, sample ω a = (ξ a ω : ℂ))
      {u : ℂ} (hu : ‖u‖ = 1) (huSector : c ≤ u.re) (m : V → ℂ) (hm : ∀ i, 1 ≤ (m i * u).re)
      {s : ℝ} (hs : 0 < s) {G Q : V → ℂ[X]}
      (hG : ∀ v, VanishesBelow 1 (G v)) (hQ : ∀ v, VanishesBelow 2 (Q v))
      (M n : V → ℕ) (i : V) (a b : ℕ),
      let r := wilsonRadius ρ γ s
      let k := Fintype.card V
      let hTime : 0 < δ * r ^ 2 := by
        have hr : 0 < r := by
          by_cases h : s ≤ ρ ^ 2
          · dsimp [r, wilsonRadius]
            rw [if_pos h]
            exact Real.sqrt_pos.mpr hs
          · have hLo := (wilson_tail_radius_bounds hρ hγ.le (le_of_not_ge h)).1
            dsimp [r, wilsonRadius]
            rw [if_neg h]
            exact hρ.trans_le hLo
        positivity
      let X (i : V) (j : ℕ) (x y : PAMTorus L) (ω : Ω) :=
        wilsonSmoothedVertexEndpoint hu (hc.trans_le huSector) (m i) (G i) (Q i) (M i) j
          hTime s (sample ω) x y
      let H := compactTorusAngledWilsonConnector L ρ γ δ s u (m i)
      let U := wilsonUpwardEndpointFamily (P := P) X i n a b
      (aritySpatialScale r k * endpointAnchoredNorm r p (endpointUpwardSource U H) ≤
        ENNReal.ofReal C * (aritySpatialScale r (k + 1) * endpointAnchoredNorm r p U)) ∧
      ∀ (A : Finset V) (hA : A ⊆ hierarchyRemaining i),
        let F := wilsonLeftEndpointFamily (P := P) X i n a A
        let G₀ := wilsonRightEndpointFamily (P := P) X i n b (hierarchyRemaining i \ A)
        let e := wilsonBinaryExteriorIndex i A hA
        aritySpatialScale r k * endpointAnchoredNorm r p
          (fun z : V × Bool → PAMTorus L ↦ endpointBinarySource F G₀ H (z ∘ e)) ≤
          ENNReal.ofReal C * (aritySpatialScale r (A.card + 1) * endpointAnchoredNorm r p F) *
            (aritySpatialScale r ((hierarchyRemaining i \ A).card + 1) * endpointAnchoredNorm r p G₀) := by
  obtain ⟨C, hC, hNorm⟩ :=
    compactTorusAngledWilsonConnector_complete_endpoint_bounds p hρ hρ₁ hγ hδ.le hc hc₁ hSmall
  refine ⟨C, hC, ?_⟩
  intro V hV L hL₀ B hL W φ hφ hcφ hφM hB ξ hξ hVersion sample hSample u hu huSector m hm
    s hs G Q hG hQ M n i a b r k hTime X H U
  have huRe := hc.trans_le huSector
  have hRegular := @wilsonEndpointFamily_actual_regular Ω _ P _ L hL₀ B
  obtain ⟨hUp, hBin⟩ := hNorm L u (m i) hL hs hu huSector (hm i)
  let dUp (v : Option (Option (WilsonOtherSlot i))) := v.elim i (fun q ↦ q.elim i fun j ↦ j.1)
  let nUp (v : Option (Option (WilsonOtherSlot i))) := v.elim a (fun q ↦ q.elim b fun j ↦ n j.1)
  obtain ⟨hUM, _, hUS⟩ := hRegular (V := V) (I := Option (Option (WilsonOtherSlot i))) none dUp
    (wilsonUpwardEndpointIndex i) hL W hφ hcφ hφM hB ξ hξ hVersion sample hSample
    hu huRe m hTime s hG hQ M nUp
  have hUpEq (z : Option (Option (V × Bool)) → PAMTorus L) :
      U z = wilsonEndpointFamily (P := P) (fun v ↦ X (dUp v) (nUp v)) (z ∘ wilsonUpwardEndpointIndex i) := by
    unfold U wilsonUpwardEndpointFamily
    congr 1
    funext j
    rcases j with (_ | _ | j) <;> rfl
  have hU : Measurable U ∧ ∀ a z, U (fun j ↦ a + z j) = U z := by
    rw [funext hUpEq]
    exact ⟨hUM, hUS⟩
  refine ⟨hUp (i, false) k U hU.1 hU.2, ?_⟩
  intro A hA F G₀ e
  let A' := hierarchyRemaining i \ A
  let dL (v : Option (WilsonBlockSlot A)) := v.elim i fun j ↦ j.1
  let nL (v : Option (WilsonBlockSlot A)) := v.elim a fun j ↦ n j.1
  let dR (v : Option (WilsonBlockSlot A')) := v.elim i fun j ↦ j.1
  let nR (v : Option (WilsonBlockSlot A')) := v.elim b fun j ↦ n j.1
  obtain ⟨hLM, hLC, hLS⟩ := hRegular (V := V) (I := Option (WilsonBlockSlot A)) none dL
    (wilsonLeftEndpointIndex A) hL W hφ hcφ hφM hB ξ hξ hVersion sample hSample
    hu huRe m hTime s hG hQ M nL
  obtain ⟨hRM, hRC, hRS⟩ := hRegular (V := V) (I := Option (WilsonBlockSlot A')) none dR
    (wilsonRightEndpointIndex A') hL W hφ hcφ hφM hB ξ hξ hVersion sample hSample
    hu huRe m hTime s hG hQ M nR
  have hFEq (z : Option (WilsonBlockExterior A) → PAMTorus L) :
      F z = wilsonEndpointFamily (P := P) (fun v ↦ X (dL v) (nL v)) (z ∘ wilsonLeftEndpointIndex A) := by
    unfold F wilsonLeftEndpointFamily
    congr 1
    funext j
    cases j <;> rfl
  have hGEq (z : Option (WilsonBlockExterior A') → PAMTorus L) :
      G₀ z = wilsonEndpointFamily (P := P) (fun v ↦ X (dR v) (nR v)) (z ∘ wilsonRightEndpointIndex A') := by
    unfold G₀ wilsonRightEndpointFamily
    congr 1
    funext j
    cases j <;> rfl
  have hF : Measurable F ∧ Continuous F ∧ ∀ a z, F (fun j ↦ a + z j) = F z := by
    rw [funext hFEq]
    exact ⟨hLM, hLC, hLS⟩
  have hG₀ : Measurable G₀ ∧ Continuous G₀ ∧ ∀ a z, G₀ (fun j ↦ a + z j) = G₀ z := by
    rw [funext hGEq]
    exact ⟨hRM, hRC, hRS⟩
  have hSize : A.card + 1 + (A'.card + 1) = k + 1 := by
    have hCard := Finset.card_sdiff_add_card_eq_card hA
    have hRest : (hierarchyRemaining i).card = k - 1 := by
      unfold hierarchyRemaining
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hk : 0 < k := Fintype.card_pos_iff.mpr ⟨i⟩
    change A'.card + A.card = _ at hCard
    omega
  obtain ⟨C₀, _, hConnector⟩ := compactTorusAngledWilsonConnector_bounds p hρ hρ₁ hγ hδ.le hc hc₁ hSmall
  have hθ := (hConnector L u (m i) hL hs hu huSector (hm i)).1
  have hH : Measurable H := measurable_const.mul (compactTorusComplexHeat4_measurable L hθ)
  have hBio := endpointAnchoredNorm_reindex (i, false) e.symm r p (endpointBinarySource F G₀ H)
    (endpointBinarySource_measurable F G₀ H hF.1 hG₀.1 hH)
    (endpointBinarySource_stationary F G₀ H hF.2.2 hG₀.2.2)
  change endpointAnchoredNorm r p (fun z ↦ endpointBinarySource F G₀ H (z ∘ e)) =
    endpointAnchoredNorm r p (endpointBinarySource F G₀ H) at hBio
  rw [hBio]
  exact hBin (none : WilsonBlockExterior A) hSize F G₀ hF.1 hG₀.1 hF.2.1 hG₀.2.1 hF.2.2 hG₀.2.2

end PAM4D
