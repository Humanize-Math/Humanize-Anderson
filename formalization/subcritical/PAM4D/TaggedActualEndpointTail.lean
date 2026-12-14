import PAM4D.TaggedProjectedArray
import PAM4D.TaggedProjectedPhysicalMatrix
import PAM4D.WilsonLogArityCap
import PAM4D.WilsonPhysicalRetainedSource

/-!
# Transfer the actual retained hierarchy bounds to the projected tail
-/

open Function MeasureTheory Finset Set
open scoped BigOperators ENNReal NNReal Classical ContinuousMap Polynomial

noncomputable section

namespace PAM4D

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

theorem taggedSlotMonomial_norm_le_one {V : Type*} [Fintype V] (M : ℕ)
    (label : V → Fin 2) (n : V → ℕ) : ‖taggedSlotMonomial M label n‖ ≤ 1 := by
  let t := taggedSlotDegree label n
  let d := (t 0,t 1)
  have hD : covarianceTag d = t := by
    ext i
    fin_cases i <;> simp [d,covarianceTag]
  unfold taggedSlotMonomial
  rw [norm_taggedL1Mk]
  unfold taggedCovarianceNorm
  change (∑ e ∈ covarianceDegrees M, ‖(MvPolynomial.monomial t (1:ℂ)).coeff (covarianceTag e)‖) ≤ 1
  by_cases hd : d ∈ covarianceDegrees M
  · rw [sum_eq_single d]
    · simp [MvPolynomial.coeff_monomial,hD]
    · intro e _ he
      have hne : t ≠ covarianceTag e := fun h => he (covarianceTag_injective (h.symm.trans hD.symm))
      simp [MvPolynomial.coeff_monomial,hne]
    · exact fun hn => (hn hd).elim
  · have h : (∑ e ∈ covarianceDegrees M, ‖(MvPolynomial.monomial t (1:ℂ)).coeff (covarianceTag e)‖) = 0 := by
      apply sum_eq_zero
      intro e he
      have hne : t ≠ covarianceTag e := fun hh => hd ((covarianceTag_injective (hD.trans hh)) ▸ he)
      simp [MvPolynomial.coeff_monomial,hne]
    rw [h]
    norm_num

set_option maxHeartbeats 630000 in
theorem taggedNormalizedEndpointIntegral_enorm_le {I : Type*} [Fintype I] (e : I) {r : ℝ}
    (hr : 0 < r) (p : ℕ) (F : (I → T) → ℂ) (hF : Measurable F)
    (hS : ∀ a z, F (fun i => a+z i) = F z) :
    ‖((L^4 : ℝ)⁻¹) • (∫ z, F z)‖ₑ ≤ endpointAnchoredNorm r p F := by
  have hL : 0 < (L^4 : ℝ) := pow_pos (Fact.out : 0 < L) 4
  have hW (z : I → T) : 1 ≤ endpointWeight r p z := by
    unfold endpointWeight spatialWeight
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow (le_add_of_nonneg_right
      (div_nonneg Metric.diam_nonneg hr.le)) (Nat.cast_nonneg p))
  rw [← ofReal_norm_eq_enorm,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hL.le),ENNReal.ofReal_mul (inv_nonneg.mpr hL.le),
    ofReal_norm_eq_enorm]
  calc
    _ ≤ ENNReal.ofReal (L^4)⁻¹ * ∫⁻ z, ‖F z‖ₑ := mul_le_mul_left' (enorm_integral_le_lintegral_enorm F) _
    _ ≤ ENNReal.ofReal (L^4)⁻¹ * ∫⁻ z, endpointWeight r p z*‖F z‖ₑ := by
      apply mul_le_mul_left'
      apply lintegral_mono
      exact fun z => by simpa only [one_mul] using mul_le_mul_right' (hW z) ‖F z‖ₑ
    _ = _ := by
      rw [← endpointAnchoredNorm_mul_volume r p F hF hS e,torusVolume4 L,
        mul_left_comm,← ENNReal.ofReal_mul (inv_nonneg.mpr hL.le),inv_mul_cancel₀ hL.ne',ENNReal.ofReal_one,mul_one]

set_option maxHeartbeats 1050000 in
/-- Projection to a retained tag sum loses no factor of volume and its
norm is controlled by the absolute slot sum employed in the hierarchy. -/
theorem taggedProjectedEndpointSum4_enorm_le (M p : ℕ) {r : ℝ} (hr : 0 < r)
    (D : (Fin 2 → Fin (M+1)) → (Fin 2 × Bool → T) → ℂ)
    (hD : ∀ n, Measurable (D n)) (hS : ∀ n a z, D n (fun i => a+z i) = D n z) :
    ‖((L^4 : ℝ)⁻¹) • ∑ n : Fin 2 → Fin (M+1), (∫ z, D n z) • taggedSlotMonomial M id (fun i => (n i:ℕ))‖ₑ ≤
      ∑ n ∈ wilsonRetainedSlotDegrees (Fin 2) M, endpointAnchoredNorm r p (D n) := by
  let F (n : Fin 2 → Fin (M+1)) := ((L^4 : ℝ)⁻¹) • (∫ z, D n z)
  let G (n : Fin 2 → Fin (M+1)) := F n • taggedSlotMonomial M id (fun i => (n i:ℕ))
  rw [Finset.smul_sum]
  simp_rw [← smul_assoc]
  change ‖∑ n, G n‖ₑ ≤ _
  let S := wilsonRetainedSlotDegrees (Fin 2) M
  have hZero (n : Fin 2 → Fin (M+1)) (hn : n ∉ S) : G n = 0 := by
    have hd : M < ∑ i : Fin 2, (n i:ℕ) := by
      simpa only [S,wilsonRetainedSlotDegrees,Finset.mem_filter,Finset.mem_univ,true_and,
        wilsonSlotTotalDegree,not_le] using hn
    change F n • taggedSlotMonomial M id (fun i => (n i:ℕ)) = 0
    rw [taggedSlotMonomial_eq_zero_of_degree id _ hd,smul_zero]
  have hSum : (∑ n ∈ S, G n) = ∑ n, G n := sum_subset (subset_univ S) (fun n _ hn => hZero n hn)
  rw [← hSum]
  have hNsum : ‖∑ n ∈ S, G n‖ₑ ≤ ∑ n ∈ S, ‖G n‖ₑ := by
    simp_rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_sum_of_nonneg (fun n _ => norm_nonneg (G n))]
    exact ENNReal.ofReal_le_ofReal (norm_sum_le S G)
  refine hNsum.trans (sum_le_sum fun n _ => ?_)
  have hG : ‖G n‖ ≤ ‖F n‖ := by
    unfold G
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (taggedSlotMonomial_norm_le_one M id _)
  have hG' : ‖G n‖ₑ ≤ ‖F n‖ₑ := by simpa only [ofReal_norm_eq_enorm] using ENNReal.ofReal_le_ofReal hG
  exact hG'.trans (taggedNormalizedEndpointIntegral_enorm_le ((0:Fin 2),false) hr p (D n) (hD n) (hS n))

set_option maxHeartbeats 1300000 in
theorem taggedProjectedCovarianceSource4_eq_logSource (u : ℂ) (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : Fin 2 → ℂ) {G Q : Fin 2 → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    (M : ℕ) (A : Ω → C(T,ℂ)) (hAM : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω => (1+‖A ω‖)^d) P) {ε ρ γ δ t : ℝ}
    (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 < γ) (hδ : 0 < δ) (ht : t < wilsonFullEnd ε ρ γ)
    (hCorner : t ≠ wilsonShortEnd ε ρ)
    (hθ : 0 < (u * (wilsonHeatTime ε ρ γ t : ℂ) - (2 * δ * wilsonRadius ρ γ (wilsonHeatTime ε ρ γ t)^2:ℝ)).re)
    {τ : ℝ} (hτ : 0 < τ) (hτEq : τ = δ * wilsonRadius ρ γ (wilsonHeatTime ε ρ γ t)^2) :
    taggedProjectedCovarianceSource4 (P := P) hu huRe m G Q M hτ ρ γ δ (wilsonHeatTime ε ρ γ t) A =
      ((L^4:ℝ)⁻¹) • ∑ n : Fin 2 → Fin (M+1),
        (∫ z, wilsonLogEndpointSource (P := P) hu huRe m G Q (fun _ => M) (fun i => (n i:ℕ))
          (ρ := ρ) (γ := γ) hε hδ A t z) • taggedSlotMonomial M id (fun i => (n i:ℕ)) := by
  subst τ
  unfold taggedProjectedCovarianceSource4
  rw [taggedProjectedCovarianceConnectorSource4_eq_arrayIntegral]
  unfold taggedProjectionDegreeTuples
  congr 1
  apply Finset.sum_congr (by ext; simp)
  intro n _
  congr 1
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  let s := wilsonHeatTime ε ρ γ t
  let H (i : Fin 2) := compactTorusAngledWilsonConnector L ρ γ δ s u (m i)
  have h := wilsonLogEndpointSource_eq_split (P := P) hu huRe m hG hQ (fun _ => M) (fun i => (n i:ℕ))
    (fun i => Nat.le_of_lt_succ (n i).isLt) A hAM hMom z hε hρ hγ hδ ht hCorner hθ
  dsimp only at h
  rw [h]
  unfold wilsonEndpointSourceWithConnector4
  dsimp only
  have hRadius := wilsonRadius_heatTime hε hρ hγ ht
  simp only [hRadius,wilsonUpwardEndpointFamily_apply,wilsonLeftEndpointFamily_apply,wilsonRightEndpointFamily_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  refine .of_forall fun q => ?_
  dsimp only
  apply Finset.sum_congr rfl
  intro j _
  congr 2
  rw [← Finset.sum_attach]

set_option maxHeartbeats 1600000 in
set_option linter.unusedVariables false in
/-- The actual projected covariance source is bounded directly by the
low arity caps wherever the physical deconvolved connector is defined. -/
theorem taggedProjectedCovarianceSource4_of_actual_caps (p : ℕ) {ρ γ δ c : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hγ : 0 < γ) (hδ : 0 < δ) (hc : 0 < c) (hc₁ : c ≤ 1)
    (hSmall : 2*δ*(Real.exp (2*γ))^2 ≤ c/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℝ} [Fact (0 < L)] {B : ℝ} (hL : 1 ≤ L)
      (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P) {φ : Coordinates 4 → ℝ}
      (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
      (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
      (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
      (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
      (A : Ω → C(PAMTorus L,ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω:ℂ)) (hAM : StronglyMeasurable A)
      (hMom : ∀ d : ℕ, Integrable (fun ω => (1+‖A ω‖)^d) P)
      {u : ℂ} (hu : ‖u‖ = 1) (huSector : c ≤ u.re) (m : Fin 2 → ℂ) (hm : ∀ i, 1 ≤ (m i*u).re)
      {G Q : Fin 2 → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
      (M : ℕ) {ε t : ℝ} (hε : 0 < ε) (ht : t < wilsonFullEnd ε ρ γ) (hCorner : t ≠ wilsonShortEnd ε ρ),
      let r := wilsonLogRadius ε t
      let s := wilsonHeatTime ε ρ γ t
      let Y := wilsonLogArityCap (Ω := Ω) (L := L) (P := P) p hu (hc.trans_le huSector) m G Q M (ρ := ρ) (γ := γ) hε hδ A
      ∀ A₁ A₂ A₃ : ℝ, 0 ≤ A₁ → 0 ≤ A₂ → 0 ≤ A₃ →
        Y 1 t ≤ ENNReal.ofReal A₁ → Y 2 t ≤ ENNReal.ofReal A₂ → Y 3 t ≤ ENNReal.ofReal A₃ →
      (0 < (u * (s : ℂ) - (2 * δ * wilsonRadius ρ γ s^2 : ℝ)).re) →
      ∀ hτ : 0 < δ * wilsonRadius ρ γ s ^ 2,
        ‖taggedProjectedCovarianceSource4 (L := L) (P := P) hu (hc.trans_le huSector) m G Q M hτ ρ γ δ s A‖ ≤
          C*(A₃+2*A₁*A₂) := by
  obtain ⟨C,hC,hCap⟩ := wilsonLogEndpointSource_retained_arity_bound (P := P) p hρ hρ₁ hγ hδ hc hc₁ hSmall
  refine ⟨2*C,by positivity,?_⟩
  intro L hL₀ B hL W φ hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom u hu huSector m hm G Q hG hQ M ε t hε ht hCorner r s Y
    A₁ A₂ A₃ h₁ h₂ h₃ hY₁ hY₂ hY₃ hθ hτ
  let huRe := hc.trans_le huSector
  let D (n : Fin 2 → Fin (M+1)) := wilsonLogEndpointSource (P := P) hu huRe m G Q (fun _ => M)
    (fun i => (n i:ℕ)) (ρ := ρ) (γ := γ) hε hδ A t
  have hReg (n : Fin 2 → Fin (M+1)) :=
    wilsonLogEndpointSource_continuous_stationary_even hL W hφ hcφ hφM hB ξ hξ hVersion A hA
      hAM hMom hu huRe m hG hQ (fun _ => M) (fun i => (n i:ℕ))
      (fun i => Nat.le_of_lt_succ (n i).isLt) hε hγ hδ ht (0 : Fin 2)
  have hProj := taggedProjectedEndpointSum4_enorm_le (L := L) M p (wilsonLogRadius_pos hε t) D
    (fun n => (hReg n).1.measurable) (fun n => (hReg n).2.1)
  have hY {I : Type} [Fintype I] (root : I) (d : I → Fin 2) :=
    wilsonLogArityCap_bounds (P := P) p M hL W hφ hcφ hφM hB ξ hξ hVersion A hA hu huRe
      m hG hQ hε hδ t root d (ρ := ρ) (γ := γ)
  have hCap' := hCap hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom hu huSector m hm hG hQ M
    hε ht hCorner (0:Fin 2) (fun k => Y k t) (fun root d => hY root d)
  have hScale : aritySpatialScale r 2 = 1 := by norm_num [aritySpatialScale,Real.rpow_zero]
  have hCap₀ : (∑ n ∈ wilsonRetainedSlotDegrees (Fin 2) M, endpointAnchoredNorm r p (D n)) ≤
      ENNReal.ofReal C*2*(Y 3 t+(Y 1 t*Y 2 t+Y 2 t*Y 1 t)) := by
    change (∑ n ∈ wilsonRetainedSlotDegrees (Fin 2) M, aritySpatialScale r (Fintype.card (Fin 2)) *
      endpointAnchoredNorm r p (D n)) ≤ _ at hCap'
    simpa [hScale,Finset.sum_range_succ,← mul_assoc,add_comm,add_left_comm,add_assoc] using hCap'
  have hA₁₂ : 0 ≤ A₁*A₂ := mul_nonneg h₁ h₂
  have hCap₁ : ENNReal.ofReal C*2*(Y 3 t+(Y 1 t*Y 2 t+Y 2 t*Y 1 t)) ≤
      ENNReal.ofReal (2*C*(A₃+2*A₁*A₂)) := by
    calc
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal 2 *
        (ENNReal.ofReal A₃ + (ENNReal.ofReal A₁*ENNReal.ofReal A₂+ENNReal.ofReal A₂*ENNReal.ofReal A₁)) := by
          rw [show ENNReal.ofReal 2 = 2 by norm_num]
          exact mul_le_mul_left' (add_le_add hY₃ (add_le_add (mul_le_mul' hY₁ hY₂) (mul_le_mul' hY₂ hY₁))) _
      _ = _ := by
        rw [← ENNReal.ofReal_mul h₁,← ENNReal.ofReal_mul h₂,mul_comm A₂ A₁,
          ← ENNReal.ofReal_add hA₁₂ hA₁₂,← ENNReal.ofReal_add h₃ (add_nonneg hA₁₂ hA₁₂),
          ← ENNReal.ofReal_mul hC,← ENNReal.ofReal_mul (mul_nonneg hC (by norm_num))]
        congr 1
        ring
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ofReal_norm_eq_enorm,taggedProjectedCovarianceSource4_eq_logSource u hu huRe m hG hQ M A hAM hMom
    hε hρ hγ hδ ht hCorner hθ hτ rfl]
  exact hProj.trans (hCap₀.trans hCap₁)

set_option maxHeartbeats 1300000 in
set_option linter.unusedVariables false in
/-- The actual terminal resolvent comparison follows from the actual
one-, two-, and three-slot caps over the terminal clock. No independent
assumption on the projected tail derivative is needed. -/
theorem taggedProjectedCovariance4_resolvent_of_actual_caps (p : ℕ) {ρ γ δ c : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hγ : 0 < γ) (hδ : 0 < δ) (hc : 0 < c) (hc₁ : c ≤ 1)
    (hSmall : 2*δ*(Real.exp (2*γ))^2 ≤ c/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℝ} [Fact (0 < L)] {B : ℝ} (hL : 1 ≤ L)
      (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P) {φ : Coordinates 4 → ℝ}
      (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
      (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
      (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
      (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
      (A : Ω → C(PAMTorus L,ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω:ℂ)) (hAM : StronglyMeasurable A)
      (hMom : ∀ d : ℕ, Integrable (fun ω => (1+‖A ω‖)^d) P)
      {u : ℂ} (hu : ‖u‖ = 1) (huSector : c ≤ u.re) (m : Fin 2 → ℂ) (hm : ∀ i, 1 ≤ (m i*u).re)
      {G Q : Fin 2 → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
      (M : ℕ) {ε : ℝ} (hε : 0 < ε),
      let Y := wilsonLogArityCap (L := L) (P := P) p hu (hc.trans_le huSector) m G Q M (ρ := ρ) (γ := γ) hε hδ A
      ∀ A₁ A₂ A₃ : ℝ, 0 ≤ A₁ → 0 ≤ A₂ → 0 ≤ A₃ →
      (∀ t ∈ Ioo (wilsonShortEnd ε ρ) (wilsonFullEnd ε ρ γ),
        Y 1 t ≤ ENNReal.ofReal A₁ ∧ Y 2 t ≤ ENNReal.ofReal A₂ ∧ Y 3 t ≤ ENNReal.ofReal A₃) →
      ‖taggedProjectedCovarianceTerminal4 (P := P) hu (hc.trans_le huSector) m
          (fun i => zero_lt_one.trans_le (hm i)) G Q M A -
        taggedProjectedCovariance4 (P := P) hu (hc.trans_le huSector) m G Q M A (ρ^2)‖ ≤
        C*(A₃+2*A₁*A₂)*(2*γ) := by
  obtain ⟨C,hC,hSource⟩ := taggedProjectedCovarianceSource4_of_actual_caps (P := P) p hρ hρ₁ hγ hδ hc hc₁ hSmall
  refine ⟨C,hC,?_⟩
  intro L hL₀ B hL W φ hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom u hu huSector m hm G Q hG hQ M ε hε Y
    A₁ A₂ A₃ h₁ h₂ h₃ hY
  let huRe := hc.trans_le huSector
  have hSmall' : 2*δ*(Real.exp (2*γ))^2 ≤ u.re/2 := hSmall.trans (div_le_div_of_nonneg_right huSector (by norm_num))
  apply taggedProjectedCovariance4_terminal_tail_rate hu huRe m (fun i => zero_lt_one.trans_le (hm i)) hG hQ M
    A hAM hMom hε hρ hγ hδ hSmall' (by positivity)
  intro t ht s hτ
  obtain ⟨ha,hb,hc'⟩ := hY t ht
  exact hSource hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom hu huSector m hm hG hQ M hε ht.2 ht.1.ne.symm
    A₁ A₂ A₃ h₁ h₂ h₃ ha hb hc' (wilsonTailDeconvolvedWidth_pos hρ hγ hδ huRe hSmall' ht) hτ

end PAM4D
