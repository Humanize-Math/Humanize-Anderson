import PAM4D.TaggedProjectedPath
import PAM4D.TaggedMixed22Contraction

/-!
# Actual real short-clock specialization of the covariance source
-/

open Filter Function MeasureTheory Finset Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial Topology

noncomputable section

namespace PAM4D

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {L : ℝ} [Fact (0 < L)]

/-- On the head of the actual real Wilson path, the deconvolved
connector agrees exactly with the massive heat used in the tagged
third-profile and singleton estimates. -/
theorem compactTorusAngledWilsonConnector_real_short {ρ γ δ s : ℝ} (hs : 0 < s) (hShort : s ≤ ρ ^ 2)
    (m : ℂ) (d : PAMTorus L) :
    compactTorusAngledWilsonConnector L ρ γ δ s 1 m d = taggedMixed22Head4 δ (Real.sqrt s) m d := by
  unfold compactTorusAngledWilsonConnector wilsonRadius wilsonAmplitude wilsonClockJacobian taggedMixed22Head4
  simp only [if_pos hShort, mul_one, one_mul, Real.sq_sqrt hs.le]
  have hWidth : (s : ℂ) - (2 * δ * s : ℝ) = (((1 - 2 * δ) * s : ℝ) : ℂ) := by push_cast; ring
  rw [hWidth, compactTorusComplexHeat4_real_time]
  rw [neg_mul]

theorem wilsonHeatTime_short_exact {ε ρ γ t : ℝ} (hε : 0 < ε) (hρ : 0 < ρ)
    (ht : t < wilsonShortEnd ε ρ) :
    wilsonHeatTime ε ρ γ t = (ε * Real.exp t) ^ 2 ∧ wilsonHeatTime ε ρ γ t ≤ ρ ^ 2 := by
  have he : Real.exp (wilsonShortEnd ε ρ) = ρ / ε := Real.exp_log (div_pos hρ hε)
  have hr : ε * Real.exp t ≤ ρ := by
    have h := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht.le) hε.le
    rwa [he, mul_div_cancel₀ _ hε.ne'] at h
  have hs : wilsonHeatTime ε ρ γ t = (ε * Real.exp t) ^ 2 := by
    rw [wilsonHeatTime, if_pos ht.le, mul_pow, ← Real.exp_nat_mul]
    norm_num
  exact ⟨hs, hs.trans_le (pow_le_pow_left₀ (by positivity) hr 2)⟩

set_option maxHeartbeats 1200000 in
/-- The short-clock derivative in the finite retained two-tag algebra
uses the real shortened heat connector at each incident mass. -/
theorem taggedProjectedCovariance4_hasDerivAt_real_short
    (m : Fin 2 → ℂ) {G Q : Fin 2 → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    (M : ℕ) (A : Ω → C(PAMTorus L, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω => (1 + ‖A ω‖) ^ d) P)
    {ε ρ γ δ t : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 < γ) (hδ : 0 < δ) (hδh : δ < 1 / 2)
    (ht : t < wilsonShortEnd ε ρ) :
    let r := ε * Real.exp t
    let hτ : 0 < δ * r ^ 2 := by dsimp [r]; positivity
    HasDerivAt (fun v => taggedProjectedCovariance4 (P := P) (u := 1) (by simp) (by simp) m G Q M A
      (wilsonHeatTime ε ρ γ v))
      (taggedProjectedCovarianceConnectorSource4 (P := P) (u := 1) (by simp) (by simp) m G Q M hτ
        (r^2) A (fun i => taggedMixed22Head4 δ r (m i))) t := by
  intro r hτ
  have hr : 0 < r := by dsimp [r]; positivity
  let s := wilsonHeatTime ε ρ γ t
  obtain ⟨hs, hShort⟩ := wilsonHeatTime_short_exact hε hρ (γ := γ) ht
  change s = r^2 at hs
  change s ≤ ρ^2 at hShort
  have hspos : 0 < s := hs.symm ▸ (by positivity : 0 < r^2)
  have hFull : t < wilsonFullEnd ε ρ γ := by
    apply ht.trans
    unfold wilsonFullEnd
    exact lt_add_of_pos_right _ (by positivity)
  have hRadius : wilsonRadius ρ γ s = r := wilsonRadius_heatTime hε hρ hγ hFull
  have hθ : 0 < ((1 : ℂ) * (s : ℂ) - (2 * δ * wilsonRadius ρ γ s ^ 2 : ℝ)).re := by
    rw [hRadius, hs]
    simp only [one_mul, Complex.sub_re, Complex.ofReal_re]
    rw [show r^2 - 2*δ*r^2 = (1-2*δ)*r^2 by ring]
    exact mul_pos (by linarith) (by positivity)
  have hConn : (fun i : Fin 2 => compactTorusAngledWilsonConnector L ρ γ δ s 1 (m i)) =
      fun i => taggedMixed22Head4 δ r (m i) := by
    funext i d
    rw [compactTorusAngledWilsonConnector_real_short hspos hShort, hs, Real.sqrt_sq hr.le]
  have hτ' : 0 < δ * wilsonRadius ρ γ s ^ 2 := by rw [hRadius]; exact hτ
  have h : HasDerivAt (fun v => taggedProjectedCovariance4 (P := P) (u := 1) (by simp) (by simp) m G Q M A
      (wilsonHeatTime ε ρ γ v))
      (taggedProjectedCovarianceSource4 (P := P) (u := 1) (by simp) (by simp) m G Q M hτ' ρ γ δ s A) t :=
    taggedProjectedCovariance4_hasDerivAt_frozen_source (P := P) (u := 1) (by simp) (by simp)
      m hG hQ M A hA hMom hε hρ hγ hδ hFull ht.ne hθ
  rw [taggedProjectedCovarianceSource4] at h
  rw [hConn] at h
  have he : δ * wilsonRadius ρ γ s ^ 2 = δ * r ^ 2 := congrArg (fun x : ℝ => δ*x^2) hRadius
  have hSource : taggedProjectedCovarianceConnectorSource4 (P := P) (u := 1) (by simp) (by simp) m G Q M hτ'
      s A (fun i => taggedMixed22Head4 δ r (m i)) =
      taggedProjectedCovarianceConnectorSource4 (P := P) (u := 1) (by simp) (by simp) m G Q M hτ
        (r^2) A (fun i => taggedMixed22Head4 δ r (m i)) := by
    congr 1
  exact hSource ▸ h

omit [IsProbabilityMeasure P] in
/-- In the covariance hierarchy there are exactly two binary blocks at
each split slot. The two orientations keep the incident mass at that
slot. -/
theorem wilsonEndpointSourceWithConnector4_twoSlots (m : Fin 2 → ℂ) (G Q : Fin 2 → ℂ[X])
    (M n : Fin 2 → ℕ) {τ : ℝ} (hτ : 0 < τ) (s : ℝ) (A : Ω → C(PAMTorus L, ℂ))
    (x y : Fin 2 → PAMTorus L) (H : Fin 2 → PAMTorus L → ℂ) :
    let X (i : Fin 2) (ω : Ω) := wilsonSmoothedVertexEndpoint (u := 1) (by simp) (by simp)
      (m i) (G i) (Q i) (M i) (n i) hτ s (A ω) (x i) (y i)
    let l (i : Fin 2) (j : ℕ) (η : PAMTorus L) (ω : Ω) :=
      wilsonSmoothedVertexEndpoint (u := 1) (by simp) (by simp) (m i) (G i) (Q i) (M i) j hτ s (A ω) (x i) η
    let r (i : Fin 2) (j : ℕ) (ζ : PAMTorus L) (ω : Ω) :=
      wilsonSmoothedVertexEndpoint (u := 1) (by simp) (by simp) (m i) (G i) (Q i) (M i) j hτ s (A ω) ζ (y i)
    wilsonEndpointSourceWithConnector4 (P := P) (u := 1) (by simp) (by simp) m G Q M n hτ s A x y H =
      ∑ i, ∫ z : PAMTorus L × PAMTorus L, ∑ j : {ab // ab ∈ antidiagonal (n i)},
        H i (z.1 - z.2) *
          (wilsonTwoRootDensity (P := P) X (l i j.1.1 z.1) (r i j.1.2 z.2) ({i+1} : Finset (Fin 2)) +
            wilsonOneRootDensity (P := P) X (l i j.1.1 z.1) ∅ *
              wilsonOneRootDensity (P := P) X (r i j.1.2 z.2) ({i+1} : Finset (Fin 2)) +
            wilsonOneRootDensity (P := P) X (l i j.1.1 z.1) ({i+1} : Finset (Fin 2)) *
              wilsonOneRootDensity (P := P) X (r i j.1.2 z.2) ∅) ∂(volume.prod volume) := by
  intro X l r
  have hRemaining (i : Fin 2) : hierarchyRemaining i = ({i + 1} : Finset (Fin 2)) := by
    ext j
    simp only [hierarchyRemaining, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton]
    fin_cases i <;> fin_cases j <;> decide
  have hPower (i : Fin 2) : (hierarchyRemaining i).powerset = {∅, ({i + 1} : Finset (Fin 2))} := by
    rw [hRemaining]
    ext A
    simp only [Finset.mem_powerset, Finset.subset_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
  unfold wilsonEndpointSourceWithConnector4
  dsimp only
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  refine .of_forall fun z => Finset.sum_congr rfl fun j _ => ?_
  rw [hPower, hRemaining, Finset.sum_pair]
  · simp only [Finset.sdiff_empty, Finset.sdiff_self]
    ring
  · exact (Finset.singleton_ne_empty (i+1)).symm

end PAM4D
