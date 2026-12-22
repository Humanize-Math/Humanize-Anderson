import PAM4D.WilsonUVProjectedMeanDilation
import PAM4D.UVNoiseDilation
import PAM4D.UVStochasticBareEntry
import PAM4D.UVEndpointContinuity

/-!
# Physical complementary mean entry bound
-/

open Function MeasureTheory Polynomial Finset
open scoped BigOperators Classical ContinuousMap Polynomial ENNReal

noncomputable section
namespace PAM4D

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

set_option maxHeartbeats 1500000 in
theorem wilsonActualProjectedMean_entry (p : ℕ) {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ) :
    ∃ C D : ℝ, 1 ≤ C ∧ 0 ≤ D ∧ ∀ {V : Type} {L ε ρ γ : ℝ}
      [Fact (0 < L)] [Fact (0 < L/ε)] (hL : 1 ≤ L) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hερ : ε ≤ ρ)
      (hδ₁ : δ ≤ 1) (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
      (hφε : Continuous (uvDilationRealMollifier ε φ)) (hcφε : HasCompactSupport (uvDilationRealMollifier ε φ))
      {B B' : ℝ} (hM : Measurable (torusRealMollifier L (uvDilationRealMollifier ε φ)))
      (hB : ∀ a, |torusRealMollifier L (uvDilationRealMollifier ε φ) a| ≤ B)
      (hM' : Measurable (torusRealMollifier (L/ε) φ))
      (hB' : ∀ a, |torusRealMollifier (L/ε) φ a| ≤ B')
      (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (uncurry ξ))
      (hVer : ∀ x, ξ x =ᵐ[P] W.evaluate (mollifierNoiseTest hM hB x))
      (A : Ω → C(PAMTorus L,ℂ)) (hA : ∀ᵐ ω ∂P, ∀ x, A ω x = (ξ x ω : ℂ))
      {u : ℂ} (hu : ‖u‖ = 1) (hκu : κ ≤ u.re)
      (M : ℕ) (hM₂ : 2 ≤ M) (m g : V → ℂ) (Q : V → ℂ[X])
      (hm : ∀ i, 0 ≤ (m i * u).re) (hQ : ∀ i, VanishesBelow 2 (Q i)) {h q : ℝ},
      (∀ i, ‖g i‖ ^ 2 ≤ h) → (∀ i, uvTruncatedCoefficientL1 M (uvDilationBare ε (Q i)) ≤ q) →
      C ^ 2 * ((M : ℝ) + 1) * h ≤ 1/2 → C * q ≤ 1/2 →
      wilsonLogProjectedCap (P := P) p hu (hκ.trans_le hκu) m (fun i ↦ monomial 1 (g i)) Q M (ρ := ρ) (γ := γ)
        hε hδ A (k := 1) (by decide) 0 ≤ ENNReal.ofReal (D * (h + q ^ 2)) := by
  obtain ⟨C,hC,hUnit⟩ := uvOrderedBareEntryRemainderCoeff4_weighted_bound p hκ hφ hcφ
  obtain ⟨Cq,hCq,hNorm⟩ := wilsonUV_mean_projected_entry_le p hδ
  let D := Cq * (4*C^4)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨C,D,hC,hD,?_⟩
  intro V L ε ρ γ _ _ hL hε hε₁ hερ hδ₁ W hφε hcφε B B' hM hB hM' hB' ξ hξ hVer A hA u hu hκu M hM₂
    m g Q hm hQ h q hg hqM hSmall hBare
  let e := torusUVDilation L ε
  let huRe := hκ.trans_le hκu
  let W' := uvDilationWhiteNoise hε W
  let ξ' (x : PAMTorus (L/ε)) (ω : Ω) := ε ^ 2 * ξ (e x) ω
  let A' (ω : Ω) := uvDilationSample (ε := ε) (A ω)
  have hξ' : Measurable (uncurry ξ') := measurable_const.mul
    (hξ.comp ((e.continuous.measurable.comp measurable_fst).prodMk measurable_snd))
  have hVer' (x : PAMTorus (L/ε)) : ξ' x =ᵐ[P] W'.evaluate (mollifierNoiseTest hM' hB' x) := by
    have h : ξ' x =ᵐ[P] fun ω ↦ ε ^ 2 * W.evaluate (mollifierNoiseTest hM hB (e x)) ω :=
      (hVer (e x)).mono fun _ hω ↦ congrArg (fun r : ℝ ↦ ε ^ 2 * r) hω
    exact Filter.EventuallyEq.trans h (uvDilationNoise_ae_evaluate hε W φ hM hB hM' hB' x)
  have hA' : ∀ᵐ ω ∂P, ∀ x, A' ω x = (ξ' x ω : ℂ) := hA.mono fun ω hω x ↦ by
    change (ε : ℂ) ^ 2 * A ω (e x) = (((ε ^ 2 * ξ (e x) ω) : ℝ) : ℂ)
    rw [hω]
    push_cast
    rfl
  have hL' : 1 ≤ L/ε := (le_div_iff₀ hε).mpr (by simpa using hε₁.trans hL)
  let T' := PAMTorus (L/ε)
  let e₀ := wilsonCanonicalEndpointOrder 1 (by decide)
  let e₁ := wilsonMeanEndpointOrder
  let r := wilsonLogRadius ε 0
  have hr : r = ε := by simp [r,wilsonLogRadius]
  unfold wilsonLogProjectedCap
  apply iSup_le
  intro d
  let i := d 0
  let m' := (ε:ℂ)^2 * m i
  let Q' := uvDilationBare ε (Q i)
  let G := monomial 1 (g i)
  have hG : VanishesBelow 1 G := fun j hj ↦ coeff_monomial_of_ne _ (Nat.ne_of_gt hj)
  have hm' : 0 ≤ (m' * u).re := by
    simpa only [m', mul_assoc, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      using mul_nonneg (sq_nonneg ε) (hm i)
  have hQ' : VanishesBelow 2 Q' := by
    intro j hj
    simp only [Q',uvDilationBare,Polynomial.coeff_smul,hQ _ _ hj,smul_zero]
  let F (n : ℕ) := wilsonLogEndpointDensity (P := P) hu huRe (fun _ : Fin 1 ↦ m i) (fun _ ↦ G)
    (fun _ ↦ Q i) (fun _ ↦ M) (fun _ ↦ n) (ρ := ρ) (γ := γ) hε hδ A 0
  let F' (n : ℕ) := uvArityWhiteEndpointCumulant (P := P) hu huRe (fun _ : Fin 1 ↦ m') hδ (fun _ ↦ G) (fun _ ↦ Q')
    (fun _ ↦ M) (fun _ ↦ n) A'
  let H (n : ℕ) (z : Fin 1 × Bool → T') := F' n z + (Q'.coeff n) * wilsonFullHeatDiagonal δ z
  let K := uvOrderedBareEntryRemainderCoeff4 (L := L/ε) u m' δ φ uvBareEntryRoot uvBareEntryOrder (g i) Q' M
  have hReg (n : ℕ) := wilsonLogEndpointDensity_continuous_stationary_even hL W hφε hcφε hM hB
    ξ hξ hVer A hA hu huRe (fun _ : Fin 1 ↦ m i) (fun _ ↦ hG) (fun _ ↦ hQ i) (fun _ ↦ M) (fun _ ↦ n)
    (ρ := ρ) (γ := γ) hε hδ (0 : Fin 1) 0
  have hF'C (n : ℕ) : Continuous (F' n) := uvArityWhiteEndpointCumulant_continuous hL' W' hφ hcφ hM' hB' ξ' hξ' hVer'
    A' hA' hu huRe (fun _ : Fin 1 ↦ m') hδ (fun _ ↦ hG) (fun _ ↦ hQ') (fun _ ↦ M) (fun _ ↦ n) 0
  have hF'S (n : ℕ) := uvArityWhiteEndpointCumulant_stationary hL' W' hφ hcφ hM' hB' ξ' hξ' hVer'
    A' hA' hu huRe (fun _ : Fin 1 ↦ m') hδ (fun _ ↦ hG) (fun _ ↦ hQ') (fun _ ↦ M) (fun _ ↦ n) 0
  have hDiag (z : Fin 1 → T') : wilsonEndpointRelativeProfile e₁ (wilsonFullHeatDiagonal δ) z =
      physicalUVDiagonal4 (L/ε) δ (z 0) := by
    unfold wilsonEndpointRelativeProfile
    rw [wilsonFullHeatDiagonal_mean_eq_uv hδ]
    congr 1
    change z 0 - 0 = z 0
    exact sub_zero _
  have hR (n : ℕ) (hn : n ≤ M) : wilsonEndpointRelativeProfile e₁ (H n) = K n := by
    funext z
    change wilsonEndpointRelativeProfile e₁ (F' n) z + Q'.coeff n *
      wilsonEndpointRelativeProfile e₁ (wilsonFullHeatDiagonal δ) z = _
    rw [hDiag, ← uvArityRetainedWhiteEntry4_eq_one_relative hu huRe m' hδ G Q' M n A']
    rw [uvArityRetainedWhiteEntry4_eq_ordered_of_version hL' W' hφ hcφ hM' hB' ξ' hξ' hVer' A' hA'
      hu huRe m' hδ uvBareEntryRoot uvBareEntryOrder hG hQ' hn]
    rw [uvOrderedBareEntryCoeff4_split hL' hu huRe m' hδ hφ hcφ uvBareEntryRoot uvBareEntryOrder (g i) Q' hM₂ n z]
    exact sub_add_cancel _ _
  have hUnitNorm (n : ℕ) (hn : n ≤ M) : endpointAnchoredNorm 1 p (H n) =
      ENNReal.ofReal (uvWeightedL1 volume (uvExteriorWeight p) (K n)) := by
    have hHC : Continuous (H n) := (hF'C n).add (continuous_const.mul (wilsonFullHeatDiagonal_continuous hδ))
    have hHS (a : T') (z : Fin 1 × Bool → T') : H n (fun j ↦ a + z j) = H n z := by
      have hF : F' n (fun j ↦ a + z j) = F' n z := hF'S n a z
      simp only [H, hF, wilsonFullHeatDiagonal_stationary]
    have hRC := wilsonEndpointRelativeProfile_continuous e₁ hHC
    rw [← endpointAnchoredNorm_reindex 0 e₁ 1 p (H n) hHC.measurable hHS,
      ← wilsonEndpointRelativeProfile_lift_eq e₁ hHS, endpointAnchoredNorm_relativeLift zero_lt_one p hRC.measurable hRC,
      uvScaledExteriorWeight_one, hR n hn]
  have hEach (n : ℕ) (hn : n ≤ M) :
      aritySpatialScale ε 1 * wilsonProjectedEndpointNorm e₀ ε p (δ * ε^2) (F n) ≤
        ENNReal.ofReal Cq * ENNReal.ofReal (uvWeightedL1 volume (uvExteriorWeight p) (K n)) := by
    have hScale := fun z ↦ wilsonLogEndpointDensity_uvDilation (P := P) hε hερ hδ hu huRe
      (fun _ : Fin 1 ↦ m i) (fun _ ↦ G) (fun _ ↦ Q i) (fun _ ↦ M) (fun _ ↦ n) A z (ρ := ρ) (γ := γ)
    have h := hNorm hε e₀ (hReg n).1 (hF'C n) (hReg n).2.1 (by simpa only [Nat.mul_one] using hScale) ((Q i).coeff n)
    have hEl : (fun z : Fin 1 × Bool → T' ↦ F' n z + ((ε:ℂ)^2 * (Q i).coeff n) * wilsonFullHeatDiagonal δ z) = H n := by
      simp only [H,Q',uvDilationBare,Polynomial.coeff_smul,smul_eq_mul]
    rw [hEl,hUnitNorm n hn] at h
    exact h
  let S := wilsonRetainedSlotDegrees (Fin 1) M
  have hEqG (j : Fin 1) : g (d j) = g i := congrArg (g ∘ d) (Subsingleton.elim j 0)
  have hEqM (j : Fin 1) : m (d j) = m i := congrArg (m ∘ d) (Subsingleton.elim j 0)
  have hEqQ (j : Fin 1) : Q (d j) = Q i := congrArg (Q ∘ d) (Subsingleton.elim j 0)
  have hEqDen (n : Fin 1 → Fin (M+1)) :
      wilsonLogEndpointDensity (P := P) hu huRe (m ∘ d) ((fun i ↦ monomial 1 (g i)) ∘ d) (Q ∘ d)
        (fun _ ↦ M) (fun j ↦ (n j : ℕ)) (ρ := ρ) (γ := γ) hε hδ A 0 = F (n 0) := by
    unfold F
    rw [show (m ∘ d) = (fun _ : Fin 1 ↦ m i) from funext hEqM,
      show ((fun i ↦ monomial 1 (g i)) ∘ d) = (fun _ : Fin 1 ↦ G) from funext
        (fun j ↦ congrArg (monomial 1) (hEqG j)),
      show (Q ∘ d) = (fun _ : Fin 1 ↦ Q i) from funext hEqQ,
      show (fun j ↦ (n j : ℕ)) = fun _ : Fin 1 ↦ (n 0 : ℕ) from funext
        (fun j ↦ congrArg (fun c ↦ (n c : ℕ)) (Subsingleton.elim j 0))]
  let v (n : ℕ) := uvWeightedL1 volume (uvExteriorWeight p) (K n)
  have hv (n : ℕ) : 0 ≤ v n := integral_nonneg fun z ↦ mul_nonneg
    (zero_le_one.trans (uvExteriorWeight_one_le p z)) (norm_nonneg _)
  have hBound : (∑ n ∈ Finset.range (M+1), v n) ≤ 4 * C ^ 4 * (h + q ^ 2) :=
    (hUnit hL' hu hκu hm' hδ hδ₁ M uvBareEntryRoot uvBareEntryOrder (g i) Q' (hg i) (hqM i) hSmall hBare).2.1
  have hSub : S = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro n
    simp only [S,wilsonRetainedSlotDegrees,Finset.mem_filter,Finset.mem_univ,true_and,wilsonSlotTotalDegree,Fin.sum_univ_one]
    exact Nat.lt_succ_iff.mp (n 0).isLt
  have hSumeq : (∑ n ∈ S, v (n 0)) = ∑ n ∈ Finset.range (M+1), v n := by
    rw [hSub]
    let E := Equiv.funUnique (Fin 1) (Fin (M+1))
    have h := E.sum_comp (fun j : Fin (M+1) ↦ v j)
    change (∑ n : Fin 1 → Fin (M+1), v (n 0)) = _ at h
    exact h.trans (Fin.sum_univ_eq_sum_range v (M+1))
  have hF'₁ : (∑ n ∈ S, aritySpatialScale r 1 * wilsonProjectedEndpointNorm e₀ r p (δ * r^2) (F (n 0))) ≤
      ENNReal.ofReal Cq * ENNReal.ofReal (4 * C^4 * (h+q^2)) := by
    rw [hr]
    refine (Finset.sum_le_sum (fun n _ ↦ hEach (n 0) (Nat.lt_succ_iff.mp (n 0).isLt))).trans ?_
    rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ hv _), hSumeq]
    exact mul_le_mul_left' (ENNReal.ofReal_le_ofReal hBound) _
  have hEqual : (∑ n ∈ S, aritySpatialScale r 1 * endpointAnchoredNorm r p
      (wilsonRelativeLift (wilsonLogProjectedProfile (P := P) hu huRe m (fun i ↦ monomial 1 (g i)) Q M
        (ρ := ρ) (γ := γ) hε hδ A (by decide) 0 d n))) =
      ∑ n ∈ S, aritySpatialScale r 1 * wilsonProjectedEndpointNorm e₀ r p (δ * r^2) (F (n 0)) := by
    apply Finset.sum_congr rfl
    intro n _
    unfold wilsonLogProjectedProfile wilsonProjectedEndpointNorm
    rw [hEqDen]
  refine hEqual.le.trans (hF'₁.trans_eq ?_)
  rw [← ENNReal.ofReal_mul hCq]
  congr 1
  dsimp [D]
  ring

end PAM4D
