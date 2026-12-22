import PAM4D.WilsonSectorActualUVHigh
import PAM4D.WilsonActualUVBareEntry
import PAM4D.WilsonActualUVProjectedMean
import PAM4D.WilsonSectorProjectedCapControl
import PAM4D.WilsonBareCap
import PAM4D.WilsonSectorActualLocalMean
import PAM4D.TorusBareEnvelope

/-!
# Simultaneous ultraviolet budgets for the terminal-normalized mixed-sector Wilson path
-/

open Function MeasureTheory Polynomial Finset
open scoped BigOperators Classical ContinuousMap Polynomial ENNReal

noncomputable section
namespace PAM4D

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

set_option maxHeartbeats 1000000 in
theorem wilsonSectorActualUVBudgets (p : ℕ) {c : ℝ} (hc : 0 < c) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ C D B₀ : ℝ, 1 ≤ C ∧ 0 ≤ D ∧ 0 ≤ B₀ ∧
      ∀ {V : Type} [Fintype V] [Nonempty V] {L ε ρ γ a₀ : ℝ} [Fact (0 < L)] [Fact (0 < L/ε)]
      (hL : 1 ≤ L) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hερ : ε ≤ ρ) (hγ : 0 < γ) (ha₀ : 0 < a₀)
      (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
      {B B' : ℝ} (hM : Measurable (torusRealMollifier L (realMollifierDilation4 ε φ)))
      (hB : ∀ a, |torusRealMollifier L (realMollifierDilation4 ε φ) a| ≤ B)
      (hM' : Measurable (torusRealMollifier (L/ε) φ))
      (hB' : ∀ a, |torusRealMollifier (L/ε) φ a| ≤ B')
      (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (uncurry ξ))
      (hVer : ∀ x, ξ x =ᵐ[P] W.evaluate (mollifierNoiseTest hM hB x))
      (A : Ω → C(PAMTorus L,ℂ)) (hA : ∀ᵐ ω ∂P, ∀ x, A ω x = (ξ x ω : ℂ))
      (hAM : StronglyMeasurable A) (hMom : ∀ n : ℕ, Integrable (fun ω ↦ (1+‖A ω‖)^n) P)
      (M : ℕ) (hM₂ : 2 ≤ M) (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huS : ∀ i, c ≤ (u i).re) (hm : ∀ i, 0 < (m i * u i).re)
      (g : ℝ) {h q : ℝ}, 0 ≤ h → 0 ≤ q → g^2 ≤ h →
      C^2 * ((M:ℝ)+1) * h ≤ 1/2 → C*q ≤ 1/2 → q^2 ≤ h →
      let huRe (i : V) := hc.trans_le (huS i)
      let K₀ (i : V) := angledConvolutionResolvent4 L (hu i) (huRe i) (m i) (hm i)
      let Q (i : V) := stochasticNormalizedBarePolynomial A hAM hMom (0 : PAMTorus L) M (K₀ i) g
      let G (_ : V) := monomial 1 (g : ℂ)
      let qBare := wilsonBareCap A hAM hMom M K₀ g ε
      let Y := wilsonSectorLogArityCap (P := P) p u m hu huRe hm hε hδ ρ γ a₀ G Q M A
      let Yp {k : ℕ} (hk : 0 < k) := wilsonSectorLogProjectedCap (P := P) p u m hu huRe hm G Q M hε hδ ρ γ a₀ A hk
      let a := (wilsonSectorLogLocalMeanCap (P := P) u m hu huRe hm G Q M hε hδ ρ γ a₀ A 0).toReal
      qBare ≤ q →
      (∀ k ≥ 2, (Y k 0).toReal ≤ B₀^k * (k.factorial:ℝ) * h^(k-1)) ∧
      ((Y 2 0).toReal ≤ D*h ∧ (Yp (k := 2) (by decide) 0).toReal ≤ D*h ∧
        (Yp (k := 1) (by decide) 0).toReal ≤ D*h) ∧ qBare ≤ D*h + a := by
  obtain ⟨Cx,hCx,hX⟩ := wilsonSectorLogArityCap_actual_uv (P := P) p hc hφ hcφ
  obtain ⟨Cy,Dy,hCy,hDy,hY⟩ := wilsonActualProjectedMean_entry (P := P) p hc hδ hφ hcφ
  obtain ⟨Cb,hCb,hBare⟩ := wilsonActualBareEntry_discrepancy (P := P) p hc hφ hcφ
  obtain ⟨Cq,hCq,hProject⟩ := wilsonSectorLogProjectedCap_le_full (P := P) p 3 hδ
  let C := max Cx (max Cy Cb)
  let B₀ := 8*Cx^4
  let D₂ := B₀^2*2
  let D := D₂ + Cq*D₂ + 2*Dy + 8*Cb^4
  have hC : 1 ≤ C := hCx.trans (le_max_left _ _)
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hD₂ : 0 ≤ D₂ := by dsimp [D₂]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨C,D,B₀,hC,hD,hB₀,?_⟩
  intro V _ _ L ε ρ γ a₀ _ _ hL hε hε₁ hερ hγ ha₀ W B B' hM hB hM' hB' ξ hξ hVer A hA hAM hMom M hM₂ u m hu huS hm
    g h q hh hq hg hSmall hSmallq hqSq huRe K₀ Q G qBare Y Yp a hqBare
  let T := PAMTorus L
  have hφε := realMollifierDilation4_continuous ε hφ
  have hcφε := realMollifierDilation4_hasCompactSupport hε hcφ
  have hShort : 0 ≤ wilsonShortEnd ε ρ :=
    Real.log_nonneg ((le_div_iff₀ hε).mpr (by simpa only [one_mul] using hερ))
  have hFull : 0 < wilsonSectorFullEnd ε ρ γ a₀ := by
    rw [wilsonSectorFullEnd_eq ha₀]
    exact add_pos_of_nonneg_of_pos hShort (by positivity)
  have hEntryEq (i : V) (n : ℕ) :
      wilsonSectorLogEndpointDensity (P := P) (fun _ : Fin 1 ↦ u i) (fun _ ↦ m i)
        (fun _ ↦ hu i) (fun _ ↦ huRe i) (fun _ ↦ hm i) hε hδ ρ γ a₀
        (fun _ ↦ G i) (fun _ ↦ Q i) (fun _ ↦ M) (fun _ ↦ n) A 0 =
      wilsonLogEndpointDensity (P := P) (hu i) (huRe i) (fun _ : Fin 1 ↦ m i)
        (fun _ ↦ G i) (fun _ ↦ Q i) (fun _ ↦ M) (fun _ ↦ n) (ρ := ρ) (γ := γ) hε hδ A 0 := by
    rw [wilsonSectorLogEndpointDensity_zero _ _ _ _ _ hε hδ hερ hγ ha₀]
    unfold wilsonSectorEntryEndpointDensity wilsonLogEndpointDensity
      wilsonStochasticEndpointPath wilsonSampleEndpointPath
    simp only [wilsonLogRadius, Real.exp_zero, mul_one, wilsonHeatTime, if_pos hShort, mul_zero]
  have hQ (i : V) : VanishesBelow 2 (Q i) :=
    stochasticNormalizedBarePolynomial_vanishesBelow_two W hM hB ξ hξ hVer A hA hAM hMom (hu i) (huRe i) (hm i) M g
  have hG (i : V) : VanishesBelow 1 (G i) := fun j hj ↦ coeff_monomial_of_ne _ (Nat.ne_of_gt hj)
  have hBudgetEq (i : V) : uvDilationBare ε (Q i) = (ε ^ 2 : ℝ) • Q i := by
    ext n
    simp only [uvDilationBare,Polynomial.coeff_smul,Complex.real_smul,Complex.ofReal_pow,smul_eq_mul]
  have hBudget (i : V) : uvTruncatedCoefficientL1 M (uvDilationBare ε (Q i)) ≤ q := by
    rw [hBudgetEq]
    exact (wilsonBareCap_label_le A hAM hMom M K₀ g ε i).trans hqBare
  have hgC : ‖(g:ℂ)‖^2 ≤ h := by simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using hg
  have hSmall_for {c : ℝ} (hc : 1 ≤ c) (hcc : c ≤ C) : c ^ 2 * ((M:ℝ)+1)*h ≤ 1/2 := by
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (zero_le_one.trans hc) hcc 2) (by positivity)) hh).trans hSmall
  have hSmallq_for {c : ℝ} (hc : c ≤ C) : c*q ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right hc hq).trans hSmallq
  have hCxC : Cx ≤ C := le_max_left _ _
  have hCyC : Cy ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCbC : Cb ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hx (k : ℕ) (hk : 2 ≤ k) : Y k 0 ≤ ENNReal.ofReal (B₀^k * (k.factorial:ℝ) * h^(k-1)) :=
    hX (ρ := ρ) (γ := γ) (a := a₀) hL hε hε₁ hερ hγ ha₀ hδ hδ₁ W hM hB hM' hB' ξ hξ hVer A hA
      M k hk u m (fun _ ↦ (g:ℂ)) Q hu huS hm hQ hh hq (fun _ ↦ hgC) hBudget
      (hSmall_for hCx hCxC) (hSmallq_for hCxC)
  have hx₂ : Y 2 0 ≤ ENNReal.ofReal (D₂*h) := by simpa only [D₂, Nat.factorial_succ, Nat.factorial_zero,
    Nat.reduceMul, Nat.cast_ofNat, Nat.reduceSub, pow_one] using hx 2 le_rfl
  have hy₂ := hProject hL W hφε hcφε hM hB ξ hξ hVer A hA u m hu huRe hm hG hQ M
    hε (k := 2) (by decide) (by decide) hFull
  have hy₂' : Yp (k := 2) (by decide) 0 ≤ ENNReal.ofReal (Cq * D₂ * h) := by
    rw [mul_assoc, ENNReal.ofReal_mul hCq]
    exact hy₂.trans (mul_le_mul_left' hx₂ _)
  have hy₁ : Yp (k := 1) (by decide) 0 ≤ ENNReal.ofReal (Dy*(h+q^2)) := by
    unfold Yp wilsonSectorLogProjectedCap
    apply iSup_le
    intro d
    let i := d 0
    have h := hY (V := Fin 1) (ρ := ρ) (γ := γ) hL hε hε₁ hερ hδ₁ W hφε hcφε hM hB hM' hB'
      ξ hξ hVer A hA (hu i) (huS i) M hM₂ (fun _ ↦ m i) (fun _ ↦ (g:ℂ)) (fun _ ↦ Q i)
      (fun _ ↦ (hm i).le) (fun _ ↦ hQ i) (fun _ ↦ hgC) (fun _ ↦ hBudget i)
      (hSmall_for hCy hCyC) (hSmallq_for hCyC)
    let w : Fin 1 → Fin 1 := id
    have h₀ := (le_iSup (fun d : Fin 1 → Fin 1 ↦ ∑ n ∈ wilsonRetainedSlotDegrees (Fin 1) M,
      aritySpatialScale (wilsonLogRadius ε 0) 1 * endpointAnchoredNorm (wilsonLogRadius ε 0) p
        (wilsonRelativeLift (wilsonLogProjectedProfile (P := P) (hu i) (huRe i) (fun _ : Fin 1 ↦ m i)
          (fun _ ↦ G i) (fun _ ↦ Q i) M (ρ := ρ) (γ := γ) hε hδ A (by decide) 0 d n))) w).trans h
    have hProfile (n : Fin 1 → Fin (M+1)) :
        wilsonSectorLogProjectedProfile (P := P) u m hu huRe hm G Q M hε hδ ρ γ a₀ A (by decide) 0 d n =
        wilsonLogProjectedProfile (P := P) (hu i) (huRe i) (fun _ : Fin 1 ↦ m i)
          (fun _ ↦ G i) (fun _ ↦ Q i) M (ρ := ρ) (γ := γ) hε hδ A (by decide) 0 w n := by
      have hd : d = fun _ ↦ i := funext fun a ↦ congrArg d (Subsingleton.elim a 0)
      have hn : (fun k : Fin 1 ↦ (n k : ℕ)) = fun _ ↦ (n 0 : ℕ) := funext fun a ↦ by rw [Subsingleton.elim a 0]
      unfold wilsonSectorLogProjectedProfile wilsonLogProjectedProfile
      rw [hn]
      conv_lhs => rw [hd]
      simp only [Function.comp_def]
      rw [hEntryEq i]
    simp only [hProfile]
    exact h₀
  have hD₂D : D₂ ≤ D := by dsimp only [D]; nlinarith only [mul_nonneg hCq hD₂,hDy,pow_nonneg (zero_le_one.trans hCb) 4]
  have hD₂' : Cq*D₂ ≤ D := by dsimp only [D]; nlinarith only [hD₂,hDy,pow_nonneg (zero_le_one.trans hCb) 4]
  have hDyD : 2*Dy ≤ D := by dsimp only [D]; nlinarith only [hD₂,mul_nonneg hCq hD₂,pow_nonneg (zero_le_one.trans hCb) 4]
  have hCbD : 8*Cb^4 ≤ D := by dsimp only [D]; nlinarith only [hD₂,mul_nonneg hCq hD₂,hDy]
  have hTwo (s : ℝ) (hs : 0 ≤ s) (h₂ : s*2 ≤ D) : s*(h+q^2) ≤ D*h :=
    (mul_le_mul_of_nonneg_left (add_le_add_left hqSq _) hs).trans
      (by rw [← two_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h₂ hh)
  have hReal (r : ℝ≥0∞) (s : ℝ) (h : r ≤ ENNReal.ofReal s) (hs : 0 ≤ s) : r.toReal ≤ s := by
    simpa only [ENNReal.toReal_ofReal hs] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  refine ⟨fun k hk ↦ hReal _ _ (hx k hk) (by positivity),⟨?_,?_,?_⟩,?_⟩
  · exact (hReal _ _ hx₂ (by positivity)).trans (mul_le_mul_of_nonneg_right hD₂D hh)
  · exact (hReal _ _ hy₂' (by positivity)).trans (mul_le_mul_of_nonneg_right hD₂' hh)
  · exact (hReal _ _ hy₁ (by positivity)).trans (hTwo Dy hDy (by simpa only [mul_comm Dy] using hDyD))
  let S := Finset.univ.filter (fun n : Fin (M+1) ↦ 0 < (n : ℕ))
  let Lm (i : V) (n : ℕ) :=
    ε^2 • ∫ z : Fin 1 → T, wilsonEndpointRelativeProfile wilsonMeanEndpointOrder
      (wilsonSectorLogEndpointDensity (P := P) (fun _ : Fin 1 ↦ u i) (fun _ ↦ m i)
        (fun _ ↦ hu i) (fun _ ↦ huRe i) (fun _ ↦ hm i) hε hδ ρ γ a₀
        (fun _ ↦ G i) (fun _ ↦ Q i) (fun _ ↦ M) (fun _ ↦ n) A 0) z
  let d (i : V) := ∑ n ∈ S, ‖Lm i n‖
  let a₀ := wilsonSectorLogLocalMeanCap (P := P) u m hu huRe hm G Q M hε hδ ρ γ a₀ A 0
  have he : a₀ = ⨆ i : V, ENNReal.ofReal (d i) := by
    unfold a₀ wilsonSectorLogLocalMeanCap
    apply iSup_congr
    intro i
    simp only [wilsonLogRadius, Real.exp_zero, mul_one, d, Lm, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)]
    rfl
  have hTop : a₀ ≠ ⊤ := by
    rw [he, ← Finset.sup'_univ_eq_ciSup]
    obtain ⟨i,_,h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : V ↦ ENNReal.ofReal (d i))
    rw [h]
    exact ENNReal.ofReal_ne_top
  have hda (i : V) : d i ≤ a := by
    have h := le_iSup (fun i : V ↦ ENNReal.ofReal (d i)) i
    rw [← he] at h
    have h₀ : 0 ≤ d i := Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _)
    simpa only [ENNReal.toReal_ofReal h₀] using ENNReal.toReal_mono hTop h
  unfold qBare wilsonBareCap
  apply Finset.sup'_le
  intro i _
  have hBoundBare := (hBare (ρ := ρ) (γ := γ) hL hε hε₁ hερ hδ hδ₁ W hφε hcφε hM hB hM' hB' ξ hξ hVer A hA
    (hu i) (huS i) M hM₂ (m i) (g:ℂ) (Q i) (hm i).le (hQ i) hgC (hBudget i)
    (hSmall_for hCb hCbC) (hSmallq_for hCbC)).2
  rw [hBudgetEq] at hBoundBare
  change uvTruncatedCoefficientL1 M (ε^2 • Q i) ≤ _ + ∑ n ∈ S, ‖ε^2 • ∫ z : Fin 1 → T,
    wilsonEndpointRelativeProfile wilsonMeanEndpointOrder
      (wilsonLogEndpointDensity (P := P) (hu i) (huRe i) (fun _ : Fin 1 ↦ m i)
        (fun _ ↦ G i) (fun _ ↦ Q i) (fun _ ↦ M) (fun _ ↦ (n:ℕ)) (ρ := ρ) (γ := γ) hε hδ A 0) z‖ at hBoundBare
  simp_rw [← hEntryEq i] at hBoundBare
  have hCbh : (4*Cb^4)*(h+q^2) ≤ D*h := hTwo (4*Cb^4) (by positivity) (by
    rw [show (4 * Cb^4) * 2 = 8*Cb^4 by ring]
    exact hCbD)
  exact hBoundBare.trans (add_le_add hCbh (hda i))

end PAM4D
