import FixedMass.CovarianceClockDefectIntegral
import FixedMass.CovarianceRiccatiStability
import FixedMass.ScreeningClockEnvelope

/-! Uniform Riccati stability along the right-continuous screened
clock, keeping both the integrated drift envelope and actual jumps. -/

open Filter Function MeasureTheory Set
open scoped Interval

noncomputable section
namespace FixedMass

set_option maxHeartbeats 2400000 in
theorem covarianceClock_stability {t : ℕ → ℝ} (ht : StrictMono t) (h₀ : t 0 = 0)
    (n : ℕ) {S κ M J : ℝ} (hS : t n ≤ S) (hκ : 0 ≤ κ) (hM : 0 ≤ M) (hJ : 0 ≤ J)
    (b : ℕ → ℝ → ℂ) (q : ℝ → ℂ) (D : ℝ → ℝ) :
    let c (j : ℕ) := if j=n then S else t (j+1)
    let B (s : ℝ) := b (screeningClockPrefixIndex t n s) s
    (∀ j ≤ n, ContinuousOn (b j) (Icc (t j) (c j))) →
    (∀ j ≤ n, ∀ s ∈ Ioo (t j) (c j), DifferentiableAt ℝ (b j) s ∧ ‖deriv (b j) s-(κ : ℂ)*(b j s)^2‖ ≤ D s) →
    (∀ j ≤ n, ∀ s ∈ Icc (t j) (c j), ‖b j s‖ ≤ M) →
    (∀ j < n, ‖b (j+1) (t (j+1))-b j (t (j+1))‖ ≤ J) →
    IntervalIntegrable D volume 0 S → (∀ s ∈ Icc 0 S, 0 ≤ D s) →
    ContinuousOn q (Icc 0 S) → (∀ s ∈ Icc 0 S, ‖q s‖ ≤ M) →
    (∀ s ∈ Icc 0 S, q s = q 0+(∫ u in (0 : ℝ)..s,(κ : ℂ)*(q u)^2)) →
    ∀ s ∈ Icc 0 S, ‖B s-q s‖ ≤
      ((∫ u in (0 : ℝ)..S,D u)+(n : ℝ)*J+‖b 0 0-q 0‖)*Real.exp ((2*κ*M)*s) := by
  intro c B hC hA hBound hJump hDI hDP hqC hqB hqE
  let E (j : ℕ) (u : ℝ) := deriv (b j) u-(κ : ℂ)*(b j u)^2
  have hNS : 0 ≤ S := h₀ ▸ (ht.monotone (Nat.zero_le n)).trans hS
  have hB (s : ℝ) (hs : s ∈ Icc 0 S) : ‖B s‖ ≤ M := by
    exact hBound _ (screeningClockPrefixIndex_le t n s) _
      (screeningClockPrefixIndex_mem_interval (n := n) (t := t) (T := S) (h₀.symm ▸ hs))
  have hB₀ : B 0 = b 0 0 := by
    have hIdx : screeningClockPrefixIndex t n 0 = 0 :=
      screeningClockPrefixIndex_eq_of_mem ht.monotone (Nat.zero_le n) h₀.le
        (Or.inr (h₀ ▸ ht Nat.zero_lt_one))
    simp only [B,hIdx]
  have hBM : Measurable (fun s : Icc (0 : ℝ) S ↦ B s.1) := by
    rw [← h₀]
    exact measurable_screeningClockCurve t n S b
      (fun j hj ↦ (continuousOn_iff_continuous_restrict.mp (hC j hj)).measurable)
  have hqM : Measurable (fun s : Icc (0 : ℝ) S ↦ q s.1) :=
    (continuousOn_iff_continuous_restrict.mp hqC).measurable
  have hSub : IntervalIntegrable (fun u ↦ ‖B u-q u‖) volume 0 S := by
    refine intervalIntegrable_of_subtype_measurable_bounded (M := M+M) hNS _ (hBM.sub hqM).norm ?_
    intro u hu
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans (add_le_add (hB u hu) (hqB u hu))
  have hPowers (f : ℝ → ℂ) (hf : Measurable (fun s : Icc (0 : ℝ) S ↦ f s.1))
      (hF : ∀ s ∈ Icc 0 S, ‖f s‖ ≤ M) :
      IntervalIntegrable (fun u ↦ (κ : ℂ)*(f u)^2) volume 0 S := by
    refine intervalIntegrable_of_subtype_measurable_bounded (M := κ*M^2) hNS _
      ((hf.pow_const 2).const_mul _) ?_
    intro u hu
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hκ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hF u hu) 2) hκ
  have hD₀ : 0 ≤ (∫ u in (0 : ℝ)..S,D u)+(n : ℝ)*J := add_nonneg
    (intervalIntegral.integral_nonneg hNS hDP) (mul_nonneg (Nat.cast_nonneg _) hJ)
  have hApprox (s : ℝ) (hs : s ∈ Icc 0 S) :
      ‖B s-B 0-(∫ u in (0 : ℝ)..s,(κ : ℂ)*(B u)^2)‖ ≤ (∫ u in (0 : ℝ)..S,D u)+(n : ℝ)*J := by
    let l := screeningClockPrefixIndex t n s
    let d (j : ℕ) := if j=l then s else t (j+1)
    have hl : l ≤ n := screeningClockPrefixIndex_le t n s
    have hs' : s ∈ Icc (t 0) S := h₀.symm ▸ hs
    have hls : s ∈ Icc (t l) (c l) := screeningClockPrefixIndex_mem_interval hs'
    have hEnds (j : ℕ) (hj : j ≤ l) : t j ≤ d j ∧ d j ≤ c j ∧ d j ≤ s := by
      by_cases h : j=l
      · subst j
        simpa only [d,if_pos rfl] using And.intro hls.1 (And.intro hls.2 le_rfl)
      · have hjl : j < l := lt_of_le_of_ne hj h
        have hNe : j ≠ n := ne_of_lt (hjl.trans_le hl)
        refine ⟨?_,?_,?_⟩ <;> simp only [d,c,if_neg h,if_neg hNe]
        · exact ht.monotone (Nat.le_succ j)
        · rfl
        · exact (ht.monotone hjl).trans hls.1
    have hCs (j : ℕ) (hj : j ≤ l) : ContinuousOn (b j) (Icc (t j) (d j)) :=
      (hC j (hj.trans hl)).mono (Icc_subset_Icc_right (hEnds j hj).2.1)
    have hDs (j : ℕ) (hj : j ≤ l) (u : ℝ) (hu : u ∈ Ioo (t j) (d j)) : ‖E j u‖ ≤ D u :=
      (hA j (hj.trans hl) u ⟨hu.1,hu.2.trans_le (hEnds j hj).2.1⟩).2
    have hAs (j : ℕ) (hj : j ≤ l) (u : ℝ) (hu : u ∈ Ioo (t j) (d j)) :
        HasDerivAt (b j) ((κ : ℂ)*(b j u)^2+E j u) u := by
      have h := (hA j (hj.trans hl) u ⟨hu.1,hu.2.trans_le (hEnds j hj).2.1⟩).1.hasDerivAt
      convert h using 1
      dsimp only [E]
      ring
    have hPC (j : ℕ) (hj : j ≤ l) : ContinuousOn (fun u ↦ (κ : ℂ)*(b j u)^2) (Icc (t j) (d j)) :=
      continuousOn_const.mul ((hCs j hj).pow 2)
    have hIs (j : ℕ) (hj : j ≤ l) : IntervalIntegrable (fun u ↦ (κ : ℂ)*(b j u)^2) volume (t j) (d j) :=
      (hPC j hj).intervalIntegrable_of_Icc (hEnds j hj).1
    have hEs (j : ℕ) (hj : j ≤ l) : IntervalIntegrable (E j) volume (t j) (d j) := by
      have hRange : uIcc (t j) (d j) ⊆ uIcc (0 : ℝ) S := by
        rw [uIcc_of_le (hEnds j hj).1,uIcc_of_le hNS]
        exact Icc_subset_Icc (h₀ ▸ ht.monotone (Nat.zero_le j)) ((hEnds j hj).2.2.trans hs.2)
      exact intervalIntegrable_derivative_of_envelope (hEnds j hj).1 (b j) _
        (continuousOn_iff_continuous_restrict.mp (hPC j hj)).measurable (hDI.mono_set hRange) (hDs j hj)
    have hEnv (j : ℕ) (hj : j ≤ l) : Measurable (fun u : Icc (t j) (d j) ↦ E j u.1) := by
      exact ((measurable_deriv (b j)).comp measurable_subtype_coe).sub
        (continuousOn_iff_continuous_restrict.mp (hPC j hj)).measurable
    have hEq (u : ℝ) (hu : u ∈ Icc 0 s) : screeningClockPrefixIndex t l u = screeningClockPrefixIndex t n u :=
      screeningClockPrefixIndex_of_truncation hl ((monotone_screeningClockPrefixIndex t n) hu.2)
    have hDsI : IntervalIntegrable D volume (t 0) s := by
      rw [h₀]
      apply hDI.mono_set
      rw [uIcc_of_le hs.1,uIcc_of_le hNS]
      exact Icc_subset_Icc_right hs.2
    have hDef := (covarianceClock_integrated_defect_le l ht.monotone hls.1 b E hCs hAs hIs hEs).2.2
    have hEint' := (intervalIntegrable_screeningClockCurve_of_envelope l hs'.1 E hEnv hDs hDsI).2
    rw [h₀] at hDef hEint'
    have hPowEq : (∫ u in (0 : ℝ)..s,(κ : ℂ)*(b (screeningClockPrefixIndex t l u) u)^2) =
        ∫ u in (0 : ℝ)..s,(κ : ℂ)*(B u)^2 :=
      intervalIntegral.integral_congr fun u hu ↦ by dsimp only [B]; rw [hEq u (uIcc_of_le hs.1 ▸ hu)]
    change ‖b l s-b 0 0-(∫ u in (0 : ℝ)..s,(κ : ℂ)*(b (screeningClockPrefixIndex t l u) u)^2)‖ ≤ _ at hDef
    rw [hPowEq] at hDef
    rw [hB₀]
    refine hDef.trans (add_le_add (hEint'.trans ?_) ?_)
    · refine intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2 ?_ hDI
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with u hu
      exact hDP u ⟨hu.1.le,hu.2⟩
    · calc
        _ ≤ ∑ j ∈ Finset.range l,J := Finset.sum_le_sum fun j hj ↦ hJump j ((Finset.mem_range.mp hj).trans_le hl)
        _ = (l : ℝ)*J := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) hJ
  have hh := covariance_riccati_stability hNS hκ hM hD₀
    (fun s hs ↦ ⟨hB s hs,hqB s hs⟩) hSub (hPowers B hBM hB) (hPowers q hqM hqB) hApprox hqE
  simpa only [hB₀] using hh

end FixedMass
