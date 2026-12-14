import FixedMass.PhysicalContinuationFailureSequence

/-! Compactness of the observed threshold and the two physical scale
parameters gives one strict ordinary estimate with a fixed rate. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3500 in
theorem eventually_physicalOrdinary_strict_of_three_sequence_cases
    {I : ℝ → Type*} (r z tail : ∀ ε, I ε → ℝ) {c z₁ rate : ℝ} (hc : 0 < c)
    (hScale : ∀ᶠ ε in cutoffFilter, ∀ i : I ε,
      0 < ε ∧ ε < 1 ∧ c*ε ≤ r ε i ∧ 0 < z ε i ∧ z ε i ≤ z₁) :
    let Fail (ε : ℕ → ℝ) (i : ∀ n, I (ε n)) :=
      Tendsto ε atTop cutoffFilter ∧
      (∀ n, 0 < ε n ∧ ε n < 1 ∧ c*ε n ≤ r (ε n) (i n) ∧ 0 < z (ε n) (i n) ∧ z (ε n) (i n) ≤ z₁) ∧
      (∀ n, Real.exp (-(rate*logCutoff (ε n)*(z (ε n) (i n))^2)) ≤ tail (ε n) (i n))
    (∀ ε i, Fail ε i → Tendsto (fun n ↦ z (ε n) (i n)) atTop (𝓝[>] (0:ℝ)) → False) →
    (∀ ε i {s w t : ℝ}, Fail ε i → 0 < s → w ∈ Ioc 0 z₁ → t ∈ Icc 0 1 →
      Tendsto (fun n ↦ ε n/r (ε n) (i n)) atTop (𝓝 s) →
      Tendsto (fun n ↦ z (ε n) (i n)) atTop (𝓝 w) →
      Tendsto (fun n ↦ scaleFraction (ε n) c (r (ε n) (i n))) atTop (𝓝 t) → False) →
    (∀ ε i {w t : ℝ}, Fail ε i → w ∈ Ioc 0 z₁ → t ∈ Icc 0 1 →
      Tendsto (fun n ↦ ε n/r (ε n) (i n)) atTop (𝓝 (0:ℝ)) →
      Tendsto (fun n ↦ z (ε n) (i n)) atTop (𝓝 w) →
      Tendsto (fun n ↦ scaleFraction (ε n) c (r (ε n) (i n))) atTop (𝓝 t) → False) →
    ∀ᶠ ε in cutoffFilter, ∀ i : I ε, tail ε i < Real.exp (-(rate*logCutoff ε*(z ε i)^2)) := by
  intro Fail hSmall hBounded hHigh
  by_contra hNo
  have hFreq : ∃ᶠ ε in cutoffFilter, ∃ i : I ε,
      Real.exp (-(rate*logCutoff ε*(z ε i)^2)) ≤ tail ε i := by
    refine (not_eventually.mp hNo).mono fun ε hε ↦ ?_
    obtain ⟨i,hi⟩ := not_forall.mp hε
    exact ⟨i,le_of_not_gt hi⟩
  have hChoose (n : ℕ) : ∃ ε : ℝ, (n:ℝ) ≤ logCutoff ε ∧
      ∃ i : I ε, (0 < ε ∧ ε < 1 ∧ c*ε ≤ r ε i ∧ 0 < z ε i ∧ z ε i ≤ z₁) ∧
      Real.exp (-(rate*logCutoff ε*(z ε i)^2)) ≤ tail ε i := by
    obtain ⟨ε,⟨⟨i,hi⟩,hε⟩,hL⟩ :=
      ((hFreq.and_eventually hScale).and_eventually (tendsto_logCutoff_atTop.eventually_ge_atTop (n:ℝ))).exists
    exact ⟨ε,hL,i,hε i,hi⟩
  choose ε hL i hε hFail using hChoose
  have hLn : Tendsto (fun n ↦ logCutoff (ε n)) atTop atTop :=
    tendsto_atTop_mono hL tendsto_natCast_atTop_atTop
  have hCut : Tendsto ε atTop cutoffFilter := by
    have h₀ : Tendsto (fun n ↦ Real.exp (-logCutoff (ε n))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hLn)
    have hε₀ : Tendsto ε atTop (𝓝 0) := h₀.congr fun n ↦ exp_neg_logCutoff (hε n).1
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ε hε₀
      (.of_forall fun n ↦ (hε n).1)
  let A (n : ℕ) := (ε n/r (ε n) (i n),z (ε n) (i n),scaleFraction (ε n) c (r (ε n) (i n)))
  let K := Icc (0:ℝ) c⁻¹ ×ˢ (Icc (0:ℝ) z₁ ×ˢ Icc (0:ℝ) 1)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hA (n : ℕ) : A n ∈ K := by
    obtain ⟨hε₀,hε₁,hr,hz,hz₁⟩ := hε n
    have hr₀ := (mul_pos hc hε₀).trans_le hr
    refine ⟨⟨div_nonneg hε₀.le hr₀.le,?_⟩,⟨hz.le,hz₁⟩,scaleFraction_mem hε₀ hε₁ hc hr⟩
    calc
      _ ≤ ε n/(c*ε n) := div_le_div_of_nonneg_left hε₀.le (mul_pos hc hε₀) hr
      _ = _ := by field_simp [hc.ne',hε₀.ne'] <;> ring
  obtain ⟨a,ha,θ,hθ,hLim⟩ := hK.tendsto_subseq hA
  let ε₀ := ε ∘ θ
  let i₀ (n : ℕ) := i (θ n)
  have hFail₀ : Fail ε₀ i₀ := ⟨hCut.comp hθ.tendsto_atTop,fun n ↦ hε (θ n),fun n ↦ hFail (θ n)⟩
  have hs : Tendsto (fun n ↦ ε₀ n/r (ε₀ n) (i₀ n)) atTop (𝓝 a.1) :=
    (continuous_fst.tendsto a).comp hLim
  have hz : Tendsto (fun n ↦ z (ε₀ n) (i₀ n)) atTop (𝓝 a.2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto a).comp hLim
  have ht : Tendsto (fun n ↦ scaleFraction (ε₀ n) c (r (ε₀ n) (i₀ n))) atTop (𝓝 a.2.2) :=
    ((continuous_snd.comp continuous_snd).tendsto a).comp hLim
  rcases ha with ⟨haS,haZ,haT⟩
  rcases haZ.1.eq_or_lt with hzZero|hzPos
  · have hZ : Tendsto (fun n ↦ z (ε₀ n) (i₀ n)) atTop (𝓝 (0:ℝ)) := by
      simpa only [← hzZero] using hz
    exact hSmall ε₀ i₀ hFail₀ (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hZ
      (.of_forall fun n ↦ (hε (θ n)).2.2.2.1))
  · rcases haS.1.eq_or_lt with hsZero|hsPos
    · exact hHigh ε₀ i₀ hFail₀ ⟨hzPos,haZ.2⟩ haT (by simpa only [← hsZero] using hs) hz ht
    · exact hBounded ε₀ i₀ hFail₀ hsPos ⟨hzPos,haZ.2⟩ haT hs hz ht

end FixedMass
