import FixedMass.PhysicalActivationRareIntake

/-! A failure of uniform continuation supplies a sequence on which
the microscopic ratio, threshold, and physical scale exponent converge. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped FixedMass Topology

noncomputable section
namespace FixedMass

theorem exists_physicalContinuation_failure_sequence
    {I : ℝ → Type*} (ε r z : ∀ L, I L → ℝ) {c z₁ : ℝ}
    (hc : 0 < c) (good : ∀ L, I L → Prop)
    (hScale : ∀ᶠ L : ℝ in atTop, ∀ i : I L,
      0 < ε L i ∧ ε L i < 1 ∧ c*ε L i ≤ r L i ∧ 0 ≤ z L i ∧ z L i ≤ z₁)
    (hFail : ¬ ∀ᶠ L : ℝ in atTop, ∀ i : I L, good L i) :
    ∃ (L : ℕ → ℝ) (i : ∀ n, I (L n)) (s w t : ℝ),
      Tendsto L atTop atTop ∧ (∀ n, ¬ good (L n) (i n)) ∧
      (∀ n, 0 < ε (L n) (i n) ∧ ε (L n) (i n) < 1 ∧
        c*ε (L n) (i n) ≤ r (L n) (i n) ∧ 0 ≤ z (L n) (i n) ∧ z (L n) (i n) ≤ z₁) ∧
      s ∈ Icc 0 c⁻¹ ∧ w ∈ Icc 0 z₁ ∧ t ∈ Icc 0 1 ∧
      Tendsto (fun n ↦ ε (L n) (i n)/r (L n) (i n)) atTop (𝓝 s) ∧
      Tendsto (fun n ↦ z (L n) (i n)) atTop (𝓝 w) ∧
      Tendsto (fun n ↦ scaleFraction (ε (L n) (i n)) c (r (L n) (i n))) atTop (𝓝 t) := by
  have hFreq : ∃ᶠ L : ℝ in atTop, ∃ i : I L, ¬ good L i := by
    exact (not_eventually.mp hFail).mono fun _ h ↦ not_forall.mp h
  have hFreq' := hFreq.and_eventually hScale
  have hData (n : ℕ) : ∃ L : ℝ, (n:ℝ) ≤ L ∧ ∃ i : I L, ¬ good L i ∧
      0 < ε L i ∧ ε L i < 1 ∧ c*ε L i ≤ r L i ∧ 0 ≤ z L i ∧ z L i ≤ z₁ := by
    obtain ⟨L,hLn,⟨i,hi⟩,hS⟩ := frequently_atTop.1 hFreq' (n:ℝ)
    exact ⟨L,hLn,i,hi,hS i⟩
  choose L hL i hBad hSc using hData
  have hLT : Tendsto L atTop atTop := tendsto_atTop_mono hL tendsto_natCast_atTop_atTop
  let A (n : ℕ) := (ε (L n) (i n)/r (L n) (i n),z (L n) (i n),
    scaleFraction (ε (L n) (i n)) c (r (L n) (i n)))
  let K := Icc (0:ℝ) c⁻¹ ×ˢ (Icc (0:ℝ) z₁ ×ˢ Icc (0:ℝ) 1)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hA (n : ℕ) : A n ∈ K := by
    rcases hSc n with ⟨hε,hε₁,hr,hz,hz₁⟩
    have hr₀ := (mul_pos hc hε).trans_le hr
    refine ⟨⟨div_nonneg hε.le hr₀.le,?_⟩,⟨hz,hz₁⟩,scaleFraction_mem hε hε₁ hc hr⟩
    calc
      _ ≤ ε (L n) (i n)/(c*ε (L n) (i n)) :=
        div_le_div_of_nonneg_left hε.le (mul_pos hc hε) hr
      _ = _ := by field_simp [hc.ne',hε.ne'] <;> ring
  obtain ⟨a,ha,θ,hθ,hLim⟩ := hK.tendsto_subseq hA
  refine ⟨L ∘ θ,fun n ↦ i (θ n),a.1,a.2.1,a.2.2,hLT.comp hθ.tendsto_atTop,
    fun n ↦ hBad (θ n),fun n ↦ hSc (θ n),ha.1,ha.2.1,ha.2.2,?_,?_,?_⟩
  · exact (continuous_fst.tendsto a).comp hLim
  · exact ((continuous_fst.comp continuous_snd).tendsto a).comp hLim
  · exact ((continuous_snd.comp continuous_snd).tendsto a).comp hLim

end FixedMass
