import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# Uniform probability bounds for random quadratic forms

The bounded tail sets are sequentially closed. Baire's theorem puts a
neighborhood inside one such set, and the quadratic identity moves it
to a neighborhood of zero.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace FixedMass

variable {Ω E I : Type*} [MeasurableSpace Ω] [TopologicalSpace E]

/-- Continuity of each sample gives lower semicontinuity of the strict
tail probability. This sequential form uses increasing measurable sets
of samples whose tail event has already stabilized. -/
theorem isClosed_probabilityTail_le [SequentialSpace E]
    (μ : Measure Ω) {X : E → Ω → ℝ}
    (hC : ∀ ω, Continuous fun f ↦ X f ω)
    (M : ℝ) (η : ℝ≥0∞) :
    IsClosed {f | μ {ω | M < |X f ω|} ≤ η} := by
  apply isSeqClosed_iff_isClosed.mp
  intro u f hu ht
  let A (j : ℕ) := {ω | M < |X (u j) ω|}
  let B (j : ℕ) := ⋂ k : ℕ, ⋂ _ : j ≤ k, A k
  have hBmono : Monotone B := by
    intro j k hjk ω hω
    refine mem_iInter.mpr fun l ↦ mem_iInter.mpr fun hkl ↦ ?_
    exact mem_iInter.mp (mem_iInter.mp hω l) (hjk.trans hkl)
  have hBη (j : ℕ) : μ (B j) ≤ η :=
    (measure_mono fun _ hω ↦ mem_iInter.mp (mem_iInter.mp hω j) le_rfl).trans (hu j)
  change μ {ω | M < |X f ω|} ≤ η
  calc
    _ ≤ μ (⋃ j, B j) := by
      apply measure_mono
      intro ω hω
      have hconv := (hC ω).abs.continuousAt.tendsto.comp ht
      obtain ⟨j, hj⟩ := eventually_atTop.mp (hconv.eventually (Ioi_mem_nhds hω))
      exact mem_iUnion.mpr ⟨j, mem_iInter.mpr fun k ↦ mem_iInter.mpr fun hk ↦ hj k hk⟩
    _ = ⨆ j, μ (B j) := hBmono.measure_iUnion
    _ ≤ η := iSup_le hBη

/-- Pointwise tightness of a family of continuous random quadratic probes
gives a tail bound uniform on one neighborhood of zero. -/
theorem quadraticTail_uniform_nhds_zero [AddCommGroup E] [IsTopologicalAddGroup E]
    [BaireSpace E] [SequentialSpace E]
    (μ : Measure Ω) {Q : I → E → Ω → ℝ}
    (hC : ∀ i ω, Continuous fun f ↦ Q i f ω)
    (hQuadratic : ∀ i f₀ f ω, 2 * Q i f ω =
      Q i (f₀ + f) ω + Q i (f₀ - f) ω - 2 * Q i f₀ ω)
    {η : ℝ≥0∞}
    (hTight : ∀ f, ∃ M : ℕ, ∀ i, μ {ω | (M : ℝ) < |Q i f ω|} ≤ η) :
    ∃ M : ℕ, ∃ U ∈ 𝓝 (0 : E), ∀ f ∈ U, ∀ i,
      μ {ω | 2 * (M : ℝ) < |Q i f ω|} ≤ η + η + η := by
  classical
  let S (M : ℕ) := {f | ∀ i, μ {ω | (M : ℝ) < |Q i f ω|} ≤ η}
  have hclosed (M : ℕ) : IsClosed (S M) := by
    have hS : S M = ⋂ i, {f | μ {ω | (M : ℝ) < |Q i f ω|} ≤ η} := by
      ext f
      simp [S]
    rw [hS]
    exact isClosed_iInter fun i ↦ isClosed_probabilityTail_le μ (hC i) M η
  have hcover : ⋃ M, S M = univ := by
    ext f
    simpa [S] using hTight f
  obtain ⟨M, f₀, hf₀⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  let U := (fun f : E ↦ f₀ + f) ⁻¹' interior (S M) ∩
    (fun f : E ↦ f₀ - f) ⁻¹' interior (S M)
  have hU : U ∈ 𝓝 (0 : E) := by
    have hOpen : IsOpen U := (isOpen_interior.preimage (continuous_const.add continuous_id)).inter
      (isOpen_interior.preimage (continuous_const.sub continuous_id))
    exact hOpen.mem_nhds ⟨by simpa using hf₀, by simpa using hf₀⟩
  refine ⟨M, U, hU, ?_⟩
  intro f hf i
  have hPlus := interior_subset hf.1 i
  have hMinus := interior_subset hf.2 i
  have hCenter := interior_subset hf₀ i
  let A := {ω | (M : ℝ) < |Q i (f₀ + f) ω|}
  let B := {ω | (M : ℝ) < |Q i (f₀ - f) ω|}
  let C := {ω | (M : ℝ) < |Q i f₀ ω|}
  have hsub : {ω | 2 * (M : ℝ) < |Q i f ω|} ⊆ (A ∪ B) ∪ C := by
    intro ω hω
    by_contra! h
    have hA : |Q i (f₀ + f) ω| ≤ M := le_of_not_gt (fun hn ↦ h (Or.inl (Or.inl hn)))
    have hB : |Q i (f₀ - f) ω| ≤ M := le_of_not_gt (fun hn ↦ h (Or.inl (Or.inr hn)))
    have hC' : |Q i f₀ ω| ≤ M := le_of_not_gt (fun hn ↦ h (Or.inr hn))
    have hEq := hQuadratic i f₀ f ω
    have hA' := abs_le.mp hA
    have hB' := abs_le.mp hB
    have hC'' := abs_le.mp hC'
    have hbound : |Q i f ω| ≤ 2 * (M : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
    exact (not_lt_of_ge hbound) hω
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add hPlus hMinus)) hCenter))

/-- In a space with increasing defining seminorms, the Baire estimate
gives one bound on an entire seminorm unit ball. -/
theorem quadraticTail_uniform_seminorm [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [BaireSpace E] [SequentialSpace E]
    {p : ℕ → Seminorm ℝ E} (hp : WithSeminorms p) (hMono : Monotone p)
    (μ : Measure Ω) {Q : I → E → Ω → ℝ}
    (hC : ∀ i ω, Continuous fun f ↦ Q i f ω)
    (hQuadratic : ∀ i f₀ f ω, 2 * Q i f ω =
      Q i (f₀ + f) ω + Q i (f₀ - f) ω - 2 * Q i f₀ ω)
    (hHomogeneous : ∀ i (a : ℝ) f ω, Q i (a • f) ω = a ^ 2 * Q i f ω)
    {η : ℝ≥0∞}
    (hTight : ∀ f, ∃ M : ℕ, ∀ i, μ {ω | (M : ℝ) < |Q i f ω|} ≤ η) :
    ∃ k : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ f, p k f ≤ 1 → ∀ i,
      μ {ω | A < |Q i f ω|} ≤ η + η + η := by
  obtain ⟨M, U, hU, hbound⟩ := quadraticTail_uniform_nhds_zero μ hC hQuadratic hTight
  obtain ⟨s, r, hr, hball⟩ := (hp.mem_nhds_iff 0 U).mp hU
  let k := s.sup id
  let a := r / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have haSq : 0 < a ^ 2 := pow_pos ha 2
  refine ⟨k, 2 * M / a ^ 2, by positivity, ?_⟩
  intro f hf i
  have hscale : a • f ∈ (s.sup p).ball 0 r := by
    rw [Seminorm.ball_zero_eq]
    apply Seminorm.finset_sup_apply_lt hr
    intro j hj
    have hle : p j f ≤ 1 := (hMono (Finset.le_sup (f := id) hj) f).trans hf
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos ha]
    exact (mul_le_of_le_one_right ha.le hle).trans_lt (by dsimp [a]; linarith)
  have hset : {ω | 2 * ↑M / a ^ 2 < |Q i f ω|} =
      {ω | 2 * ↑M < |Q i (a • f) ω|} := by
    ext ω
    simp only [mem_setOf_eq, hHomogeneous, abs_mul, abs_of_pos haSq, div_lt_iff₀ haSq,
      mul_comm (a ^ 2)]
  rw [hset]
  exact hbound _ (hball hscale) i

end FixedMass
