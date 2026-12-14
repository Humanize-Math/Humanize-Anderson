import Mathlib.Analysis.Normed.Operator.Compact
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Sequences

/-! Compact approximation for the fixed positive-scale resolvent
operators on expanding spatial domains in v9, §7. -/

open Filter Function Set
open scoped InnerProductSpace Topology

namespace FixedMass

variable {𝕜 H J : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup J] [InnerProductSpace 𝕜 J] [CompleteSpace J]

theorem tendsto_compact_apply_of_weak_inner (A : H →L[𝕜] J) (hA : IsCompactOperator A)
    (u : ℕ → H) (v : H) (B : ℝ) (hB : ∀ n, ‖u n‖ ≤ B)
    (hWeak : ∀ f : H, Tendsto (fun n ↦ ⟪f, u n⟫_𝕜) atTop (𝓝 ⟪f, v⟫_𝕜)) :
    Tendsto (fun n ↦ A (u n)) atTop (𝓝 (A v)) := by
  classical
  obtain ⟨K, hK, hRun⟩ := hA.image_closedBall_subset_compact B
  have hIn (n : ℕ) : A (u n) ∈ K := hRun ⟨u n, by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hB n, rfl⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hn
  let bad : Set J := {x | ε ≤ dist x (A v)}
  have hBad : IsClosed bad := isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hFreq : ∃ᶠ n in atTop, A (u n) ∈ K ∩ bad := by
    apply (not_eventually.mp hn).mono
    intro n h
    refine ⟨hIn n, ?_⟩
    change ε ≤ dist (A (u n)) (A v)
    exact le_of_not_gt h
  obtain ⟨y, hy, q, hq, hLim⟩ := (hK.inter_right hBad).isSeqCompact.subseq_of_frequently_in hFreq
  have hyEq : y = A v := by
    apply ext_inner_left (𝕜 := 𝕜)
    intro w
    have h₁ := ((innerSL 𝕜 w).continuous.tendsto y).comp hLim
    have h₂ := (hWeak (A.adjoint w)).comp hq.tendsto_atTop
    have h₂' : Tendsto (fun n ↦ ⟪w, A (u (q n))⟫_𝕜) atTop (𝓝 ⟪w, A v⟫_𝕜) := by
      simpa only [ContinuousLinearMap.adjoint_inner_left, Function.comp_def] using h₂
    exact tendsto_nhds_unique h₁ h₂'
  have h := hy.2
  change ε ≤ dist y (A v) at h
  rw [hyEq, dist_self] at h
  exact (not_le_of_gt hε) h

theorem tendsto_of_compact_operator_approximation (A : H →L[𝕜] J) (Aseq : ℕ → H →L[𝕜] J)
    (u : ℕ → H) (v : H) (B : ℝ) (hB : ∀ n, ‖u n‖ ≤ B)
    (hWeak : ∀ f : H, Tendsto (fun n ↦ ⟪f, u n⟫_𝕜) atTop (𝓝 ⟪f, v⟫_𝕜))
    (hApprox : ∀ ε > 0, ∃ T : H →L[𝕜] J, IsCompactOperator T ∧
      (∀ᶠ n in atTop, dist (Aseq n (u n)) (T (u n)) ≤ ε) ∧ dist (T v) (A v) ≤ ε) :
    Tendsto (fun n ↦ Aseq n (u n)) atTop (𝓝 (A v)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨T, hT, hLeft, hRight⟩ := hApprox (ε / 3) (by linarith)
  have hMiddle := (Metric.tendsto_nhds.mp (tendsto_compact_apply_of_weak_inner T hT u v B hB hWeak))
    (ε / 3) (by linarith)
  filter_upwards [hLeft, hMiddle] with n hl hm
  exact (dist_triangle4 (Aseq n (u n)) (T (u n)) (T v) (A v)).trans_lt
    (by linarith only [hl, hm, hRight])

end FixedMass
