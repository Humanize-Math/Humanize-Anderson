import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.Linarith

/-! A sequence that has convergent eventual approximants at arbitrarily
small uniform error is itself convergent. -/

open Filter
open scoped Topology

namespace FixedMass

theorem exists_tendsto_of_eventual_approximants {X : Type*} [PseudoMetricSpace X] [CompleteSpace X]
    (u : ℕ → X) (h : ∀ ε : ℝ, 0 < ε → ∃ (v : ℕ → X) (w : X), Tendsto v atTop (𝓝 w) ∧
      ∀ᶠ n in atTop, dist (u n) (v n) ≤ ε) :
    ∃ w, Tendsto u atTop (𝓝 w) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.2
  intro ε hε
  obtain ⟨v,w,hV,hClose⟩ := h (ε/5) (by linarith only [hε])
  have hVW := (Metric.tendsto_nhds.1 hV) (ε/5) (by linarith only [hε])
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hClose.and hVW)
  refine ⟨N,fun m hm n hn => ?_⟩
  have hm' := hN m hm
  have hn' := hN n hn
  have h₁ := dist_triangle (u m) (v m) (u n)
  have h₂ := dist_triangle (v m) w (u n)
  have h₃ := dist_triangle w (v n) (u n)
  rw [dist_comm w (v n),dist_comm (v n) (u n)] at h₃
  linarith only [hm'.1,hm'.2,hn'.1,hn'.2,h₁,h₂,h₃,hε]

end FixedMass
