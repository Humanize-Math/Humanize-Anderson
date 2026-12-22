import Critical.AlarmBridgeTangents

noncomputable section
namespace Critical.LinearFlow
open Set MeasureTheory Filter Coordinates Topology
open scoped NNReal
set_option maxHeartbeats 320000

variable {N K W δ D r : ℝ} {a : Kinetic} {v z y : Fast} {M : ℝ → Kinetic → Fast}

theorem Path.Bounds.inflate {p : Path} {k : ℝ} (h : p.Bounds k N r)
    (hk : k ≤ K) (hn : 0 ≤ N) (hr : 0 ≤ r) : p.Bounds K N r := by
  have hp := p.positive.le
  exact ⟨h.large.trans hk,h.drift.trans hk,h.inverse.trans hk,h.derivative.trans hk,
    h.upper.trans (mul_le_mul_of_nonneg_right hk hp),
    fun j hj t ht => (h.lower j hj t ht).trans (div_le_div_of_nonneg_right hk hp),
    h.last.trans (div_le_div_of_nonneg_right hk hp),h.duration.trans hk,
    h.initial.trans (mul_le_mul_of_nonneg_right hk hp),
    h.remainder.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hp) hr),
    h.scale.trans (mul_le_mul_of_nonneg_right hk hn)⟩

theorem AtAnchor.transfer (h : AtAnchor z v W (K/2) N r)
    (hh : ‖y-z‖ ≤ K/2*r*W) (hk : 0 ≤ K) (hn : 0 ≤ N) (hr : 0 ≤ r) (hw : 0 ≤ W) :
    AtAnchor y v W K N r := by
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs] at hh
  obtain ⟨hx,hy⟩ := max_le_iff.mp hh
  obtain ⟨hs,x,h₁,h₂⟩ := h
  have ht : K/2*r*W ≤ K*r*W := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (half_le_self hk) hr) hw
  refine ⟨?_,x,h₁.trans ht,?_⟩
  · rcases hs with ⟨h₀,h₃⟩|⟨p,b,hp,h₃,h₄,h₅⟩
    · rw [h₀,mul_zero] at hx
      exact Or.inl ⟨h₀,(sub_eq_zero.mp (abs_nonpos_iff.mp hx)).trans h₃⟩
    refine Or.inr ⟨p,b,hp.inflate (half_le_self hk) hn hr,h₃.trans ht,h₄.trans ht,?_⟩
    exact (abs_sub_le _ z.1 _).trans ((add_le_add hx h₅).trans_eq (by ring))
  exact (norm_sub_le_norm_sub_add_norm_sub _ z.2 _).trans ((add_le_add hy h₂).trans_eq (by ring))

namespace GridLine

/-- Only the measured values at the origin are passed to the line
integrator. A directional or full-space derivative estimate can be used
to bound their change. This avoids any choice of nonunique normal
derivatives on a one dimensional segment. -/
theorem frozen {A : ℝ → Fast}
    (hk : 0 ≤ K) (hn : 0 < N) (hw : 0 ≤ W)
    (hr : ∃ H : ℝ≥0, LipschitzOnWith H (fun t => M t 0) (Icc 0 1))
    (ha : ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 →
      AtAnchor (A t) v W (K/2) N (N^(-δ)) ∧
        ‖velocity M t 0 - A t‖ ≤ K/2*N^(-δ)*W) :
    Tests (fun t _ => M t 0) a v W K N δ := by
  refine ⟨hr,?_,(1/2-δ)/2,by linarith,?_⟩
  · filter_upwards [ha] with t ht h
    exact (ht h).1.transfer (ht h).2 hk hn.le (by positivity) hw
  refine ae_of_all _ (fun t _ => ?_)
  let ξ := (1/2-δ)/2
  change DifferentiableOn ℝ (fun _ : Kinetic => velocity M t 0) (segment ℝ a 0) ∧ _
  refine ⟨differentiableOn_const _,?_⟩
  intro u hu
  change ‖fderivWithin ℝ (fun _ : Kinetic => velocity M t 0) (segment ℝ a 0) u‖ ≤
    K*N^(2*ξ)*W
  rw [fderivWithin_const_apply,norm_zero]
  positivity

end GridLine
end Critical.LinearFlow

