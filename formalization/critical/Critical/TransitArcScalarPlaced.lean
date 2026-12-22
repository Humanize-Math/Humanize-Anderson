import Critical.TransitArcExtendedSection

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Coordinates Topology GridLine
open scoped NNReal
set_option maxHeartbeats 320000

variable {N K W δ D C ξ : ℝ} {a : Kinetic} {z : Fast} {M : ℝ → Kinetic → Fast}

/-- The auxiliary measurement matrix may be chosen separately at each
differentiation point. The observed curve always has reference zero. -/
structure Placed (M : ℝ → Kinetic → Fast) (z : Fast) (W K N δ D ξ : ℝ) : Prop where
  regular : ∃ H : ℝ≥0, LipschitzOnWith H (fun t => M t 0) (Icc 0 1)
  fixed : ∀ t ∈ Icc (0:ℝ) 1, M t 0 ∈ box D
  arc : ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 → ∃ x u v,
    ‖(0:Kinetic)-x‖ ≤ 2*N^(-(1/2:ℝ)) ∧
    HasDerivAt (fun s => M s 0) u t ∧
    Change D N W ξ x (M t 0) (M t x) u v ∧
    AtAnchor (N • tangent (M t x) v) z W (K/2) N (N^(-δ))

theorem Placed.regular_read (h : Placed M z W K N δ D ξ) (hc : Control D C) :
    ∃ H : ℝ≥0, LipschitzOnWith H (fun t => read N M t 0) (Icc 0 1) := by
  obtain ⟨H,hH⟩ := h.regular
  have hp := zero_lt_one.trans_le hc.large
  refine ⟨⟨‖N‖*(C*H),by positivity⟩,LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_⟩
  rw [dist_eq_norm,read,read,← smul_sub,norm_smul]
  have he : ‖M s 0-M t 0‖ ≤ H*dist s t := by rw [← dist_eq_norm]; exact hH.dist_le_mul _ hs _ ht
  exact (mul_le_mul_of_nonneg_left ((hc.change (h.fixed _ hs) (h.fixed _ ht)).trans
    (mul_le_mul_of_nonneg_left he hp.le)) (norm_nonneg _)).trans_eq (by
      change _ = ‖N‖*(C*H)*dist s t
      ring)

theorem Placed.frozen (h : Placed M z W K N δ D ξ) (hc : Control D C)
    (hn : 0 < N) (hk : 0 ≤ K) (hw : 0 ≤ W) (hb : Budget C D K N δ ξ) :
    Tests (fun t _ => read N M t 0) a z W K N δ := by
  refine ⟨h.regular_read hc,?_,(1/2-δ)/2,by linarith,?_⟩
  · filter_upwards [h.arc] with t ht ht'
    obtain ⟨x,u,v,hx,hu,hm,he⟩ := ht ht'
    change AtAnchor (GridLine.velocity (read N M) t 0) z W K N (N^(-δ))
    rw [read_velocity hc.positive hm.fixed hu]
    exact he.transfer (hm.affordable hc hn hw hx hb) hk hn.le (by positivity) hw
  refine ae_of_all _ (fun t _ => ?_)
  let ξ₀ := (1/2-δ)/2
  change DifferentiableOn ℝ (fun _ : Kinetic => GridLine.velocity (read N M) t 0)
    (segment ℝ a 0) ∧ _
  refine ⟨differentiableOn_const _,?_⟩
  intro u hu
  change ‖fderivWithin ℝ (fun _ : Kinetic => GridLine.velocity (read N M) t 0)
    (segment ℝ a 0) u‖ ≤ K*N^(2*ξ₀)*W
  rw [fderivWithin_const_apply,norm_zero]
  positivity

theorem Placed.extended (b : ClockExtension) (h : Placed M z W K N δ b.D ξ)
    (hc : Control b.D C) (hn : 0 < N) (hk : 0 ≤ K) (hw : 0 ≤ W)
    (hb : Budget C b.D K N δ ξ) :
    Tests (fun t _ => b.value N (M t 0)) a z W K N δ := by
  refine (h.frozen hc hn hk hw hb).agree ?_
  intro t ht
  funext u
  exact (b.in_box (N:=N) (h.fixed _ ht)).symm

end Critical.LinearFlow.Meter
