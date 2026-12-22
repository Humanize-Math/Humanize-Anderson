import Critical.FastMix

noncomputable section
namespace Critical.LinearFlow
open Set MeasureTheory Filter Coordinates Topology
open scoped NNReal
set_option maxHeartbeats 320000

variable {N K W δ D r : ℝ} {a : Kinetic} {v z y : Fast} {M : ℝ → Kinetic → Fast}

namespace Meter
open GridLine
variable {C ξ t : ℝ} {x : Kinetic} {u : Fast}

/-- The output is scaled as in the Secant comparison. The input
contains N times the variance and the centered matrix entries. -/
def read (N : ℝ) (M : ℝ → Kinetic → Fast) (t : ℝ) (a : Kinetic) :=
  N • coordinates (M t a)

theorem read_velocity (hd : 0 < D) (hm : M t x ∈ box D)
    (hu : HasDerivAt (fun s => M s x) u t) :
    velocity (read N M) t x = N • tangent (M t x) u := by
  have he := ((smooth hd hm).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hu
  exact (he.const_smul N).deriv

structure Actual (M : ℝ → Kinetic → Fast) (a : Kinetic) (z : Fast)
    (W K N δ D ξ : ℝ) : Prop where
  regular : ∃ H : ℝ≥0, LipschitzOnWith H (fun t => M t 0) (Icc 0 1)
  fixed : ∀ t ∈ Icc (0:ℝ) 1, M t 0 ∈ box D
  arc : ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 → ∃ u v,
    HasDerivAt (fun s => M s 0) u t ∧ HasDerivAt (fun s => M s a) v t ∧
    Change D N W ξ a (M t 0) (M t a) u v ∧
    AtAnchor (N • tangent (M t a) v) z W (K/2) N (N^(-δ))

theorem Actual.regular_read (h : Actual M a z W K N δ D ξ) (hc : Control D C) :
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

theorem Actual.frozen (h : Actual M a z W K N δ D ξ) (hc : Control D C)
    (hn : 0 < N) (hk : 0 ≤ K) (hw : 0 ≤ W)
    (ha : ‖(0:Kinetic)-a‖ ≤ 2*N^(-(1/2:ℝ))) (hb : Budget C D K N δ ξ) :
    Tests (fun t _ => read N M t 0) a z W K N δ := by
  apply GridLine.frozen (M := read N M) (A := fun t => velocity (read N M) t a)
    hk hn hw (h.regular_read hc)
  filter_upwards [h.arc] with t ht h₀
  obtain ⟨u,v,hu,hv,hm,he⟩ := ht h₀
  rw [read_velocity hc.positive hm.fixed hu,read_velocity hc.positive hm.near hv]
  exact ⟨he,hm.affordable hc hn hw ha hb⟩

end Meter
end Critical.LinearFlow

