import Critical.TransitArcClockExtension
import Critical.FastSection

noncomputable section
namespace Critical.LinearFlow
open Set MeasureTheory Filter Coordinates Topology
open scoped NNReal
set_option maxHeartbeats 320000

variable {N K W δ D r : ℝ} {a : Kinetic} {v z y : Fast} {M M' : ℝ → Kinetic → Fast}

theorem GridLine.Tests.agree (h : GridLine.Tests M a z W K N δ)
    (he : EqOn M M' (Icc 0 1)) :
    GridLine.Tests M' a z W K N δ := by
  have hh (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      GridLine.velocity M' t = GridLine.velocity M t := by
    funext x
    have hu : (fun s => M' s x) =ᶠ[𝓝 t] (fun s => M s x) := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
      exact congrFun (he hs).symm x
    exact hu.deriv_eq
  obtain ⟨⟨H,hH⟩,ha,ξ,hξ,hm⟩ := h
  refine ⟨⟨H,LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩,?_,ξ,hξ,?_⟩
  · simpa only [he hx,he hy] using hH.dist_le_mul x hx y hy
  · filter_upwards [ha] with t ht ht'
    rw [hh t ht']
    exact ht ht'
  filter_upwards [hm] with t ht ht'
  rw [hh t ht']
  exact ht ht'

namespace Meter
open GridLine
variable {C ξ : ℝ}

theorem Actual.extended (b : ClockExtension) (h : Actual M a z W K N δ b.D ξ)
    (hc : Control b.D C) (hn : 0 < N) (hk : 0 ≤ K) (hw : 0 ≤ W)
    (ha : ‖(0:Kinetic)-a‖ ≤ 2*N^(-(1/2:ℝ))) (hb : Budget C b.D K N δ ξ) :
    Tests (fun t _ => b.value N (M t 0)) a z W K N δ := by
  refine (h.frozen hc hn hk hw ha hb).agree ?_
  intro t ht
  funext u
  exact (b.in_box (N:=N) (h.fixed _ ht)).symm

end Meter
end Critical.LinearFlow
