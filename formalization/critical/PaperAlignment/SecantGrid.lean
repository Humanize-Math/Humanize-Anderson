import PaperAlignment.SecantWindow
import Critical.AlarmBridgeAnchor

noncomputable section
namespace Critical.LinearFlow.GridLine
open MeasureTheory Set Filter Topology Secant Coordinates
open Trajectory.Body Trajectory.Body.Link.Chord
open scoped NNReal Interval
set_option maxHeartbeats 365000

variable {N K W δ D β L : ℝ} {a : Kinetic} {v : Fast} {i k : ℕ}
    {p z : Trajectory.Body}

def chordAnchor (p z : Trajectory.Body) (k i : ℕ) := mat p z (node k i)

theorem chord_node (e : Ends β D L p z) (hi : i < k) :
    ‖chordAnchor p z k i‖ ≤ D / L :=
  e.matrix_close (segment_mem hi (left_mem_Icc.mpr zero_le_one))
theorem chord_local (e : Ends β D L p z) (hn : 0 < N) (hu : L ≤ 2*N)
    (hD : 32*D ≤ L) (i : ℕ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    ‖mat p z (segmentAt (count N) i t) - chordAnchor p z (count N) i‖ ≤
      (L^4)⁻¹ := by
  have hp := e.pos
  have hk : 0 < (count N : ℝ) :=
    (pow_pos hn 4).trans_le (Nat.le_ceil _)
  have he : ‖(kinetic z)-(kinetic p)‖ ≤ 1/16 := by
    refine (norm_sub_le _ _).trans ((add_le_add e.last e.first).trans ?_)
    rw [← add_div,div_le_iff₀ hp]
    linarith only [hD]
  have hs : segmentAt (count N) i t - node (count N) i = t/(count N:ℝ) := by
    rw [node,segmentAt,segmentAt,part,div_eq_mul_inv]
    ring
  rw [chordAnchor,mat,mat,add_sub_add_left_eq_sub,← sub_smul,hs,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg ht.1 hk.le)]
  refine (mul_le_mul (div_le_div_of_nonneg_right ht.2 hk.le) he (norm_nonneg _)
    (by positivity)).trans ?_
  have h₁ := (pow_le_pow_left₀ hp.le hu 4).trans
    (show (2*N)^4 ≤ 16*(count N:ℝ) by unfold count; linarith only [Nat.le_ceil (N^4)])
  rw [one_div,one_div,← mul_inv,← one_div,← one_div (L^4)]
  exact one_div_le_one_div_of_le (pow_pos hp 4) (by linarith only [h₁])

theorem chord_derivative (N : ℝ) (p z : Trajectory.Body) (k i : ℕ)
    (c : ℝ → ℝ) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (hi : i < k)
    (e : Ends β D L p z) {M : ℝ} (w : Link.Window D M L) (hb : β ≤ 1) :
    HasDerivAt
      (fun u => normalize N (Trajectory.Body.clock (atMass p z (segmentAt k i u,c u)))
        (Trajectory.Body.kinetic (atMass p z (segmentAt k i u,c u))))
      (part k • normalize N ((clock z) - (clock p))
        ((kinetic z)-(kinetic p))) t := by
  have hd := segment_derivative k i t
  have hc : HasDerivAt (fun u => clockAt p z (segmentAt k i u))
      (part k * ((clock z) - (clock p))) t :=
    (hd.mul_const _).const_add _
  have hm : HasDerivAt (fun u => mat p z (segmentAt k i u))
      (part k • ((kinetic z)-(kinetic p))) t :=
    (hd.smul_const _).const_add _
  have h : HasDerivAt (fun u => normalize N (clockAt p z (segmentAt k i u))
      (mat p z (segmentAt k i u)))
      (part k • normalize N ((clock z) - (clock p))
        ((kinetic z)-(kinetic p))) t := by
    change HasDerivAt _ (part k * ((clock z) - (clock p)),part k • N • ((kinetic z)-(kinetic p))) _
    rw [smul_comm (part k) N]
    exact hc.prodMk (hm.const_smul N)
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
  rw [e.actual_clock w hb _ _ (segment_mem hi (Ioo_subset_Icc_self hu))]
  rfl

theorem chord_measured {ε : ℝ} {m : Kinetic}
    (hp : ‖m-kinetic p‖ ≤ N^(-ε)) (hz : ‖m-kinetic z‖ ≤ N^(-ε)) (hi : i < k) :
    ‖m - chordAnchor p z k i‖ ≤ 2*N^(-ε) := by
  let t := node k i
  have ht : t ∈ Icc (0:ℝ) 1 := segment_mem hi (left_mem_Icc.mpr zero_le_one)
  have he : m-chordAnchor p z k i = (1-t) • (m-kinetic p) + t • (m-kinetic z) := by
    unfold chordAnchor mat
    dsimp only [t]
    rw [sub_smul,one_smul,smul_sub,smul_sub,smul_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hz ht.1)).trans
      (by linarith only [(norm_nonneg _).trans hp])

end Critical.LinearFlow.GridLine
