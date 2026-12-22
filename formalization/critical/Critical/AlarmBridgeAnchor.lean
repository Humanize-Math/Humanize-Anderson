import Critical.AlarmBridgeGrid
import Critical.AlarmBridgeCurve

/-! The derivative at the common measurement is obtained by varying
the measurement on the already selected section. All derivatives in the
hypotheses are derivatives of that section's actual readings. -/
noncomputable section
namespace Critical.LinearFlow.GridLine
open MeasureTheory Set Filter Topology Secant Coordinates
open Trajectory.Body.Link
open scoped NNReal Interval
set_option maxHeartbeats 365000

variable {N K W δ D β : ℝ} {a : Kinetic} {v : Fast} {j i k : ℕ}
    {p z : Record.Box}

def anchor (p z : Record.Box) (k i : ℕ) := matrix p z (node k i)

theorem at_node (e : Ends β D j p z) (hi : i < k) :
    ‖anchor p z k i‖ ≤ D / scale j :=
  e.matrix_close (segment_mem hi (left_mem_Icc.mpr zero_le_one))

theorem close_zero (e : Ends β D j p z) (w : Window D K (scale j)) (hi : i < k)
    (hn : 0 < N) (hl : N ≤ scale j) :
    ‖(0:Kinetic)-anchor p z k i‖ ≤ 2*N^(-(1/2:ℝ)) := by
  rw [zero_sub,norm_neg,Real.rpow_neg hn.le,← Real.sqrt_eq_rpow,← one_div (Real.sqrt N)]
  have he := one_div_le_one_div_of_le (Real.sqrt_pos.mpr hn) (Real.sqrt_le_sqrt hl)
  have h : 0 ≤ 1/Real.sqrt N := by positivity
  exact ((at_node e hi).trans w.small).trans (he.trans (by linarith only [h]))

theorem local_matrix (e : Ends β D j p z) (hn : 0 < N) (hu : scale j ≤ 2*N)
    (hD : 32*D ≤ scale j) (i : ℕ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    ‖matrix p z (segmentAt (count N) i t) - anchor p z (count N) i‖ ≤
      ((scale j)^4)⁻¹ := by
  have hp := scale_pos j
  have hk : 0 < (count N : ℝ) :=
    (pow_pos hn 4).trans_le (Nat.le_ceil _)
  have he : ‖z.coordinates-p.coordinates‖ ≤ 1/16 := by
    refine (norm_sub_le _ _).trans ((add_le_add e.last e.first).trans ?_)
    rw [← add_div,div_le_iff₀ hp]
    linarith only [hD]
  have hs : segmentAt (count N) i t - node (count N) i = t/(count N:ℝ) := by
    rw [node,segmentAt,segmentAt,part,div_eq_mul_inv]
    ring
  rw [anchor,matrix,matrix,add_sub_add_left_eq_sub,← sub_smul,hs,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg ht.1 hk.le)]
  refine (mul_le_mul (div_le_div_of_nonneg_right ht.2 hk.le) he (norm_nonneg _)
    (by positivity)).trans ?_
  have h₁ := (pow_le_pow_left₀ hp.le hu 4).trans
    (show (2*N)^4 ≤ 16*(count N:ℝ) by unfold count; linarith only [Nat.le_ceil (N^4)])
  rw [one_div,one_div,← mul_inv,← one_div,← one_div ((scale j)^4)]
  exact one_div_le_one_div_of_le (pow_pos hp 4) (by linarith only [h₁])

theorem segment_derivative (k i : ℕ) (t : ℝ) :
    HasDerivAt (segmentAt k i) (part k) t := by
  simpa only [one_mul,segmentAt] using (((hasDerivAt_id' t).const_add (i:ℝ)).mul_const (part k))

theorem fast_derivative (N : ℝ) (j : ℕ) (p z : Record.Box) (k i : ℕ)
    (c : ℝ → ℝ) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (hi : i < k)
    (e : Ends β D j p z) {M : ℝ} (w : Window D M (scale j)) (hb : β ≤ 1) :
    HasDerivAt
      (fun u => normalize N (Trajectory.Body.clock (curve j p z (segmentAt k i u,c u)))
        (Trajectory.Body.kinetic (curve j p z (segmentAt k i u,c u))))
      (part k • normalize N (Record.Box.clock j z - Record.Box.clock j p)
        (z.coordinates-p.coordinates)) t := by
  have hd := segment_derivative k i t
  have hc : HasDerivAt (fun u => time j p z (segmentAt k i u))
      (part k * (Record.Box.clock j z - Record.Box.clock j p)) t :=
    (hd.mul_const _).const_add _
  have hm : HasDerivAt (fun u => matrix p z (segmentAt k i u))
      (part k • (z.coordinates-p.coordinates)) t :=
    (hd.smul_const _).const_add _
  have h : HasDerivAt (fun u => normalize N (time j p z (segmentAt k i u))
      (matrix p z (segmentAt k i u)))
      (part k • normalize N (Record.Box.clock j z - Record.Box.clock j p)
        (z.coordinates-p.coordinates)) t := by
    change HasDerivAt _ (part k * (Record.Box.clock j z - Record.Box.clock j p),part k • N • (z.coordinates-p.coordinates)) _
    rw [smul_comm (part k) N]
    exact hc.prodMk (hm.const_smul N)
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
  rw [e.actual_clock w hb _ _ (segment_mem hi (Ioo_subset_Icc_self hu))]
  rfl

end Critical.LinearFlow.GridLine

