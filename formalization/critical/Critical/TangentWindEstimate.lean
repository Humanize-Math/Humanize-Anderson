import Critical.TangentWindKernel

noncomputable section
namespace Critical.TwoLoop.Return.Difference.Fourth.Wind
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovWindEstimateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
local notation "X" => PAM4D.Coordinates 4
variable {n p q : ℕ} {a b c r s w : ℝ} {f g : X → ℝ} {Q G : KineticMatrix}

open GreenJet (symbol symbol_bound)

theorem iter_zero (ds : List I) : iter ds (fun _ => (0:ℝ)) = fun _ => 0 := by
  induction ds with
  | nil => rfl
  | cons d D ih => rw [iter,show diff d (fun _ => (0:ℝ)) = fun _ => 0 by funext l;exact sub_self _];exact ih

theorem symbol_bound_pos (hw : 0 < w) (hQ : matrixCube Q (1/8)) (hr : 0 ≤ r)
    (hG : matrixCube G r) (ds : List I) (hn : ds.length = n+1) (k : I) :
    |iter ds (symbol G Q (w^2)) k| ≤ 2*budget ds.length*r*w^ds.length*tariff ds := by
  let L (s : ℝ) (i : I) := symbol G Q (s^2) i
  have hd (s : ℝ) := iter_deriv ds k L (shell G Q s) (symbol_deriv G hQ s)
  have he : ‖iter ds (L w) k-iter ds (L 0) k‖ ≤
      (2*budget ds.length*r*w^n*tariff ds)*‖w-0‖ :=
    (convex_Icc 0 w).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => (hd z).differentiableAt)
      (fun z hz => by
        rw [(hd z).deriv,Real.norm_eq_abs]
        exact rate hw hQ hr hG ds hn k z hz) (Set.left_mem_Icc.mpr hw.le)
          (Set.right_mem_Icc.mpr hw.le)
  have hz : L 0 = fun _ => (0:ℝ) := by
    funext j
    simp [L,symbol,cutoffGreenSymbol,freeHeatSymbol]
  rw [hz,iter_zero,sub_zero,Real.norm_eq_abs,sub_zero,Real.norm_eq_abs,abs_of_pos hw] at he
  refine he.trans_eq ?_
  rw [hn,pow_succ]
  ring

def windPrice := 8+2*∑ i ∈ Finset.range 5, budget i

theorem windPrice_le (hn : n ≤ 4) : 2*budget n ≤ windPrice :=
  le_trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f:=budget)
    (fun i _ => budget_nn i) (Finset.mem_range.mpr (by omega : n < 5))) (by norm_num))
      (le_add_of_nonneg_left (by norm_num))

theorem eight_le : 8 ≤ windPrice :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => budget_nn i))

theorem symbol_iter (hw : 0 < w) (hQ : matrixCube Q (1/8)) (hr : 0 ≤ r)
    (hG : matrixCube G r) (ds : List I) (hn : ds.length ≤ 4) (k : I) :
    |iter ds (symbol G Q (w^2)) k| ≤ windPrice*r*w^ds.length*tariff ds := by
  cases ds with
  | nil =>
    simp only [iter,tariff,List.map_nil,List.prod_nil,List.length_nil,pow_zero,mul_one]
    exact (symbol_bound hr hG hQ (sq_pos_of_pos hw) k).trans
      (mul_le_mul_of_nonneg_right eight_le hr)
  | cons d ds =>
    exact (symbol_bound_pos hw hQ hr hG (d::ds) (n:=ds.length) rfl k).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (windPrice_le hn) hr) (by positivity)) (tariff_nonneg _))

end Critical.TwoLoop.Return.Difference.Fourth.Wind
