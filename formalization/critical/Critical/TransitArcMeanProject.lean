import Critical.FastKinetic
import Critical.PivotTensor

noncomputable section
namespace Critical.LinearFlow.Meter
open PAM4D Coordinates Trajectory.Body Tangent.Match TwoLoop.Return.Difference
set_option maxHeartbeats 260000

theorem project_metric (a : Kinetic) : project (metricSymbol a) = -a := by
  funext k
  let b := indices.symm k
  change extract (cosine (metricSymbol a)) b.1.1 b.1.2 = -a k
  have he : index b.1.1 b.1.2 = indices b := by
    unfold index
    simp only [min_eq_left b.2,max_eq_right b.2]
    rfl
  rw [symbol_extract,he,indices.apply_symm_apply]

theorem project_ordered (f : Grid 4 → ℝ) (i j : Fin 4) (h : i ≤ j) :
    |extract (cosine f) i j| ≤ ‖project f‖ := by
  let b : Record.Upper := ⟨(i,j),h⟩
  have he := norm_le_pi_norm (project f) (indices b)
  change ‖extract (cosine f) (indices.symm (indices b)).1.1
    (indices.symm (indices b)).1.2‖ ≤ _ at he
  rw [indices.symm_apply_apply,Real.norm_eq_abs] at he
  exact he

theorem project_cosine (f : Grid 4 → ℝ) (i j : Fin 4) :
    |cosine f i j| ≤ 4 * ‖project f‖ := by
  have hd (k) : |cosine f k k| ≤ ‖project f‖ := by
    simpa only [extract,if_true] using project_ordered f k k le_rfl
  have hs (a b) (h : a ≤ b) : |cosine f a b| ≤ 4 * ‖project f‖ := by
    by_cases he : a = b
    · subst b
      linarith only [hd a,norm_nonneg (project f)]
    have hk := project_ordered f a b h
    rw [extract,if_neg he] at hk
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hk,abs_le.mp (hd a),abs_le.mp (hd b)]
  rcases le_total i j with hij | hji
  · exact hs i j hij
  have hd' : direction i j = direction j i := by
    by_cases he : i = j
    · rw [he]
    simp only [direction,if_neg he,if_neg (Ne.symm he),add_comm]
  simpa only [cosine,hd'] using hs j i hji

theorem projected_balance {f : Grid 4 → ℝ} {a : Kinetic} {ε σ : ℝ}
    (h : ‖project f - a‖ ≤ ε*σ/32) (i j : Fin 4) :
    |cosine (f + metricSymbol a) i j| ≤ ε*σ/8 := by
  refine (project_cosine _ i j).trans ?_
  rw [map_add,project_metric,← sub_eq_add_neg]
  linarith only [h]

end Critical.LinearFlow.Meter
