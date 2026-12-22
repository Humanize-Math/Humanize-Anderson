import PaperAlignment.ShapeChordPivot

/-! The three small physical columns and the pure signed response close the kinetic box. -/
noncomputable section
namespace Critical.Shield.Method.Vary.ShapeGauges
open Tangent.Match
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {x g K C a b : ℝ} {H : E}
set_option maxHeartbeats 320000

theorem box_kinetic (T : Velocity E →ₗ[ℝ] E)
    (hx : 100 ≤ x) (hg : 0 < g) (hu : g ≤ 1/100)
    (hK : 0 ≤ K) (hC : 1000*(C+4) ≤ K) (hr : x^(-104:ℤ) ≤ 4*g^2)
    (ha : |a| ≤ x^(-79:ℤ)) (hb : |b| ≤ K*(g^2)^2) (hH : ‖H‖ ≤ K/200*g^2)
    (hp : ‖T (0,1,0,0)‖ ≤ x^(-25:ℤ))
    (hn : ‖T (0,0,g,0)‖ ≤ 1/50)
    (hz : ‖T (0,0,0,H)-H‖ ≤ 1/50*‖H‖)
    (hs : ‖T (1,0,0,0)‖ ≤ C*g^2) :
    ‖T (1,a,b,H)-H‖ ≤ K/200*g^2/2 := by
  have hx' : 0 < x := by linarith only [hx]
  have hw := box_width hg hu hK hb
  have hi : ((1,a,b,H):Velocity E) =
      (1,0,0,0) + a • (0,1,0,0) + (b/g) • (0,0,g,0) + (0,0,0,H) := by
    simp [Prod.smul_mk,div_mul_cancel₀ _ hg.ne']
  rw [hi,map_add,map_add,map_add,map_smul,map_smul,add_sub_assoc]
  have hc : ‖a • T (0,1,0,0)‖ ≤ 4*g^2 := by
    rw [norm_smul,Real.norm_eq_abs]
    refine (mul_le_mul ha hp (norm_nonneg _) (by positivity)).trans ?_
    rw [← zpow_add₀ hx'.ne']
    exact hr
  have hd : ‖(b/g) • T (0,0,g,0)‖ ≤ (K*g^2/100)*(1/50) := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hw hn (norm_nonneg _) (by positivity)
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hs hc)) hd))
    hz).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right hC (sq_nonneg g),hH,
    show 0 ≤ K*g^2 by positivity]

end Critical.Shield.Method.Vary.ShapeGauges
end