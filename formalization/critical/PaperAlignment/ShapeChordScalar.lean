import Critical.PivotReadings

/-! The scalar part of the shape entry box uses only a lower bound
for the mass pivot and three one-column estimates. -/
noncomputable section
namespace Critical.Shield.Method.Vary.ShapeGauges
open Tangent.Match
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem scalar_entry {g b C L : ℝ} (r : Tangent.Match.Row E) (hg : 0 < g) (H : E)
    (hp : |r (0,1,0,0)+1| ≤ 1/20)
    (hn : |r (0,0,g,0)| ≤ 1/20) (hz : |r (0,0,0,H)| ≤ 1/20*‖H‖)
    (hs : |r (1,0,0,0)| ≤ C) (hL : 0 ≤ L)
    (ht : C + |b/g| * (1/20) + (1/20)*‖H‖ ≤ L*(19/20)) :
    r (0,1,0,0) ≠ 0 ∧ |r (1,0,b,H)| ≤ L* |r (0,1,0,0)| := by
  have he : |r (0,1,0,0)| ≥ 19/20 := by
    linarith only [abs_le.mp hp,neg_le_abs (r (0,1,0,0))]
  refine ⟨abs_pos.mp (lt_of_lt_of_le (by norm_num) he),?_⟩
  have hh : ((1,0,b,H):Tangent.Match.Velocity E) =
      (1,0,0,0) + (b/g) • ((0,0,g,0):Tangent.Match.Velocity E) + (0,0,0,H) := by
    simp [Prod.smul_mk,div_mul_cancel₀ _ hg.ne']
  rw [hh,map_add,map_add,map_smul,smul_eq_mul]
  refine (abs_add _ _).trans ((add_le_add ((abs_add _ _).trans (add_le_add hs ?_)) hz).trans
    (ht.trans (mul_le_mul_of_nonneg_left he hL)))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hn (abs_nonneg _)

end Critical.Shield.Method.Vary.ShapeGauges
end