import PaperAlignment.ShapeChordPivot

/-! A centered pure shape suffices for the variance box. -/
noncomputable section
namespace Critical.Shield.Method.Vary.ShapeGauges
open Tangent.Match
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {x g K C a b : ℝ} {H : E}
set_option maxHeartbeats 320000


theorem shape_split {a₀ : ℝ} (hg : 0 < g) :
    ((1,a,b,H):Velocity E) =
      (1,a₀,0,0) + (a-a₀) • (0,1,0,0) + (b/g) • (0,0,g,0) + (0,0,0,H) := by
  simp [Prod.smul_mk,div_mul_cancel₀ _ hg.ne']

theorem shape_scalar_distance (r : Row E) {a₀ : ℝ} (hg : 0 < g)
    (hp : |r (0,1,0,0)+1| ≤ 1/20)
    (hn : |r (0,0,g,0)| ≤ 1/20) (hz : |r (0,0,0,H)| ≤ 1/20*‖H‖)
    (hm : r (1,a,b,H) = 0) (h₀ : r (1,a₀,0,0) = 0) :
    |a-a₀| ≤ (|b/g|+‖H‖)/19 := by
  rw [shape_split (a₀:=a₀) hg,map_add,map_add,map_add,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,h₀,zero_add] at hm
  have he : |r (0,1,0,0)| ≥ 19/20 := by
    linarith only [abs_le.mp hp,neg_le_abs (r (0,1,0,0))]
  have hh : (a-a₀)*r (0,1,0,0) = -(b/g*r (0,0,g,0)+r (0,0,0,H)) := by
    linarith only [hm]
  have h₁ := mul_le_mul_of_nonneg_left he (abs_nonneg (a-a₀))
  rw [← abs_mul,hh,abs_neg] at h₁
  have h₂ := h₁.trans (abs_add _ _)
  rw [abs_mul] at h₂
  linarith only [h₂,mul_le_mul_of_nonneg_left hn (abs_nonneg (b/g)),hz]

theorem box_variance (r t : Row E) {a₀ : ℝ} (hg : 0 < g) (hu : g ≤ 1/100)
    (hK : 0 ≤ K) (hC : 4*C ≤ K)
    (hb : |b| ≤ K*(g^2)^2) (hH : ‖H‖ ≤ K/200*g^2)
    (hp : |r (0,1,0,0)+1| ≤ 1/20)
    (hn : |r (0,0,g,0)| ≤ 1/20) (hz : |r (0,0,0,H)| ≤ 1/20*‖H‖)
    (hm : r (1,a,b,H) = 0) (h₀ : r (1,a₀,0,0) = 0)
    (hs : |t (1,a₀,0,0)| ≤ C*(g^2)^2)
    (hm' : |t (0,1,0,0)| ≤ 24*g^2)
    (hn' : |t (0,0,g,0)-g| ≤ (1/20)*g)
    (hz' : |t (0,0,0,H)| ≤ g^2*‖H‖) :
    |t (1,a,b,H)-b| ≤ K*(g^2)^2/2 := by
  have ha := shape_scalar_distance r hg hp hn hz hm h₀
  have hw := box_width hg hu hK hb
  have hd : |a-a₀| ≤ K*g^2/1000 := by
    linarith only [ha,hw,hH,show 0 ≤ K*g^2 by positivity]
  have he : t (1,a,b,H)-b = t (1,a₀,0,0)+(a-a₀)*t (0,1,0,0)+
      (b/g)*(t (0,0,g,0)-g)+t (0,0,0,H) := by
    rw [shape_split (a₀:=a₀) hg,map_add,map_add,map_add,map_smul,map_smul,
      smul_eq_mul,smul_eq_mul,mul_sub,div_mul_cancel₀ _ hg.ne']
    ring
  have h₁ : |(b/g)*(t (0,0,g,0)-g)| ≤ (1/20)*|b| := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left hn' (abs_nonneg _)).trans ?_
    rw [mul_left_comm,abs_div,abs_of_pos hg,div_mul_cancel₀ _ hg.ne']
  have h₂ : |(a-a₀)*t (0,1,0,0)| ≤ K*g^2/1000*(24*g^2) := by
    rw [abs_mul]
    exact mul_le_mul hd hm' (abs_nonneg _) (by positivity)
  rw [he]
  refine (abs_add _ _).trans ((add_le_add
    ((abs_add _ _).trans (add_le_add ((abs_add _ _).trans (add_le_add hs h₂)) h₁))
    hz').trans ?_)
  linarith only [mul_le_mul_of_nonneg_right hC (sq_nonneg (g^2)),hb,
    mul_le_mul_of_nonneg_left hH (sq_nonneg g),show 0 ≤ K*(g^2)^2 by positivity]

end Critical.Shield.Method.Vary.ShapeGauges
end