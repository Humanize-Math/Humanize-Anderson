import Critical.AlarmDiagonalSchur
import Critical.AlarmDiagonalHeat
import Critical.AlarmTail

/-! The radial weight is fixed at the width of the observing heat
vector. We also use the shorter physical correction at radius v ≤ w.
Only the factor v⁻² is lost there. -/
noncomputable section
namespace Critical.Shield.Alarm.Diag
open FixedMass PAM4D MeasureTheory Modes Decay
open scoped FixedMass InnerProductSpace ContinuousMap

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

theorem radial_bound :
    ∃ κ C : ℝ, 0 < κ ∧ 0 ≤ C ∧ ∀ {w v : ℝ}, 0 < v → v ≤ w → w ≤ 1 →
      2*Real.pi*w ≤ 1 → ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
      (x : UnitTorus) (u : UnitTorusL2),
      let W := Decay.weight (screeningDistanceWeight x w κ)
      ‖W (approximate (matrixHeat G hG) (v^2) u + Screen.corr (matrixHeat G hG) (w^2) u)‖ ≤
        C / v^2 * ‖W u‖ := by
  obtain ⟨β,B,hβ,hB,h⟩ := weighted
  obtain ⟨A,hA,hψ⟩ := exists_gauge
  let κ := β/(4*A+1)
  have hk : 0 < κ := by unfold κ; positivity
  have he : 4*A*κ ≤ β := by
    have hc : (4*A+1)*κ = β := mul_div_cancel₀ _ (by positivity)
    linarith only [hc,hk]
  refine ⟨κ,2+3*B,hk,by positivity,?_⟩
  intro w v hv hvw hu hπ G hG x u W
  have hw := hv.trans_le hvw
  have hl (r : ℝ) (hr : 0 < r) (hrw : r ≤ w) :
      ‖W (Screen.corr (matrixHeat G hG) (r^2) u)‖ ≤ B/r^2*‖W u‖ := by
    refine h hG hr (hrw.trans hu)
      ((mul_le_mul_of_nonneg_left hrw (by positivity : 0 ≤ 2*Real.pi)).trans hπ)
      (screeningDistanceWeight x w κ) ?_ u
    intro y z
    have hh := (hψ x hw hk.le).lipschitz z y
    change |-screeningDistanceWeight x w κ z - -screeningDistanceWeight x w κ y| ≤ _ at hh
    rw [neg_sub_neg,dist_comm z y] at hh
    refine (le_abs_self _).trans (hh.trans ?_)
    rw [show 4*(A*κ/w)*dist y z = (4*A*κ/w)*dist y z by ring,
      show β*(dist y z/r) = (β/r)*dist y z by ring]
    exact mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right he hw.le).trans (div_le_div_of_nonneg_left hβ.le hr hrw)) dist_nonneg
  have hd := (hl w hw le_rfl).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left hB (sq_pos_of_pos hv) (pow_le_pow_left₀ hv.le hvw 2)) (norm_nonneg _))
  have hs := hl v hv hvw
  rw [approximate,map_add,map_sub,map_smul,map_smul]
  refine (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) hd |>.trans ?_)
  rw [norm_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity),Complex.norm_ofNat]
  have hi := mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2)
  calc
    _ ≤ 2*(v^2)⁻¹*‖W u‖ + 2*(B/v^2*‖W u‖) + B/v^2*‖W u‖ := by linarith only [hi]
    _ = _ := by ring

end Critical.Shield.Alarm.Diag
