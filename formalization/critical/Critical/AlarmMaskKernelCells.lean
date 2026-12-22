import Critical.AlarmColumnDistortion

/-! A decaying diagonal source yields a decaying response in each cell. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Decay Modes Set
open scoped FixedMass InnerProductSpace
local instance maskKernelCellsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 690000

variable {w δ κ C γ M R J : ℝ} {a : RealAxis.HeatSymbol} {d : Kinetic}
    {x : UnitTorus}
    {G : KineticMatrix} {hG : matrixCube G (1/8)} {f : UnitTorusL2}



variable {p : Medium a d (w^2) δ} {y : UnitTorus}

theorem cell_shift (hw : 0 < w) (hk : 0 < κ) (hg : 0 < γ) (x y z : UnitTorus) :
    Real.exp (-(2*κ/3)*(dist y z/w)) ≤
      Real.exp (-(sampleRate γ κ)*(dist x y/w)) * Real.exp (γ/2*(dist x z/w)) := by
  let L := sampleRate γ κ
  have hr : 0 < L := sampleRate_pos hg hk
  have hl : L ≤ γ/2 := min_le_left _ _
  have hu : L ≤ 2*κ/3 := le_trans (min_le_right _ _) (by linarith only [hk])
  rw [← Real.exp_add,Real.exp_le_exp]
  have he := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (dist_triangle x z y) hw.le) hr.le
  rw [dist_comm z y,add_div] at he
  change _ ≤ -L*(dist x y/w)+_
  linarith only [he,mul_le_mul_of_nonneg_right hl (div_nonneg (dist_nonneg (x := x) (y := z)) hw.le),
    mul_le_mul_of_nonneg_right hu (div_nonneg (dist_nonneg (x := y) (y := z)) hw.le)]

theorem Located.inverse_cell (h : Located f x w C γ) (b : Cover w)
    (hd : 0 < δ) (hk : 0 < κ) (ht : p.Transfer w κ) (i : Fin b.n) :
    ‖slice b i (p.step.R f)‖ ≤ localGreen δ κ 1 * sampleCost C γ / w^2 *
      Real.exp (-(sampleRate γ κ)*(dist x (b.center i)/w)) := by
  let y := b.center i
  have hw := h.scale
  have hu := h.unit
  have hc := green_nonneg hd κ 1
  let E := Real.exp (-(sampleRate γ κ)*(dist x y/w))
  have he : 0 < E := Real.exp_pos _
  have ha := h.weighted b (M := E/w^2) (by positivity)
    (fun j => Real.exp (-(2*κ/3)*(dist y (b.center j)/w))) fun j => by
      rw [mul_div_cancel₀ _ (sq_pos_of_pos hw).ne']
      exact cell_shift hw hk h.rate x y _
  have hb := ball_sum hw hu hd hk ht b f y 1
  rw [one_mul] at hb
  refine (slice_ball b i _).trans (hb.trans ((mul_le_mul_of_nonneg_left
    (le_trans ?_ ha) (by positivity)).trans_eq ?_))
  · exact Finset.sum_le_sum fun j _ => (mul_comm _ _).le
  · change _ = _ * E
    field_simp
    ring

theorem heat_cell (hw : 0 < w) (hu : w ≤ 1) (hk : 0 < κ)
    (b : Cover w) (h : ‖Decay.weight (screeningDistanceWeight x w κ) f‖ ≤ M/w^2)
    (i : Fin b.n) :
    ‖slice b i f‖ ≤ Real.exp (2*κ/3) * M / w^2 *
      Real.exp (-(2*κ/3)*(dist x (b.center i)/w)) := by
  let T := 2*κ/3*(dist x (b.center i)/w-1)
  have he : ∀ z ∈ b.label ⁻¹' ({i} : Set (Fin b.n)), T ≤ screeningDistanceWeight x w κ z := by
    intro z hz
    refine le_trans ?_ (screeningDistanceWeight_bounds x z hw hu hk.le).1
    have hh : dist x (b.center i) ≤ dist z x + w := by
      rw [dist_comm z x]
      exact (dist_triangle x z _).trans (add_le_add le_rfl (site_radius b i hz))
    unfold T
    field_simp
    rw [mul_comm w (3:ℝ),div_le_div_iff_of_pos_right (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hh hk.le]
  refine (norm_restricted_le_of_exponentialWeight _ (b.meas (measurableSet_singleton i)) he f).trans
    ((mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq ?_)
  rw [show -T=2*κ/3+ -(2*κ/3)*(dist x (b.center i)/w) by unfold T; ring,Real.exp_add]
  ring

end Critical.Shield.Alarm.Mass
