import Critical.AlarmColumnSampling

/-! The screened response to a constant forcing has controlled heat
samples. Their change under an exterior perturbation is estimated
using the actual local resolvent on every cell. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Decay Modes Set
open scoped FixedMass InnerProductSpace
local instance colDistortionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 690000

variable {w δ κ C γ M R J : ℝ} {a : RealAxis.HeatSymbol} {d : Kinetic}
    {x : UnitTorus}
    {G : KineticMatrix} {hG : matrixCube G (1/8)} {f : UnitTorusL2}


variable {p q : Medium (matrixHeat G hG) (matrixKinetic G hG) (w^2) δ}

def sampleSize (C γ δ κ : ℝ) := sampleCost C γ*(stateCost δ κ+16)

def sampleError (C γ δ κ H : ℝ) :=
  sampleCost C γ*(2*stateCost δ κ + remote δ κ 1*H)

def sampleRate (γ κ : ℝ) := min (γ/2) (κ/3)

theorem sampleRate_pos (hγ : 0 < γ) (hκ : 0 < κ) : 0 < sampleRate γ κ :=
  lt_min (by positivity) (by positivity)

theorem sampleSize_pos (hc : 0 ≤ C) (hd : 0 < δ) (γ κ : ℝ) :
    0 ≤ sampleSize C γ δ κ :=
  mul_nonneg (sampleCost_nonneg hc _) (add_nonneg (stateCost_nonneg hd _) (by norm_num))

theorem sampleError_pos (hc : 0 ≤ C) (hd : 0 < δ) (hH : 0 ≤ J) (γ κ : ℝ) :
    0 ≤ sampleError C γ δ κ J :=
  mul_nonneg (sampleCost_nonneg hc _) (add_nonneg (mul_nonneg zero_le_two (stateCost_nonneg hd _))
    (mul_nonneg (remote_nonneg hd _ _) hH))

theorem state_cell (hw : 0 < w) (hu : w ≤ 1) (hd : 0 < δ) (hk : 0 < κ)
    (ht : p.Transfer w κ) (b : Cover w) (i : Fin b.n) :
    ‖slice b i (p.state unitVector)‖ ≤ w^2*stateCost δ κ := by
  have hh := state_local hw hu hd hk ht b (b.center i) 1
  rw [one_mul] at hh
  refine ((slice_ball b i _).trans hh).trans ?_
  unfold stateCost
  linarith only [mul_nonneg (sq_nonneg w) (greenCost_nonneg hd κ 2)]

theorem sample_size (hw : 0 < w) (hd : 0 < δ) (hk : 0 < κ)
    (ht : p.Transfer w κ) (b : Cover w)
    (h : Located (sampleDual hw hG x) x w C γ) :
    ‖unitHeat (show 0 < w^2/8 by positivity) (p.effective unitVector) x‖ ≤
      sampleSize C γ δ κ / w^2 := by
  rw [sample_formula hw]
  refine h.inner b (add_nonneg (stateCost_nonneg hd κ) (by norm_num : (0:ℝ) ≤ 16)) _ ?_
  intro i
  rw [slice_sub]
  exact (norm_sub_le _ _).trans ((add_le_add (state_cell hw h.unit hd hk ht b i)
    (slice_unit b i hw)).trans_eq (by ring))

theorem sample_gap (hw : 0 < w) (hd : 0 < δ) (hk : 0 < κ)
    (ht : p.Transfer w κ) (ht' : q.Transfer w κ) (b : Cover w)
    (h : Located (sampleDual hw hG x) x w C γ)
    (hJ : 0 ≤ J) (hΔ : ∀ i, ‖slice b i ((q.U-p.U) (q.state unitVector))‖ ≤ J)
    (ha : ∀ u, Inside u x R → p.U u = q.U u) :
    ‖unitHeat (show 0 < w^2/8 by positivity) (p.effective unitVector) x -
      unitHeat (show 0 < w^2/8 by positivity) (q.effective unitVector) x‖ ≤
      sampleError C γ δ κ J / w^2 * Real.exp (-(sampleRate γ κ)*(R/w)) := by
  let L := sampleRate γ κ
  let A := 2*stateCost δ κ + remote δ κ 1*J
  have hL : 0 < L := sampleRate_pos h.rate hk
  have hl : L ≤ γ/2 := min_le_left _ _
  have hr : L ≤ κ/3 := min_le_right _ _
  have hs := stateCost_nonneg hd κ
  have ht₀ := remote_nonneg hd κ 1
  have hA : 0 ≤ A := by unfold A; positivity
  rw [sample_formula hw,sample_formula hw,← inner_sub_right,sub_sub_sub_cancel_right]
  refine (slice_pair b _ _).trans ((h.weighted b
    (mul_nonneg hA (Real.exp_pos (-L*(R/w))).le) _ ?_).trans_eq ?_)
  swap
  · unfold sampleError L A
    ring
  intro i
  let d := dist x (b.center i)
  have he : 0 ≤ d/w := div_nonneg dist_nonneg hw.le
  rw [← mul_assoc,mul_assoc (w^2*A),← Real.exp_add]
  by_cases hi : d ≤ R
  · have hh : ∀ u, Inside u (b.center i) (R-d) → q.U u = p.U u := by
      intro u hu
      refine (ha u ?_).symm
      filter_upwards [hu] with z hz h'
      apply hz
      intro hz'
      apply h'
      change dist z x ≤ R
      change dist z (b.center i) ≤ R-d at hz'
      unfold d at hz'
      linarith only [hz',dist_triangle z (b.center i) x,dist_comm (b.center i) x]
    have hb := state_close hw h.unit hd hk ht b hJ (Stay.wave 0) hΔ hh 1
    rw [one_mul] at hb
    refine ((slice_ball b i _).trans hb).trans ?_
    rw [mul_right_comm _ (Real.exp _) J,mul_assoc (w^2) (remote _ _ _)]
    refine mul_le_mul (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity))
      (sq_nonneg _)) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
    have h₀ := mul_le_mul_of_nonneg_right hr (div_nonneg (sub_nonneg.mpr hi) hw.le)
    rw [sub_div] at h₀
    change -(κ/3)*((R-d)/w) ≤ -L*(R/w)+γ/2*(d/w)
    rw [sub_div]
    linarith only [h₀,mul_le_mul_of_nonneg_right hl he]
  · rw [slice_sub]
    refine (norm_sub_le _ _).trans ((add_le_add (state_cell hw h.unit hd hk ht b i)
      (state_cell hw h.unit hd hk ht' b i)).trans ?_)
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr ?_))
    · unfold A
      linarith only [mul_nonneg (sq_nonneg w) (mul_nonneg ht₀ hJ)]
    · rw [neg_mul,add_comm,← sub_eq_add_neg]
      exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (le_of_not_ge hi) hw.le) hL.le).trans (mul_le_mul_of_nonneg_right hl he))

end Critical.Shield.Alarm.Mass
