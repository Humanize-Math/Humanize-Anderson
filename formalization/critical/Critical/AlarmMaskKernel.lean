import Critical.AlarmMaskKernelCells

/-! Off-diagonal decay of both heat legs of the actual effective kernel. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Decay Modes Set
open scoped FixedMass InnerProductSpace
local instance maskKernelFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 690000

variable {w δ κ C γ M R J : ℝ} {a : RealAxis.HeatSymbol} {d : Kinetic}
    {x : UnitTorus}
    {G : KineticMatrix} {hG : matrixCube G (1/8)} {f : UnitTorusL2}



variable {p : Medium a d (w^2) δ} {y : UnitTorus}

theorem sample_shift (hw : 0 < w) (hk : 0 < κ) (hg : 0 < γ) (x y z : UnitTorus) :
    Real.exp (-(sampleRate γ κ)*(dist x z/w)) ≤
      Real.exp (-(sampleRate γ κ)*(dist x y/w)) * Real.exp (γ/2*(dist y z/w)) := by
  let L := sampleRate γ κ
  have hr : 0 < L := sampleRate_pos hg hk
  have hl : L ≤ γ/2 := min_le_left _ _
  rw [← Real.exp_add,Real.exp_le_exp]
  have he := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (dist_triangle x z y) hw.le) hr.le
  rw [dist_comm z y,add_div] at he
  change -L*(dist x z/w) ≤ -L*(dist x y/w)+_
  have hz : 0 ≤ dist y z/w := div_nonneg dist_nonneg hw.le
  linarith only [he,mul_le_mul_of_nonneg_right hl hz]

def kernelPrice (C γ δ κ M : ℝ) :=
  sampleCost C γ * (localGreen δ κ 1 * sampleCost C γ + Real.exp (2*κ/3)*M)

theorem kernelPrice_nonneg (hc : 0 ≤ C) (hd : 0 < δ) (hm : 0 ≤ M) :
    0 ≤ kernelPrice C γ δ κ M := by
  have hh := green_nonneg hd κ 1
  have he := sampleCost_nonneg hc γ
  unfold kernelPrice
  positivity

theorem kernel_cost (hu : w ≤ 1) (hd : 0 < δ) (hk : 0 < κ)
    (ht : p.Transfer w κ) {t : ℝ} (ht' : 0 < t)
    (h : ∀ x : UnitTorus, Located (Alarm.diagonal a d (w^2) (physicalHeatDomain ht' x)) x w C γ)
    (hm : 0 ≤ M) (he : ∀ x, ‖Decay.weight (screeningDistanceWeight x w κ)
      (physicalHeatVector ht' x)‖ ≤ M/w^2) (x y : UnitTorus) :
    ‖physicalHeatSmoothedKernel ht' p.effective (x,y)‖ ≤
      kernelPrice C γ δ κ M / w^6 * Real.exp (-(sampleRate γ κ)*(dist x y/w)) := by
  have hw := (h x).scale
  have hc := (h x).bound
  have hg := (h x).rate
  let b := (cover hw).some
  let X := physicalHeatDomain ht' x
  let Y := physicalHeatDomain ht' y
  let A := localGreen δ κ 1 * sampleCost C γ
  let B := Real.exp (2*κ/3)*M
  let E := Real.exp (-(sampleRate γ κ)*(dist x y/w))
  have ha : 0 ≤ A := mul_nonneg (green_nonneg hd κ 1) (sampleCost_nonneg hc γ)
  have hb : 0 ≤ B := mul_nonneg (Real.exp_pos _).le hm
  have hh : 0 < E := Real.exp_pos _
  change ‖⟪(X:UnitTorusL2),p.effective Y⟫_ℂ‖ ≤ _
  rw [p.formula,← inner_conj_symm,Complex.norm_conj]
  refine (slice_pair b _ _).trans (((h y).weighted b
    (M := ((A+B)/w^2*E)/w^2) (by positivity) _ ?_).trans_eq ?_)
  swap
  · change _ = (sampleCost C γ * (A+B))/w^6*E
    field_simp
    ring
  intro i
  rw [slice_sub,p.solve,mul_div_cancel₀ _ (sq_pos_of_pos hw).ne',add_div,
    add_mul,add_mul]
  have hi := sample_shift hw hk hg x y (b.center i)
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [mul_assoc (A/w^2)]
    exact ((h x).inverse_cell b hd hk ht i).trans (mul_le_mul_of_nonneg_left hi (by positivity))
  · rw [mul_assoc (B/w^2)]
    refine (heat_cell hw hu hk b (he x) i).trans (mul_le_mul_of_nonneg_left (le_trans ?_ hi)
      (by positivity))
    have hr : sampleRate γ κ ≤ 2*κ/3 := le_trans (min_le_right _ _) (by linarith only [hk])
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hr)
      (div_nonneg dist_nonneg hw.le))

end Critical.Shield.Alarm.Mass
