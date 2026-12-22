import Critical.AlarmMassPair

/-! Local energy of the distorted constant mode at an interior time.
The screened diagonal is a scalar on the zero Fourier mode. Its size
is cancelled by the volume of each cell and the Green factor. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Decay Modes Set
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {w δ κ M K R : ℝ} {a : RealAxis.HeatSymbol} {d : Kinetic}
    {p q : Medium a d (w^2) δ} {x : UnitTorus}
    {G : KineticMatrix} {hG : matrixCube G (1/8)}

theorem diagonal_unit (hG : matrixCube G (1/8)) (hw : 0 < w) :
    diagonal (matrixHeat G hG) (matrixKinetic G hG) (w^2) (Stay.wave 0) =
      ((1+correctionSymbol (w^2) 1 : ℝ):ℂ) • unitVector := by
  have he : matrixSymbol G 0 = 1 := by simp [matrixSymbol,matrixForm,periodicFrequency]
  have hh : Screen.corr (matrixHeat G hG) (w^2) unitVector =
      (correctionSymbol (w^2) 1:ℂ) • unitVector := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext l
    rw [Screen.corr_repr _ (sq_pos_of_pos hw),map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
    by_cases hl : l = 0
    · rw [hl,show (matrixHeat G hG).ω 0 = 1 from he]
    · rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,unitVector,
        (torusOperatorMode_orthonormal 1).inner_eq_zero hl,mul_zero,mul_zero]
  rw [diagonal,matrixKinetic_eq_heat,Stay.D_wave,he,Stay.wave_coe,show torusOperatorMode 1 0 = unitVector from rfl,hh,
    Complex.ofReal_add,add_smul]

theorem diagonal_local (hG : matrixCube G (1/8)) (hw : 0 < w) (hu : w ≤ 1)
    (b : Cover w) (i : Fin b.n) :
    ‖slice b i (diagonal (matrixHeat G hG) (matrixKinetic G hG) (w^2) (Stay.wave 0))‖ ≤ 32 := by
  rw [diagonal_unit hG hw]
  let c := 1+correctionSymbol (w^2) 1
  have hc : 0 ≤ c := add_nonneg zero_le_one (correctionSymbol_pos (sq_pos_of_pos hw) zero_lt_one).le
  have he : w^2*c ≤ 2 := by
    have hh := mul_le_mul_of_nonneg_left (correctionSymbol_le_inv_time
      (sq_pos_of_pos hw) zero_lt_one) (sq_nonneg w)
    rw [mul_inv_cancel₀ (sq_pos_of_pos hw).ne'] at hh
    unfold c
    linarith only [hh,pow_le_one₀ hw.le hu (n := 2)]
  refine (slice_lp b i hw hc ?_).trans (by linarith only [he])
  filter_upwards [Lp.coeFn_smul (c:ℂ) unitVector,unit_ae] with z hz hu'
  rw [hz,Pi.smul_apply,hu',smul_eq_mul,mul_one,Complex.norm_real,Real.norm_of_nonneg hc]

theorem state_local (hw : 0 < w) (hu : w ≤ 1) (hd : 0 < δ) (hk : 0 < κ)
    {p : Medium (matrixHeat G hG) (matrixKinetic G hG) (w^2) δ}
    (ht : p.Transfer w κ) (b : Cover w) (x : UnitTorus) (C : ℝ) :
    ballNorm x (C*w) (p.state unitVector) ≤ w^2 * greenCost δ κ C * 32 := by
  rw [show p.state unitVector = _ from p.solve (Stay.wave 0)]
  exact ball_uniform hw hu hd hk ht b (by norm_num : (0:ℝ) ≤ 32)
    (diagonal_local hG hw hu b) x C

def stateCost (δ κ : ℝ) := 32*(greenCost δ κ 1+greenCost δ κ 2)

theorem stateCost_nonneg (hd : 0 < δ) (κ : ℝ) : 0 ≤ stateCost δ κ :=
  mul_nonneg (by norm_num) (add_nonneg (greenCost_nonneg hd _ _) (greenCost_nonneg hd _ _))

theorem fixed_impact (hw : 0 < w) (hu : w ≤ 1) (hd : 0 < δ) (hk : 0 < κ)
    {p q : Medium (matrixHeat G hG) (matrixKinetic G hG) (w^2) δ}
    (hp : p.Transfer w κ) (hq : q.Transfer w κ) (b : Cover w) (i : Fin b.n)
    (hm : 0 ≤ M) (hΔ : ‖p.U-q.U‖ ≤ M/w^2)
    (ht : ∀ u, Inside u (b.center i) w → Inside ((p.U-q.U) u) (b.center i) (2*w)) :
    Impact b i p q M (stateCost δ κ) := by
  refine ⟨hw,hm,stateCost_nonneg hd _,hΔ,ht,?_,?_⟩
  · have hh := state_local hw hu hd hk hq b (b.center i) 1
    rw [one_mul] at hh
    refine ((slice_ball b i _).trans hh).trans ?_
    unfold stateCost
    linarith only [mul_nonneg (sq_nonneg w) (greenCost_nonneg hd κ 2)]
  · refine (state_local hw hu hd hk hp b (b.center i) 2).trans ?_
    unfold stateCost
    linarith only [mul_nonneg (sq_nonneg w) (greenCost_nonneg hd κ 1)]

theorem state_size (hu : w ≤ 1) (hw : 0 < w) (hd : 0 < δ)
    (h : ‖p.U‖ ≤ K) : ‖p.state unitVector‖ ≤ 1+K/δ := by
  have he : ‖unitVector‖ = 1 := (torusOperatorMode_orthonormal 1).norm_eq_one _
  refine (norm_sub_le unitVector _).trans (add_le_add he.le
    (((p.step.R.le_opNorm _).trans (mul_le_mul ((p.R_norm hd).trans
      (div_le_div_of_nonneg_right (pow_le_one₀ hw.le hu) hd.le))
      ((p.U.le_opNorm _).trans (by rw [he,mul_one]; exact h : ‖p.U‖*‖unitVector‖ ≤ K))
      (norm_nonneg _) (by positivity))).trans_eq (by ring)))

theorem state_difference (hw : 0 < w) (hu : w ≤ 1) (hd : 0 < δ) (hk : 0 < κ)
    (ht : p.Transfer w κ) (b : Cover w) (hp : ‖p.U‖ ≤ K) (hq : ‖q.U‖ ≤ K)
    (ha : ∀ v, Inside v x R → p.U v = q.U v) (C : ℝ) :
    ballNorm x (C*w) (p.state unitVector-q.state unitVector) ≤
      w^2 * remote δ κ C * Real.exp (-(κ/3)*(R/w)) * ((K+K)*(1+K/δ)) := by
  have hK := (norm_nonneg _).trans hp
  refine state_close hw hu hd hk ht b (by positivity) (Stay.wave 0) ?_
    (fun v hv => (ha v hv).symm) C
  intro i
  exact (slice_norm b i _).trans (((q.U-p.U).le_opNorm _).trans
    (mul_le_mul ((norm_sub_le _ _).trans (add_le_add hq hp)) (state_size hu hw hd hq)
      (norm_nonneg _) (by positivity)))

end Critical.Shield.Alarm.Mass
