import Critical.RadialCompareFilter

/-! A resolvent expansion in the reference correction. The two
filter factors act on the moving, rather than the fixed, inverse. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {δ ε t x u g L : ℝ} {G₀ : KineticMatrix}
  (y : Contact Ω δ)


local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

theorem filtered_state (hz : y.a.ω 0 = 1) (z : Ω) :
    ‖y.filterOp (y.G z e₀)‖ ≤ y.base * ‖y.filterProbe z‖ := by
  have he : y.G z - y.a.shortGreen y.s =
      y.a.shortGreen y.s * y.field z * y.a.shortGreen y.s :=
    screened_expansion y.frozen_free (y.inverse z) (y.screened_add z)
  have he' := congrArg (fun A : Op => y.filterOp (A e₀)) he
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,shortGreen_mode,
    hz,map_sub,map_smul,y.filter_zero,smul_zero,sub_zero,y.filter_short] at he'
  have hn : ‖y.a.shortGreen y.s‖ ≤ y.S := (y.data z).short
  rw [he',← show y.base = cutoffGreenSymbol (time y.s) 1 from rfl,norm_smul,Complex.norm_real,Real.norm_of_nonneg y.base_pos.le,
    filterProbe,norm_smul,Complex.norm_real,Real.norm_of_nonneg y.positive.le]
  exact mul_le_mul_of_nonneg_left (((y.a.shortGreen y.s).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hn (norm_nonneg _))) y.base_pos.le

theorem scalar_moving (hz : y.a.ω 0 = 1) (z : Ω) :
    (⟪e₀,y.G z e₀⟫_ℂ).re - y.base =
    y.base^2 * Shield.Alarm.Kernel.constant y.field z := by
  have he : y.G z - y.a.shortGreen y.s =
      y.a.shortGreen y.s * y.field z * y.a.shortGreen y.s :=
    screened_expansion y.frozen_free (y.inverse z) (y.screened_add z)
  have hh := congrArg (fun A : Op => (⟪e₀,A e₀⟫_ℂ).re) he
  have h₀ : ⟪e₀,e₀⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K,(torusOperatorMode_orthonormal 1).norm_eq_one]
    norm_num
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,inner_sub_right,
    ← y.a.sym_short,shortGreen_mode,hz,map_smul,inner_smul_left,inner_smul_right,
    h₀,Complex.conj_ofReal,Complex.sub_re,mul_one,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero] at hh
  rw [sq,mul_assoc]
  exact hh

private theorem residue_bound {B P F : Op}
    (hb : ‖B‖ ≤ 512*ε/t) (hp : ‖P‖ ≤ 1) (hf : ‖F‖ ≤ t/(δ/2))
    (ht : 0 < t) (hd : 0 < δ) (hu : ε ≤ δ/1024) :
    ‖-B + B*P*F*P*B‖ ≤ 1024*ε/t := by
  have hn : ‖B*P‖ ≤ 512*ε/t :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hp).trans hb)
  have he : ‖B*P*F‖ ≤ 1 := by
    refine (norm_mul_le _ _).trans ((mul_le_mul hn hf (norm_nonneg _) ((norm_nonneg _).trans hb)).trans ?_)
    rw [div_mul_div_comm,mul_comm t,mul_div_mul_right _ _ ht.ne']
    rw [div_le_iff₀ (half_pos hd)]
    linarith only [hu]
  have hl := (norm_mul_le (B*P*F) P).trans ((mul_le_of_le_one_right (norm_nonneg _) hp).trans he)
  have hy := (norm_mul_le (B*P*F*P) B).trans ((mul_le_of_le_one_left (norm_nonneg _) hl).trans hb)
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  exact (add_le_add hb hy).trans_eq (by ring)

private theorem sandwich_bound {T : Op} {C : ℝ} (ht : ‖T‖ ≤ C)
    (u : UnitTorusL2) : |(⟪u,T u⟫_ℂ).re| ≤ C*‖u‖^2 := by
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [sq,← mul_assoc,mul_comm C,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((T.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ht (norm_nonneg _))) (norm_nonneg _)

theorem scalar_perturbation (hz : y.a.ω 0 = 1) (h : Screen.Near y.a δ) (hd : δ ≤ 1)
    (he : 0 ≤ ε) (hu : ε ≤ δ/1024) (B : Op) (hb : ‖B‖ ≤ 512*ε/y.S)
    (hs : Screen.iso.L y.s - y.a.L y.s = y.filterOp * B * y.filterOp) (z : Ω) :
    |(⟪e₀,y.fixedG z e₀⟫_ℂ).re - y.base - y.base^2 * Shield.Alarm.Kernel.constant y.field z| ≤
      (1024*ε/y.S)*y.base^2*‖y.filterProbe z‖^2 := by
  let T := -B + B*y.filterOp*y.fixedG z*y.filterOp*B
  have hx : y.fixedG z - y.G z =
      y.G z * y.filterOp * T * y.filterOp * y.G z := by
    have hh : ∀ u, y.fixedOp z u = y.T z u + (y.filterOp * B * y.filterOp) (u:UnitTorusL2) := by
      intro u
      rw [← hs,fixedOp,Contact.T,screened_apply,screened_apply,ContinuousLinearMap.sub_apply,
        add_assoc,add_sub_cancel]
    rw [screened_expansion (y.inverse z) (y.fixed_spec h hd z).1 hh]
    unfold T
    noncomm_ring
  have ht := residue_bound hb y.filter_norm (y.fixed_spec h hd z).2 y.positive y.pos hu
  have hh := congrArg (fun A : Op => (⟪e₀,A e₀⟫_ℂ).re) hx
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,inner_sub_right,
    Complex.sub_re,← y.a.sym_screen y.s y.b y.G y.inverse,← y.filter_symmetric] at hh
  rw [y.a.sym_screen y.s y.b y.G y.inverse z e₀ e₀] at hh
  have hp := y.positive
  have hn : 0 ≤ 1024*ε/y.S := by positivity
  rw [← y.scalar_moving hz,sub_sub_sub_cancel_right,hh]
  refine (sandwich_bound ht _).trans ?_
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (y.filtered_state hz z) _) hn


end Critical.Trajectory.FirstContact.Contact
