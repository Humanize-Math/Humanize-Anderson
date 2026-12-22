import Critical.ClockWickJoin

/-! The covariance velocity and its tested three-slot coefficient. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Character
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 350000

variable {Z I : Type} [MeasurableSpace Z] [Fintype I] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}




variable (h : Inputs V D a x) (hs : Stationary μ V x)
include h

omit [IsProbabilityMeasure μ] in
theorem velocity_diagonal (m : Grid 4) : average μ D (m,m) = (Projection.mode μ D m:ℂ) := by
  rw [Projection.mode,← integral_complex_ofReal,average]
  refine integral_congr_ae (.of_forall fun z => ?_)
  let u := torusOperatorMode 1 m
  have he : conj ⟪u,D z u⟫_ℂ = ⟪u,D z u⟫_ℂ := (inner_conj_symm _ _).trans (Force.Mean.velocity_symm h z _ _)
  have hi := congrArg Complex.im he
  rw [Complex.conj_im] at hi
  simp only [sample,torusOperatorKernelCoeff,torusOperatorFourierBasis_apply]
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im]
    change (⟪u,D z u⟫_ℂ).im = 0
    linarith only [hi]

include hs

theorem velocity_actual (m k : Grid 4) (z : Z) :
    centered μ D (k,m) z = Mass.coeff (D z (torusOperatorMode 1 m) -
      (Projection.mode μ D m:ℂ) • torusOperatorMode 1 m) k := by
  simp only [centered,sample,torusOperatorKernelCoeff,torusOperatorFourierBasis_apply,
    Mass.coeff,inner_sub_right,inner_smul_right]
  by_cases hk : k = m
  · subst k
    simp only [velocity_diagonal h,inner_self_eq_norm_sq_to_K,
      (torusOperatorMode_orthonormal 1).norm_eq_one m,RCLike.ofReal_one,one_pow,mul_one]
  rw [velocity_off h hs m k hk,(torusOperatorMode_orthonormal 1).2 hk,mul_zero]


omit hs in
theorem velocity_center (μ : Measure Z) [IsProbabilityMeasure μ] (p : Frequencies) :
    ∃ B, CBound (centered μ D p) B := by
  obtain ⟨A,hA⟩ := velocity_bound h p
  exact ⟨A+‖average μ D p‖, hA.meas.sub measurable_const,
    add_nonneg hA.nonneg (norm_nonneg _),fun z =>
      (norm_sub_le _ _).trans (add_le_add (hA.size z) le_rfl)⟩

omit hs in
theorem velocity_product (μ : Measure Z) [IsProbabilityMeasure μ]
    (p : Frequencies) {F : Z → ℂ} {M : ℝ} (hf : CBound F M) :
    Force.covariance μ (sample D p) F = ∫ z, centered μ D p z * F z ∂μ := by
  obtain ⟨_,hD⟩ := velocity_bound h p
  simp only [centered,sub_mul,integral_sub (hD.product hf).integrable
    (hf.integrable.const_mul _),integral_const_mul,Force.covariance,average]

theorem pair_moment (m k : Grid 4) :
    c₂ μ V (k,m) (m,k) = (covariance μ V m k : ℂ) := by
  rw [second_center h,covariance,← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [show (m,k) = Prod.swap (k,m) from rfl,reverse h,Complex.mul_conj,← Complex.sq_norm,actual h hs]

theorem third_moment (k : Grid 4) :
    c₃ μ V (0,0) (k,0) (0,k) = (Mass.component μ V k:ℂ) ∧
    c₃ μ V (k,0) (0,k) (0,0) = (Mass.component μ V k:ℂ) := by
  rw [third_center h,third_center h]
  have hi : (∫ z, centered μ V (0,0) z * centered μ V (k,0) z * centered μ V (0,k) z ∂μ) =
      ∫ z, centered μ V (k,0) z * centered μ V (0,k) z * centered μ V (0,0) z ∂μ :=
    integral_congr_ae (.of_forall fun _ => by ring)
  rw [hi,and_self]
  dsimp only [Mass.component,Pi.mul_apply]
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have hz : centered μ V (0,0) z = (centeredMode μ V z:ℂ) :=
    (actual h hs 0 0 z).trans (h.field.center_mode μ z)
  dsimp only
  rw [hz,show centered μ V (0,k) z = conj (centered μ V (k,0) z) from reverse h μ (k,0) z,
    Complex.mul_conj,← Complex.sq_norm,actual h hs]
  rw [mul_comm,Complex.ofReal_mul]
  rfl

theorem pair_velocity_at (m k : Grid 4) (z : Z) :
    pairSlope m k (V z) (D z) (Projection.mode μ V m) (Projection.mode μ D m) =
      2 * (centered μ D (k,m) z * centered μ V (m,k) z).re := by
  rw [show (m,k) = Prod.swap (k,m) from rfl,reverse h,actual h hs,velocity_actual h hs,
    Complex.mul_re,Complex.conj_re,Complex.conj_im]
  unfold pairSlope Physical.centered
  ring

def pairOutput (μ : Measure Z) (V : Z → UnitTorusOperator) (a : RealAxis.HeatSymbol) (x : ℝ)
    (m k : Grid 4) :=
  2*(joined₂ μ V a x (k,m) (m,k)).re + 2*diagonalRate μ V a x (k,m)*covariance μ V m k

omit h hs [IsProbabilityMeasure μ] in
theorem real_total (F : Z → ℂ) (hf : Integrable F μ) :
    (∫ z, (F z).re ∂μ) = (∫ z, F z ∂μ).re :=
  integral_re hf

theorem pair_output (m k : Grid 4) :
    (∫ z, pairSlope m k (V z) (D z) (Projection.mode μ V m) (Projection.mode μ D m) ∂μ) =
      pairOutput μ V a x m k := by
  obtain ⟨_,hD⟩ := velocity_center h μ (k,m)
  obtain ⟨_,hV⟩ := bounded h μ (m,k)
  simp only [pair_velocity_at h hs,integral_const_mul]
  rw [real_total _ (hD.product hV).integrable,← velocity_product h μ (k,m) hV,
    contraction₂ h hs, pair_moment h hs,Complex.add_re,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,pairOutput]
  ring

end Critical.TwoLoop.Physical.Character
